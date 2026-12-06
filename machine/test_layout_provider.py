"""Tests for the consumer-side layout provider.

The provider synthesizes a layout beside a state; these tests pin that the
output is honest and planar by the shared section 2d.3 predicate, that its
reported metrics are the exact recomputations, that it is deterministic, and
that it never touches the state or overrides a supplied layout. Agreement on
these examples is evidence about the tooling, not a claim about any code.
"""

import copy
import json
import os
import random
import unittest
from collections import Counter
from fractions import Fraction

from machine.constructors import empty_code, free_code, hypergraph_product
from machine.layout import (
    layout_honest,
    layout_is_honest,
    layout_layers,
    layout_planar,
    locality_class,
    radius_squared_in_layout,
)
from machine.layout_provider import (
    attach_layout,
    compose_layouts,
    extend_layout,
    grid_assignment,
    grid_side,
    locality_block,
    provide_layout,
    refine,
    spectral_embedding,
    total_grid_distance,
    _diameter_squared_int,
)
from machine.state import CodeState, Row

HERE = os.path.dirname(os.path.abspath(__file__))
FIXTURE = os.path.join(HERE, "fixtures", "qldpc_10_2_3_b.json")


def repetition(m):
    return [[1 if j in (i, i + 1) else 0 for j in range(m)] for i in range(m - 1)]


def cycle(m):
    return [[1 if j in (i, (i + 1) % m) else 0 for j in range(m)] for i in range(m)]


def hgp(H):
    state, _ = hypergraph_product(H, H)
    return state


def path_state(n):
    """Z checks on consecutive pairs: the qubit graph is a path."""
    rows = tuple(Row("b%d" % (i + 1), "Z", (i, i + 1)) for i in range(n - 1))
    return CodeState(tuple(range(n)), rows, frozenset(r.id for r in rows))


class ProvidedLayoutIsHonest(unittest.TestCase):
    STATES = {
        "hgp-rep3": lambda: hgp(repetition(3)),
        "hgp-rep4": lambda: hgp(repetition(4)),
        "hgp-cyc4": lambda: hgp(cycle(4)),
        "path-7": lambda: path_state(7),
    }

    def test_honest_planar_and_capped_for_every_method_and_layer_count(self):
        for name, build in self.STATES.items():
            state = build()
            for method in ("spectral", "mds", "spring", "blind"):
                for layers in (1, 2, 3):
                    with self.subTest(code=name, method=method, layers=layers):
                        provided = provide_layout(state, method=method, layers=layers)
                        coordinates = provided["coordinates"]
                        self.assertEqual(len(coordinates), state.n())
                        self.assertTrue(layout_is_honest(coordinates, layers))
                        self.assertTrue(all(len(p) == 2 and all(isinstance(v, int) for v in p)
                                            for p in coordinates))
                        occupancy = Counter(map(tuple, coordinates))
                        self.assertLessEqual(max(occupancy.values()), layers)
                        self.assertEqual(provided["metrics"]["max_site_occupancy"],
                                         max(occupancy.values()))
                        side = provided["provenance"]["grid"][0]
                        self.assertTrue(all(0 <= v < side for p in coordinates for v in p))

    def test_degenerate_namespaces(self):
        for state in (empty_code(), free_code([0]), free_code([0, 1, 2])):
            with self.subTest(n=state.n()):
                provided = provide_layout(state)
                self.assertTrue(layout_is_honest(provided["coordinates"], 1))
                self.assertEqual(provided["metrics"]["interaction_radius_squared"], "0")
                self.assertEqual(provided["metrics"]["total_grid_distance"], 0)

    def test_grid_assignment_respects_the_cap_on_arbitrary_seeds(self):
        generator = random.Random(7)
        for _ in range(50):
            n = generator.randint(1, 60)
            layers = generator.randint(1, 3)
            slack = generator.randint(0, 2)
            seed = {q: (generator.choice([0.0, 1.0, generator.random()]),
                        generator.choice([0.0, generator.random()])) for q in range(n)}
            side = grid_side(n, layers, slack)
            sites = grid_assignment(seed, layers, side)
            self.assertEqual(set(sites), set(range(n)))
            self.assertLessEqual(max(Counter(sites.values()).values()), layers)

    def test_grid_too_small_is_refused(self):
        with self.assertRaises(ValueError):
            grid_assignment({0: (0, 0), 1: (1, 1)}, 1, 1)


class ProvidedMetricsAreExact(unittest.TestCase):
    def test_radius_and_class_agree_with_the_consumer_on_an_attached_document(self):
        with open(FIXTURE) as source:
            document = json.load(source)
        for layers in (1, 2):
            with self.subTest(layers=layers):
                attached, provided = attach_layout(document, replace=True, layers=layers)
                state = CodeState.from_challenge(attached)
                squared = radius_squared_in_layout(attached, state)
                self.assertEqual(str(squared), provided["metrics"]["interaction_radius_squared"])
                self.assertTrue(layout_honest(attached))
                self.assertTrue(layout_planar(attached))
                self.assertEqual(layout_layers(attached), layers)
                self.assertEqual(
                    locality_class(squared, layout_layers(attached),
                                   planar=layout_planar(attached),
                                   honest=layout_honest(attached)),
                    provided["metrics"]["locality_class"])

    def test_total_grid_distance_on_a_hand_example(self):
        # One row on three collinear sites (0,0), (2,0), (5,1): the lower
        # median is (2, 0), so W = 2 + 0 + (3 + 1) = 6.
        rows = (Row("a1", "X", (0, 1, 2)),)
        state = CodeState((0, 1, 2), rows, frozenset({"a1"}))
        self.assertEqual(total_grid_distance(state, {0: (0, 0), 1: (2, 0), 2: (5, 1)}), 6)

    def test_path_routing_proxies_on_a_hand_example(self):
        # Same hand example: ancilla at the lower median (2, 0). The routed
        # paths occupy 7 distinct sites (footprint) and the ancilla site is
        # on all three paths, so the node load is 3 and ParLB = 6.
        from machine.layout_provider import footprint, congestion_parlb
        rows = (Row("a1", "X", (0, 1, 2)),)
        state = CodeState((0, 1, 2), rows, frozenset({"a1"}))
        sites = {0: (0, 0), 1: (2, 0), 2: (5, 1)}
        self.assertEqual(footprint(state, sites), 7)
        self.assertEqual(congestion_parlb(state, sites), 6)

    def test_astar_baseline_on_a_hand_example(self):
        # Same hand example. With no earlier paths on the grid, no A* search
        # has a detour to buy, so every A* path has minimum length and the A*
        # proxies coincide with the shortest-path ones here.
        from machine.layout_provider import (
            congestion_parlb_astar, footprint_astar, routed_length_astar,
            routed_paths_astar)
        rows = (Row("a1", "X", (0, 1, 2)),)
        state = CodeState((0, 1, 2), rows, frozenset({"a1"}))
        sites = {0: (0, 0), 1: (2, 0), 2: (5, 1)}
        paths = routed_paths_astar(state, sites)
        self.assertEqual(len(paths), 3)
        placed = {sites[q] for q in state.Q}
        for path in paths:
            self.assertIn(path[0], placed)
            self.assertEqual(path[-1], (2, 0))  # the row's lower-median ancilla
            for index in range(len(path) - 1):
                (x1, y1), (x2, y2) = path[index], path[index + 1]
                self.assertEqual(abs(x1 - x2) + abs(y1 - y2), 1)
        # routed lengths: 2 (0,0 -> 2,0), 0 (2,0 -> 2,0), 4 (5,1 -> 2,0) = 6 = W
        self.assertEqual(routed_length_astar(state, sites), 6)
        self.assertEqual(2 * routed_length_astar(state, sites),
                         2 * total_grid_distance(state, sites))
        self.assertEqual(footprint_astar(state, sites), 7)
        self.assertEqual(congestion_parlb_astar(state, sites), 6)

    def test_lower_bound_is_endpoint_distance_only(self):
        # LB = 2*(W - |E|), and every routed length is at least the endpoint
        # distance, so UB >= LB under both routers.
        for name, build in (("path-7", lambda: path_state(7)),
                            ("hgp-rep3", lambda: hgp(repetition(3)))):
            state = build()
            for method in ("spectral", "blind"):
                provided = provide_layout(state, method=method)
                metrics = provided["metrics"]
                edges = sum(len(row.support) for row in state.rows)
                self.assertEqual(metrics["communication_lower_bound"],
                                 2 * (metrics["total_grid_distance"] - edges))
                self.assertGreaterEqual(metrics["communication_upper_bound"],
                                        metrics["communication_lower_bound"])
                if provided["provenance"]["astar_routed"]:
                    self.assertIsNotNone(metrics["communication_upper_bound_astar"])
                    self.assertGreaterEqual(
                        metrics["communication_upper_bound_astar"],
                        metrics["communication_lower_bound"])

    def test_blind_seed_is_graph_blind(self):
        # The seed depends only on the labels, so two states over the same
        # qubit set with different displayed rows share it; and it still goes
        # through the same grid assignment and refinement to an honest layout.
        from machine.layout_provider import blind_embedding
        a = path_state(6)
        rows = tuple(Row("c%d" % index, "X", (index,)) for index in range(6))
        b = CodeState(tuple(range(6)), rows, frozenset(row.id for row in rows))
        self.assertEqual(blind_embedding(a), blind_embedding(b))
        provided = provide_layout(a, method="blind")
        self.assertTrue(layout_is_honest(provided["coordinates"], 1))
        self.assertEqual(provided["provenance"]["method"], "blind")

    def test_astar_proxies_are_skipped_above_the_cap(self):
        # Above ASTAR_MAX_N the A* proxies read None and provenance says so;
        # the shortest-path proxies are unaffected.
        from machine.constructors import free_code
        from machine import layout_provider as provider
        state = free_code(list(range(provider.ASTAR_MAX_N + 1)))
        provided = provide_layout(state, method="blind")
        self.assertFalse(provided["provenance"]["astar_routed"])
        self.assertIsNone(provided["metrics"]["footprint_astar"])
        self.assertIsNone(provided["metrics"]["congestion_parlb_astar"])
        self.assertIsNone(provided["metrics"]["communication_upper_bound_astar"])
        self.assertIsNotNone(provided["metrics"]["congestion_parlb"])

    def test_refinement_never_worsens_the_objective(self):
        for H in (repetition(4), cycle(4), cycle(5)):
            state = hgp(H)
            seed = spectral_embedding(state)
            side = grid_side(state.n(), 1)
            start = grid_assignment(seed, 1, side)
            refined = refine(state, start, 1, side)

            def objective(sites):
                values = [_diameter_squared_int(sites, r.support) for r in state.rows]
                return (max(values), sum(values))

            self.assertLessEqual(objective(refined), objective(start))
            self.assertTrue(layout_is_honest([list(refined[q]) for q in state.Q], 1))

    def test_spectral_seed_orders_a_path(self):
        # The Fiedler vector of a path is monotone along it.
        seed = spectral_embedding(path_state(9))
        xs = [seed[q][0] for q in range(9)]
        self.assertTrue(xs == sorted(xs) or xs == sorted(xs, reverse=True))

    def test_octilinear_metrics_on_hand_examples(self):
        from machine.layout_provider import (
            congestion_parlb_octilinear, footprint_octilinear,
            routed_paths_octilinear, total_grid_distance_octilinear)
        # (0,0), (2,2), (4,0): L1 median is (2,0) with L_inf star 6, whereas
        # the Chebyshev centre (2,2) gives W_oct = 4.
        rows = (Row("a1", "X", (0, 1, 2)),)
        state = CodeState((0, 1, 2), rows, frozenset({"a1"}))
        sites = {0: (0, 0), 1: (2, 2), 2: (4, 0)}
        self.assertEqual(total_grid_distance_octilinear(state, sites), 4)
        paths = routed_paths_octilinear(state, sites)
        self.assertEqual(len(paths), 3)
        for path in paths:
            self.assertEqual(path[-1], (2, 2))
            for i in range(len(path) - 1):
                self.assertEqual(max(abs(path[i][0] - path[i + 1][0]),
                                     abs(path[i][1] - path[i + 1][1])), 1)
        # Paths: [(0,0),(1,1),(2,2)], [(2,2)], [(4,0),(3,1),(2,2)] -> 5 distinct sites
        self.assertEqual(footprint_octilinear(state, sites), 5)
        self.assertEqual(congestion_parlb_octilinear(state, sites), 6)

        # Parity-mismatch case: u = [0, 1, 1] (u_med=1), v = [-1, 0, 1] (v_med=0).
        # Optimal integer Chebyshev centre is (0, 0) with W_oct = 2.
        sites_odd = {0: (0, 0), 1: (1, 0), 2: (0, 1)}
        self.assertEqual(total_grid_distance_octilinear(state, sites_odd), 2)

    def test_spring_embedding_deterministic_and_bounded(self):
        from machine.layout_provider import spring_embedding
        state = hgp(cycle(4))
        emb1 = spring_embedding(state)
        emb2 = spring_embedding(state)
        self.assertEqual(emb1, emb2)
        self.assertEqual(set(emb1), set(state.Q))
        for x, y in emb1.values():
            self.assertLessEqual(max(abs(x), abs(y)), 1.0 + 1e-9)
        provided = provide_layout(state, method="spring")
        self.assertEqual(provided["provenance"]["method"], "spring")
        self.assertTrue(layout_is_honest(provided["coordinates"], 1))

    def test_scale_sweep_never_worse_than_single_slack(self):
        from machine.layout_provider import (
            _diameter_squared_int, congestion_parlb, footprint)
        for state in (path_state(6), hgp(repetition(3))):
            for layers in (1, 2):
                for slack in (0, 1):
                    single = provide_layout(state, layers=layers, slack=slack,
                                            scale_sweep=False)
                    swept = provide_layout(state, layers=layers, slack=slack,
                                           scale_sweep=True)
                    self.assertTrue(swept["provenance"]["scale_sweep"])
                    self.assertEqual(swept["provenance"]["slacks_tried"],
                                     list(range(0, slack + 3)))
                    self.assertIn(swept["provenance"]["slack"],
                                  swept["provenance"]["slacks_tried"])

                    def obj(provided):
                        sites = dict(zip(provided["qubits"],
                                         map(tuple, provided["coordinates"])))
                        sq_diam = sum(_diameter_squared_int(sites, r.support)
                                      for r in state.rows)
                        m = provided["metrics"]
                        return (int(m["interaction_radius_squared"]),
                                sq_diam, m["footprint"],
                                m["congestion_parlb"], m["total_grid_distance"])

                    self.assertLessEqual(obj(swept), obj(single))

    def test_provide_layout_reports_all_metric_keys(self):
        provided = provide_layout(path_state(5))
        expected_keys = {
            "interaction_radius_squared", "interaction_radius", "locality_class",
            "total_grid_distance", "communication_lower_bound",
            "total_grid_distance_octilinear", "footprint", "footprint_octilinear",
            "congestion_parlb", "congestion_parlb_octilinear",
            "communication_upper_bound", "communication_upper_bound_octilinear",
            "footprint_astar", "congestion_parlb_astar",
            "communication_upper_bound_astar", "max_site_occupancy",
            "honest", "planar",
        }
        self.assertEqual(set(provided["metrics"]), expected_keys)
        json.dumps(provided)

    def test_routing_invariants_across_states(self):
        import random
        from machine.layout_provider import (
            routed_paths, routed_paths_astar, routed_paths_octilinear)
        from machine.state import Malformed
        rng = random.Random(764)
        states = [path_state(5), hgp(repetition(3))]
        count = 0
        while count < 25:
            n = rng.randint(3, 10)
            qubits = tuple(range(n))
            m = rng.randint(1, min(5, n))
            rows = []
            for r in range(m):
                k = rng.randint(1, min(4, n))
                sup = tuple(sorted(rng.sample(qubits, k)))
                rows.append(Row("a%d" % (r + 1), "X", sup))
            candidate = CodeState(qubits, tuple(rows),
                                  frozenset(row.id for row in rows))
            try:
                candidate.validate()
            except Malformed:
                continue
            states.append(candidate)
            count += 1
        for state in states:
            provided = provide_layout(state, method="spectral")
            sites = dict(zip(provided["qubits"],
                             map(tuple, provided["coordinates"])))
            m = provided["metrics"]
            rect = routed_paths(state, sites)
            oct_p = routed_paths_octilinear(state, sites)
            astar = routed_paths_astar(state, sites)
            self.assertEqual(len(rect), len(oct_p))
            self.assertEqual(len(rect), len(astar))
            for path in rect:
                self.assertEqual(
                    len(path) - 1,
                    abs(path[0][0] - path[-1][0]) + abs(path[0][1] - path[-1][1]))
                for i in range(len(path) - 1):
                    self.assertEqual(
                        abs(path[i][0] - path[i + 1][0])
                        + abs(path[i][1] - path[i + 1][1]), 1)
            for path in oct_p:
                self.assertEqual(
                    len(path) - 1,
                    max(abs(path[0][0] - path[-1][0]), abs(path[0][1] - path[-1][1])))
                for i in range(len(path) - 1):
                    self.assertEqual(
                        max(abs(path[i][0] - path[i + 1][0]),
                            abs(path[i][1] - path[i + 1][1])), 1)
            for path in astar:
                for i in range(len(path) - 1):
                    self.assertEqual(
                        abs(path[i][0] - path[i + 1][0])
                        + abs(path[i][1] - path[i + 1][1]), 1)
            self.assertLessEqual(m["total_grid_distance_octilinear"],
                                 m["total_grid_distance"])
            self.assertEqual(m["communication_upper_bound"],
                             2 * m["total_grid_distance"])
            self.assertEqual(m["communication_upper_bound_octilinear"],
                             2 * m["total_grid_distance_octilinear"])
            self.assertGreaterEqual(m["communication_upper_bound_astar"],
                                    m["communication_upper_bound"])
            self.assertLessEqual(m["congestion_parlb"], 2 * len(rect))
            self.assertLessEqual(m["congestion_parlb_octilinear"], 2 * len(oct_p))
            self.assertLessEqual(m["congestion_parlb_astar"], 2 * len(astar))
            self.assertGreaterEqual(m["footprint"], len(set(sites.values())))
            self.assertGreaterEqual(m["footprint_octilinear"], len(set(sites.values())))


class ProviderIsLedgerOnly(unittest.TestCase):
    def test_deterministic(self):
        state = hgp(cycle(4))
        for method in ("spectral", "mds", "spring", "blind"):
            with self.subTest(method=method):
                self.assertEqual(provide_layout(state, method=method),
                                 provide_layout(state, method=method))

    def test_state_and_document_are_untouched(self):
        with open(FIXTURE) as source:
            document = json.load(source)
        before = copy.deepcopy(document)
        state = CodeState.from_challenge(document)
        attached, _ = attach_layout(document, replace=True)
        self.assertEqual(document, before)
        self.assertEqual(CodeState.from_challenge(attached), state)
        self.assertEqual({k: v for k, v in attached.items() if k != "locality"},
                         {k: v for k, v in before.items() if k != "locality"})

    def test_a_supplied_layout_is_not_overridden_silently(self):
        with open(FIXTURE) as source:
            document = json.load(source)
        with self.assertRaises(ValueError):
            attach_layout(document)

    def test_no_contributor_credit_is_invented(self):
        provided = provide_layout(path_state(4))
        self.assertNotIn("contributed_by", locality_block(provided))
        credit = {"by": ["@someone"], "date": "2026-11-26"}
        self.assertEqual(locality_block(provided, credit)["contributed_by"], credit)

    def test_non_contiguous_namespace_has_no_challenge_block(self):
        rows = (Row("b1", "Z", (1, 3)),)
        state = CodeState((1, 3), rows, frozenset({"b1"}))
        provided = provide_layout(state)
        self.assertTrue(layout_is_honest(provided["coordinates"], 1))
        with self.assertRaises(ValueError):
            locality_block(provided)

    def test_invalid_parameters_are_refused(self):
        state = path_state(3)
        for kwargs in ({"layers": 0}, {"layers": True}, {"method": "umap"}, {"slack": -1}):
            with self.subTest(**kwargs):
                with self.assertRaises(ValueError):
                    provide_layout(state, **kwargs)


class IncrementalAndBlockwiseCompositionTests(unittest.TestCase):
    @staticmethod
    def _shifted_path(offset, count):
        rows = tuple(
            Row("b%d" % (offset + i + 1), "Z", (offset + i, offset + i + 1))
            for i in range(count - 1)
        )
        qs = tuple(range(offset, offset + count))
        return CodeState(qs, rows, frozenset(r.id for r in rows))

    @staticmethod
    def _pairwise_sq_distances(sites):
        keys = sorted(sites)
        return {
            (a, b): (sites[a][0] - sites[b][0]) ** 2 + (sites[a][1] - sites[b][1]) ** 2
            for idx, a in enumerate(keys)
            for b in keys[idx + 1:]
        }

    def test_compose_direct_sum_preserves_factor_isometry_and_radius(self):
        left = self._shifted_path(0, 4)
        right = self._shifted_path(10, 4)
        left_lay = provide_layout(left)
        right_lay = provide_layout(right)
        child = CodeState.direct_sum(left, right)

        composed = compose_layouts(child, left, left_lay, right, right_lay)
        self.assertTrue(layout_is_honest(composed["coordinates"], composed["layers"]))
        self.assertEqual(composed["qubits"], list(child.Q))
        composed_map = dict(zip(composed["qubits"], composed["coordinates"]))
        left_map = dict(zip(left_lay["qubits"], left_lay["coordinates"]))
        right_map = dict(zip(right_lay["qubits"], right_lay["coordinates"]))

        for q in left.Q:
            self.assertEqual(composed_map[q], left_map[q])
        self.assertEqual(
            self._pairwise_sq_distances({q: composed_map[q] for q in right.Q}),
            self._pairwise_sq_distances(right_map),
        )
        expected_r2 = max(
            Fraction(left_lay["metrics"]["interaction_radius_squared"]),
            Fraction(right_lay["metrics"]["interaction_radius_squared"]),
        )
        self.assertEqual(Fraction(composed["metrics"]["interaction_radius_squared"]), expected_r2)

    def test_compose_glue_aligns_seams_and_is_honest(self):
        left = self._shifted_path(0, 3)
        right = self._shifted_path(10, 3)
        left_lay = provide_layout(left)
        right_lay = provide_layout(right)
        seam_cert = {"move_word_A": "U", "move_word_B": "U", "evidence": "test"}
        glued = left.glue(right, seam_checks=[("Z", (2, 10))], seam_certificate=seam_cert)

        aligned = compose_layouts(glued, left, left_lay, right, right_lay, align_seams=True)
        unaligned = compose_layouts(glued, left, left_lay, right, right_lay, align_seams=False)
        self.assertTrue(layout_is_honest(aligned["coordinates"], aligned["layers"]))
        self.assertTrue(layout_is_honest(unaligned["coordinates"], unaligned["layers"]))
        self.assertLessEqual(
            Fraction(aligned["metrics"]["interaction_radius_squared"]),
            Fraction(unaligned["metrics"]["interaction_radius_squared"]),
        )
        self.assertGreaterEqual(
            Fraction(aligned["metrics"]["interaction_radius_squared"]),
            max(
                Fraction(left_lay["metrics"]["interaction_radius_squared"]),
                Fraction(right_lay["metrics"]["interaction_radius_squared"]),
            ),
        )

    def test_extend_layout_keeps_parent_coordinates_and_places_delta(self):
        parent = self._shifted_path(0, 3)
        parent_lay = provide_layout(parent)
        child = parent.extend_code([3, 4], [("Z", (2, 3)), ("Z", (3, 4))])

        extended = extend_layout(child, parent, parent_lay)
        self.assertTrue(layout_is_honest(extended["coordinates"], extended["layers"]))
        self.assertEqual(extended["qubits"], list(child.Q))
        parent_map = dict(zip(parent_lay["qubits"], parent_lay["coordinates"]))
        ext_map = dict(zip(extended["qubits"], extended["coordinates"]))
        for q in parent.Q:
            self.assertEqual(ext_map[q], parent_map[q])
        self.assertEqual(extended["provenance"]["delta_qubits"], 2)

    def test_extend_layout_empty_delta_and_bilayer(self):
        parent = self._shifted_path(0, 3)
        parent_lay = provide_layout(parent, layers=2)
        child_same_q = parent.extend_code([], [("Z", (0,))])
        ext_empty = extend_layout(child_same_q, parent, parent_lay)
        self.assertEqual(ext_empty["coordinates"], parent_lay["coordinates"])
        self.assertTrue(layout_is_honest(ext_empty["coordinates"], 2))

        child_grow = parent.extend_code([3], [("Z", (2, 3))])
        ext_grow = extend_layout(child_grow, parent, parent_lay, layers=2)
        self.assertTrue(layout_is_honest(ext_grow["coordinates"], 2))

    def test_composition_refuses_invalid_or_dishonest_inputs(self):
        left = self._shifted_path(0, 2)
        right = self._shifted_path(10, 2)
        child = CodeState.direct_sum(left, right)
        left_lay = provide_layout(left)
        right_lay = provide_layout(right)
        dishonest = {"qubits": list(left.Q), "coordinates": [[0, 0], [0, 0]], "layers": 1}

        with self.assertRaises(ValueError):
            compose_layouts(child, left, dishonest, right, right_lay)
        with self.assertRaises(ValueError):
            compose_layouts(child, left, left_lay, right, right_lay, gap=0)
        with self.assertRaises(ValueError):
            extend_layout(left, right, right_lay)


def _relabeled(state, seed):
    """``state`` under a random qubit bijection into a wider label range."""
    from machine.priced_calculus import apply_operation
    generator = random.Random(seed)
    images = list(range(3 * state.n() + 11))
    generator.shuffle(images)
    sigma = {q: images[i] for i, q in enumerate(state.Q)}
    result = apply_operation(state, {"op": "P-RELABEL", "mapping": sigma})
    return (result["state"] if isinstance(result, dict) else result), sigma


def _placed_rows(state, provided):
    """The layout as geometry: each row's sector and the sites of its support."""
    site = {q: tuple(c) for q, c in zip(provided["qubits"], provided["coordinates"])}
    return (sorted((row.sector, tuple(sorted(site[q] for q in row.support)))
                   for row in state.rows),
            sorted(site.values()))


class ProvidedLayoutIsLabelInvariant(unittest.TestCase):
    """Relabeling the qubits (P-RELABEL) does not change the provided layout.

    The metrics are equal, and the coordinates correspond: every row lands on
    the same sites. Codes with automorphisms admit several such bijections,
    so the correspondence is pinned as geometry (``_placed_rows``), and as
    ``site(sigma(q)) == site(q)`` on a code with no automorphism.
    """

    @staticmethod
    def codes():
        from machine.seeder import _steane_seven, _toric_grid, seed_parents
        codes = [("toric-3", _toric_grid(3)), ("steane", _steane_seven()),
                 ("hgp-rep3", hgp(repetition(3))), ("path-12", path_state(12))]
        for parent in seed_parents(constructors=["L-SHEAF", "L-BOOTSTRAP"], seed=3,
                                   limit_per_constructor=2):
            codes.append(("%s-%d" % (parent["constructor"], parent["n"]), parent["state"]))
        return codes

    def test_metrics_and_geometry_are_invariant_for_every_method(self):
        from machine.layout_provider import METHODS
        for name, state in self.codes():
            for method in METHODS:
                base = provide_layout(state, method=method)
                self.assertEqual(base["provenance"]["canonical_order"], "exact")
                for seed in (1, 2):
                    relabeled, sigma = _relabeled(state, seed)
                    with self.subTest(code=name, method=method, seed=seed):
                        provided = provide_layout(relabeled, method=method)
                        self.assertEqual(provided["metrics"], base["metrics"])
                        self.assertEqual(provided["provenance"], base["provenance"])
                        self.assertEqual(provided["qubits"], list(relabeled.Q))
                        self.assertTrue(layout_is_honest(provided["coordinates"], 1))
                        self.assertEqual(_placed_rows(relabeled, provided),
                                         _placed_rows(state, base))

    def test_coordinates_follow_sigma_on_an_asymmetric_code(self):
        # Weight-2 and weight-3 Z rows on a path, placed so that no qubit
        # permutation other than the identity fixes the rows: the layout of
        # sigma(state) must put sigma(q) exactly where q was.
        supports = [(0, 1), (1, 2, 3), (3, 4), (4, 5), (5, 6, 7), (7, 8),
                    (8, 9), (9, 10), (10, 11)]
        rows = tuple(Row("b%d" % (i + 1), "Z", s) for i, s in enumerate(supports))
        state = CodeState(tuple(range(12)), rows, frozenset(r.id for r in rows))
        for method in ("spectral", "mds", "spring", "blind"):
            base = provide_layout(state, method=method)
            site = dict(zip(base["qubits"], map(tuple, base["coordinates"])))
            for seed in (1, 2, 3):
                relabeled, sigma = _relabeled(state, seed)
                with self.subTest(method=method, seed=seed):
                    provided = provide_layout(relabeled, method=method)
                    image = dict(zip(provided["qubits"], map(tuple, provided["coordinates"])))
                    self.assertEqual({q: image[sigma[q]] for q in state.Q}, site)

    def test_row_identifiers_and_row_order_do_not_matter(self):
        from machine.seeder import _toric_grid
        state = _toric_grid(3)
        reversed_rows = tuple(Row("c%d" % (i + 1), row.sector, row.support)
                              for i, row in enumerate(reversed(state.rows)))
        renamed = CodeState(state.Q, reversed_rows,
                            frozenset(row.id for row in reversed_rows))
        for method in ("spectral", "blind"):
            with self.subTest(method=method):
                self.assertEqual(provide_layout(renamed, method=method),
                                 provide_layout(state, method=method))

    def test_astar_proxies_of_a_fixed_layout_are_label_invariant(self):
        # Sites relabeled along with the state: every routing proxy, the A*
        # ones included, must be unchanged (the A* pair order reads sites,
        # never labels; string order would put "10" before "2").
        from machine.layout_provider import (
            congestion_parlb, congestion_parlb_astar, congestion_parlb_octilinear,
            footprint, footprint_astar, footprint_octilinear, routed_length_astar,
            total_grid_distance_octilinear)
        proxies = (total_grid_distance, total_grid_distance_octilinear, footprint,
                   footprint_octilinear, congestion_parlb, congestion_parlb_octilinear,
                   footprint_astar, congestion_parlb_astar, routed_length_astar)
        for name, state in self.codes():
            provided = provide_layout(state)
            sites = dict(zip(provided["qubits"], map(tuple, provided["coordinates"])))
            expected = [proxy(state, sites) for proxy in proxies]
            for seed in (1, 2, 3):
                relabeled, sigma = _relabeled(state, seed)
                moved = {sigma[q]: site for q, site in sites.items()}
                with self.subTest(code=name, seed=seed):
                    self.assertEqual([proxy(relabeled, moved) for proxy in proxies],
                                     expected)

    def test_budget_fallback_is_reported_and_still_honest(self):
        from machine import layout_provider as provider
        from machine.seeder import _toric_grid
        state = _toric_grid(3)
        order, exact = provider.canonical_qubit_order(state, leaf_budget=1)
        self.assertFalse(exact)
        self.assertEqual(sorted(order), list(state.Q))
        saved = provider.CANONICAL_LEAF_BUDGET
        provider.CANONICAL_LEAF_BUDGET = 1
        try:
            provided = provide_layout(state)
        finally:
            provider.CANONICAL_LEAF_BUDGET = saved
        self.assertEqual(provided["provenance"]["canonical_order"], "refined")
        self.assertTrue(layout_is_honest(provided["coordinates"], 1))


if __name__ == "__main__":
    unittest.main()
