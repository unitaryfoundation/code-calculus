"""Tests for the planner's layout carry, locality screen, and layout objectives.

The radius and the locality class are those of spec/JUDGMENT_LAYER.md §2d,
relative to a supplied layout.  The screen and the objectives are consumer
search control: they move no ledger endpoint and discharge no obligation.
"""
import json
import os
import tempfile
import unittest
from fractions import Fraction
from unittest import mock

from machine.constructors import construct
from machine.planner import (
    bounded_sector_search,
    dedup_up_to_permutation,
    domination_prune,
    new_applicability_record,
    objective_improvement,
    plan,
    plan_chain,
    run_campaign,
)
from machine.priced_calculus import (
    CodeState,
    DistanceLedger,
    Interval,
    Malformed,
    Row,
    interaction_radius_squared,
    place_layout,
    restrict_layout,
)


def _state():
    """n=4, one wide X-row whose deletion shrinks the radius."""
    rows = (
        Row("a9001", "X", (0, 1, 2, 3)),
        Row("a9002", "X", (0, 1)),
        Row("b9001", "Z", (0, 1)),
        Row("b9002", "Z", (2, 3)),
    )
    return CodeState((0, 1, 2, 3), rows, frozenset(r.id for r in rows))


def _ledger():
    return DistanceLedger(Interval(0, 2),
                          {"X": Interval(0, 2), "Z": Interval(0, 2)})


def _line(*xs, layers=1):
    return {"coordinates": [[x, 0] for x in xs], "layers": layers}


# The wide row has diameter 6 (bilayer); every other row has diameter <= 4.
LAYOUT = _line(0, 1, 2, 6)
DELETE_WIDE = {"op": "C-DELETE-CHECK", "row_id": "a9001"}


def _toric():
    """The 3x3 toric code with its qubits on a flat grid."""
    cycle = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
    state = construct({"constructor": "L-HGP", "H1": cycle,
                       "H2": cycle})["state"]
    layout = {"coordinates": [[q % 6, q // 6] for q in range(state.n())],
              "layers": 1}
    return state, DistanceLedger.for_constructed(state), layout


def _plan(**kwargs):
    options = {"include_disconnected": True, "reduce_by_domination": False,
               "structural": False}
    options.update(kwargs)
    return plan(_state(), _ledger(), 2, **options)


class PlacedLayoutTests(unittest.TestCase):
    def test_refuses_unusable_layouts(self):
        bad = [
            None,
            {"layers": 1},
            {"coordinates": 3},
            _line(0, 1, 2),
            {"coordinates": [[0, 0], [1, 0], [2, 0], []]},
            {"coordinates": [[0, 0], [1, 0], [2, 0], [True, 0]]},
            {"coordinates": [[0, 0], [1, 0], [2, 0], ["x", 0]]},
            {"coordinates": [[0, 0], [1, 0], [2, 0], [float("inf"), 0]]},
            {"coordinates": [[0, 0], [1, 0], [2, 0], [3, 0, 0]]},
        ]
        for layout in bad:
            with self.subTest(layout=layout):
                with self.assertRaises(Malformed):
                    place_layout(layout, _state())

    def test_a_new_qubit_is_not_placed(self):
        placed = place_layout(LAYOUT, _state())
        grown = CodeState((0, 1, 2, 3, 4), _state().rows, _state().used)
        self.assertIsNone(restrict_layout(placed, grown))

    def test_removal_can_repair_honesty(self):
        placed = place_layout(_line(0, 1, 2, 2), _state())
        self.assertFalse(placed.honest)
        child = CodeState((0, 1, 2), (Row("a9002", "X", (0, 1)),),
                          frozenset({"a9002"}))
        self.assertTrue(restrict_layout(placed, child).honest)


class PlanLayoutTests(unittest.TestCase):
    def test_without_a_layout_results_carry_no_layout_keys(self):
        for result in _plan():
            self.assertNotIn("layout", result)
            self.assertNotIn("locality", result)

    def test_each_child_reports_its_own_radius(self):
        results = _plan(layout=LAYOUT)
        self.assertTrue(results)
        seen_extension = False
        for result in results:
            child = result["state"]
            if not set(child.Q) <= {0, 1, 2, 3}:
                seen_extension = True
                self.assertIsNone(result["layout"])
                self.assertIsNone(result["locality"])
                continue
            expected = interaction_radius_squared(
                LAYOUT["coordinates"], [row.support for row in child.rows])
            self.assertEqual(result["locality"]["radius_squared"], expected)
            self.assertEqual(set(result["layout"].coordinates), set(child.Q))
        self.assertTrue(seen_extension)

    def test_a_layout_moves_no_ledger_endpoint(self):
        def endpoints(results):
            return {
                json.dumps(r["operation"], sort_keys=True): (
                    r["ledger"].full, r["ledger"].sector["X"],
                    r["ledger"].sector["Z"])
                for r in results}

        self.assertEqual(endpoints(_plan()), endpoints(_plan(layout=LAYOUT)))

    def test_a_layout_alone_changes_no_choice_or_order(self):
        # On the toric code every child ties on verdict and lower endpoints,
        # and the children differ in radius.
        state, ledger, layout = _toric()
        plain = plan(state, ledger, 3)
        placed = plan(state, ledger, 3, layout=layout)
        self.assertEqual([r["operation"] for r in plain],
                         [r["operation"] for r in placed])
        self.assertGreater(
            len({r["locality"]["radius_squared"] for r in placed
                 if r["locality"]}), 1)

    def test_a_layout_objective_drops_nothing_the_default_keeps(self):
        state, ledger, layout = _toric()
        plain = plan(state, ledger, 3)
        for objective in ("radius", "locality"):
            with self.subTest(objective=objective):
                ranked = plan(state, ledger, 3, layout=layout,
                              objective=objective)
                kept = [r["operation"] for r in ranked]
                for result in plain:
                    self.assertIn(result["operation"], kept)

    def test_mapping_layout_accepts_string_keys(self):
        points = LAYOUT["coordinates"]
        block = {"coordinates": {str(q): p for q, p in enumerate(points)},
                 "layers": 1}
        self.assertEqual(
            place_layout(block, _state()).coordinates,
            place_layout(LAYOUT, _state()).coordinates)
        block["coordinates"][0] = points[0]
        with self.assertRaises(Malformed):
            place_layout(block, _state())

    def test_a_placed_layout_is_hashable(self):
        hash(place_layout(LAYOUT, _state()))

    def test_layout_objectives_and_screens_need_a_layout(self):
        for options in ({"objective": "radius"}, {"objective": "locality"},
                        {"objective": {"axis": "locality"}},
                        {"max_radius": 4},
                        {"require_locality": "local-2d-single"}):
            with self.subTest(options=options):
                with self.assertRaises(Malformed):
                    _plan(**options)
                with self.assertRaises(Malformed):
                    bounded_sector_search(_state(), _ledger(), "X", **options)

    def test_refuses_bad_screen_values(self):
        for options in ({"require_locality": "local"}, {"max_radius": -1},
                        {"max_radius": "2"}, {"max_radius": True},
                        {"max_radius": float("nan")},
                        {"max_radius": float("inf")}):
            with self.subTest(options=options):
                with self.assertRaises(Malformed):
                    _plan(layout=LAYOUT, **options)

    def test_objectives_rank_the_more_local_child_first(self):
        for objective in ("radius", "locality"):
            with self.subTest(objective=objective):
                results = _plan(layout=LAYOUT, objective=objective)
                best = results[0]
                self.assertTrue(objective_improvement(
                    best, _state(), _ledger(), objective, "X", layout=LAYOUT))
                self.assertEqual(best["locality"]["class"], "local-2d-single")

    def test_locality_targets(self):
        child = [r for r in _plan(layout=LAYOUT)
                 if r["operation"] == DELETE_WIDE][0]

        def hit(targets):
            return objective_improvement(
                child, _state(), _ledger(),
                {"axis": "locality", "targets": targets}, "X", layout=LAYOUT)

        self.assertTrue(hit({"local-2d-single"}))
        self.assertFalse(hit({"local-2d-bilayer"}))
        with self.assertRaises(Malformed):
            objective_improvement(
                child, _state(), _ledger(),
                {"axis": "radius", "targets": {1}}, "X", layout=LAYOUT)

    def test_screens_drop_and_account(self):
        for options, limit in (
                ({"require_locality": "local-2d-single"}, Fraction(16)),
                ({"max_radius": 4}, Fraction(16)),
                ({"max_radius": 1}, Fraction(1))):
            with self.subTest(options=options):
                record = new_applicability_record()
                results = _plan(layout=LAYOUT, diagnostics=record, **options)
                for result in results:
                    self.assertLessEqual(
                        result["locality"]["radius_squared"], limit)
                self.assertGreater(
                    sum(record[f]["locality"] for f in record), 0)

    def test_looser_required_class_admits_tighter_children(self):
        results = _plan(layout=LAYOUT, require_locality="local-2d-bilayer")
        self.assertIn("local-2d-single",
                      {r["locality"]["class"] for r in results})

    def test_domination_needs_the_winner_to_be_as_local(self):
        def candidate(lower, squared):
            return {"verdict": "re-measure",
                    "ledger": DistanceLedger(
                        Interval(lower, 4),
                        {"X": Interval(lower, 4), "Z": Interval(lower, 4)}),
                    "locality": {"radius_squared": Fraction(squared),
                                 "class": "local-2d-single"}}

        strong_wide, weak_tight = candidate(2, 9), candidate(1, 4)
        batch = [strong_wide, weak_tight]
        self.assertEqual(domination_prune(batch), [strong_wide])
        self.assertEqual(
            domination_prune(batch, keep_more_local=True), batch)
        weak_wide = candidate(1, 16)
        self.assertEqual(
            domination_prune([strong_wide, weak_wide], keep_more_local=True),
            [strong_wide])

    def test_dedup_keeps_equivalent_codes_placed_differently(self):
        item = {"state": _state(), "locality": {
            "radius_squared": Fraction(1), "class": "local-2d-single"}}
        other = {"state": _state(), "locality": {
            "radius_squared": Fraction(4), "class": "local-2d-single"}}
        self.assertEqual(len(dedup_up_to_permutation([item, other])), 1)
        for batch, kept in (([item, other], 2), ([item, dict(item)], 1)):
            self.assertEqual(len(dedup_up_to_permutation(
                batch, split_by_locality=True)), kept)


class DeeperSearchTests(unittest.TestCase):
    def test_chain_carries_the_layout(self):
        chain = plan_chain(_state(), _ledger(), 2, depth=2, layout=LAYOUT,
                           include_disconnected=True,
                           require_locality="local-2d-single")
        self.assertTrue(any(len(e["sequence"]) == 2 for e in chain))
        for entry in chain:
            self.assertEqual(entry["locality"]["class"], "local-2d-single")
        self.assertEqual(json.loads(json.dumps(chain))[0]["locality"],
                         chain[0]["locality"])

    def test_campaign_carries_the_layout(self):
        with tempfile.TemporaryDirectory() as directory:
            log = os.path.join(directory, "campaign.jsonl")
            history = run_campaign(
                _state(), _ledger(), 2, steps=2, layout=LAYOUT,
                include_disconnected=True, objective="radius",
                support_search=False, log_path=log)
            with open(log) as handle:
                logged = [json.loads(line) for line in handle]
        self.assertEqual(json.loads(json.dumps(history)), logged)
        chosen = [r for r in history if r.get("operation")]
        self.assertEqual(len(chosen), 2)
        radii = [Fraction(r["locality"]["radius_squared"]) for r in chosen]
        self.assertLessEqual(radii[1], radii[0])
        self.assertLess(radii[0], Fraction(36))

    def test_chain_continues_below_a_child_with_a_new_qubit(self):
        chain = plan_chain(_state(), _ledger(), 2, depth=2, layout=LAYOUT,
                           include_disconnected=True, structural=False,
                           reduce_by_domination=False)
        below = [e for e in chain if len(e["sequence"]) == 2
                 and e["sequence"][0]["op"] == "E-EXTEND"]
        self.assertTrue(below)
        self.assertTrue(all(e["locality"] is None for e in below))

    def test_campaign_continues_below_a_child_with_a_new_qubit(self):
        def extension_first(*args, **kwargs):
            return sorted(plan(*args, **kwargs),
                          key=lambda r: r["operation"]["op"] != "E-EXTEND")

        with mock.patch("machine.planner.plan", extension_first):
            history = run_campaign(
                _state(), _ledger(), 2, steps=2, layout=LAYOUT,
                include_disconnected=True, structural=False,
                reduce_by_domination=False, support_search=False)
        self.assertEqual(history[0]["operation"]["op"], "E-EXTEND")
        self.assertEqual(len(history), 2)
        self.assertEqual([r["locality"] for r in history], [None, None])

    def test_sector_search_carries_the_layout_to_depth_two(self):
        result = bounded_sector_search(
            _state(), _ledger(), "X", max_depth=2, budget=256,
            objective="radius", layout=LAYOUT, include_disconnected=True,
            structural=False, sector_swap=False)
        self.assertTrue(result["improving"])
        self.assertTrue(any(len(c["sequence"]) == 2
                            for c in result["improving"]))
        for candidate in result["improving"]:
            self.assertEqual(
                candidate["locality"]["radius_squared"],
                interaction_radius_squared(
                    LAYOUT["coordinates"],
                    [row.support for row in candidate["state"].rows]))


if __name__ == "__main__":
    unittest.main()
