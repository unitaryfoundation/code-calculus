"""The board-seeded neighbourhood source and the reachability prune.

Offline: parents are small in-memory entries (the [[72, 12, 6]] bivariate
bicycle code and a two-block code over a metacyclic group), so no board
checkout is needed. The prune tests pin soundness: a candidate is dropped
only on a witness lighter than the threshold.
"""

import itertools
import random
import unittest

from machine.frontier_search import FrontierSearch
from machine.intervals import validate_witness
from machine.neighbourhood_source import (
    NeighbourhoodSource,
    _abelian_info,
    _canonical_abelian,
    _table_info,
    build_presentation,
    depth_schedule,
    detect_abelian_presentation,
    load_parents,
    metacyclic_table,
    neighbours,
    parse_supports,
    reach_prune,
    reach_threshold,
    rebuild_parent,
    screening_trials,
)
from machine.state import Malformed

BB72_A = [(3, 0), (0, 1), (0, 2)]
BB72_B = [(0, 3), (1, 0), (2, 0)]


def _full_rows(info, a, b):
    """Every X and Z row of the two-block code (none dropped), as supports."""
    elements, index = info["elements"], info["index"]
    mul, inv = info["mul"], info["inv"]
    ell = len(elements)
    xs, zs = [], []
    for h in elements:
        xs.append(sorted([index[mul(inv(g), h)] for g in a]
                         + [ell + index[mul(h, inv(g))] for g in b]))
        zs.append(sorted([index[mul(h, g)] for g in b]
                         + [ell + index[mul(g, h)] for g in a]))
    return xs, zs


def _entry(info, a, b, *, d, construction, family, k=None):
    state = build_presentation({"info": info, "a": a, "b": b})
    xs, zs = _full_rows(info, a, b)
    return {"code_type": "CSS", "n": state.n(), "k": state.k() if k is None else k,
            "distance": {"d": d}, "family": family,
            "provenance": {"construction": construction},
            "checks": {"X": xs, "Z": zs}}


def bb72_entry(**kwargs):
    kwargs.setdefault("construction",
                      "Bivariate bicycle on Z_6 x Z_6 with A = x^3 + y + y^2 and "
                      "B = y^3 + x + x^2, H_X = [A | B], H_Z = [B^T | A^T].")
    kwargs.setdefault("family", "bivariate-bicycle")
    return _entry(_abelian_info((6, 6)), BB72_A, BB72_B, d=6, **kwargs)


META_A, META_B = [0, 1, 3], [0, 4]


def meta_entry():
    info = _table_info(metacyclic_table(7, 3, 2))
    return _entry(info, META_A, META_B, d=3, family="2bga-nonabelian",
                  construction="Two-block group algebra code over the metacyclic "
                               "group Z_7 x|_2 Z_3 (element (i,j) at index i*3+j), "
                               "a=[0, 1, 3], b=[0, 4].")


class RebuildTests(unittest.TestCase):

    def test_supports_are_parsed_from_text(self):
        found = parse_supports("A = x^3 + y + y^2 and B = y^3 + x + x^2")
        self.assertIn((BB72_A, BB72_B, "monomial"), found)
        found = parse_supports("supports a=[1, 2, 5], b=[0, 7]")
        self.assertIn(([1, 2, 5], [0, 7], "index"), found)

    def test_bivariate_bicycle_rebuilds_from_text(self):
        parent, reason = rebuild_parent(bb72_entry(), "72-12-6")
        self.assertIsNone(reason)
        self.assertEqual(parent["point"], (72, 12, 6, 6))
        self.assertEqual((parent["state"].n(), parent["state"].k()), (72, 12))
        self.assertEqual(parent["family"], "bivariate-bicycle")
        self.assertEqual(parent["rebuilt_from"], "construction text")
        self.assertTrue(parent["checks_match"])

    def test_metacyclic_rebuilds_from_text(self):
        entry = meta_entry()
        parent, reason = rebuild_parent(entry, "meta", use_gap=False)
        self.assertIsNone(reason)
        self.assertEqual(parent["family"], "metacyclic")
        self.assertEqual((parent["state"].n(), parent["state"].k()),
                         (entry["n"], entry["k"]))
        self.assertTrue(parent["checks_match"])

    def test_rebuild_from_checks_when_text_names_nothing(self):
        entry = bb72_entry(construction="Generalized bicycle", family="generalized-bicycle")
        parent, reason = rebuild_parent(entry, "72-12-6")
        self.assertIsNone(reason)
        self.assertEqual(parent["rebuilt_from"], "check matrix")
        self.assertTrue(parent["checks_match"])
        self.assertEqual(parent["state"].k(), 12)
        self.assertTrue(list(detect_abelian_presentation(entry)))

    def test_mismatched_k_is_skipped_with_a_reason(self):
        parent, reason = rebuild_parent(bb72_entry(k=10), "72-10-6")
        self.assertIsNone(parent)
        self.assertIn("does not match", reason)

    def test_load_parents_reports_per_family(self):
        board = {"72-12-6": bb72_entry(), "meta": meta_entry(),
                 "odd": {"code_type": "CSS", "n": 7, "k": 1, "distance": {"d": 3},
                         "family": "generalized-bicycle", "checks": {"X": [], "Z": []}}}
        parents, report = load_parents(board, use_gap=False)
        self.assertEqual(len(parents), 2)
        self.assertEqual(report["bivariate-bicycle"]["rebuilt"], 1)
        self.assertEqual(report["2bga-nonabelian"]["exact"], 1)
        self.assertEqual(report["generalized-bicycle"]["skipped"],
                         {"odd n: not a two-block code": 1})


class NeighbourTests(unittest.TestCase):

    def setUp(self):
        self.parent, _ = rebuild_parent(bb72_entry(), "72-12-6")
        self.meta, _ = rebuild_parent(meta_entry(), "meta", use_gap=False)

    def test_abelian_replacements_are_unique_up_to_translation(self):
        pres = self.parent["presentation"]
        info = pres["info"]
        found = list(neighbours(pres))
        keys = [_canonical_abelian(info, p["a"], p["b"]) for p, _ in found]
        self.assertEqual(len(keys), len(set(keys)))
        self.assertNotIn(_canonical_abelian(info, pres["a"], pres["b"]), keys)
        # Brute force: every one-term replacement, up to joint translation.
        expected = set()
        for side in "ab":
            support = list(pres[side])
            for pos, new in itertools.product(range(len(support)), info["elements"]):
                if new in support:
                    continue
                changed = support[:pos] + [new] + support[pos + 1:]
                a, b = (changed, pres["b"]) if side == "a" else (pres["a"], changed)
                expected.add(_canonical_abelian(info, a, b))
        expected.discard(_canonical_abelian(info, pres["a"], pres["b"]))
        self.assertEqual(set(keys), expected)
        self.assertLessEqual(len(keys), 3 * 33 * 2)
        for child, move in found:
            self.assertEqual(move["move"], "one-term replacement")
            self.assertEqual(len(child["a"]) + len(child["b"]), 6)

    def test_nonabelian_counts_are_exact(self):
        pres = self.meta["presentation"]
        size = len(pres["info"]["elements"])
        found = list(neighbours(pres, moves=("replace", "drop")))
        replace = [m for _, m in found if m["move"] == "one-term replacement"]
        drop = [m for _, m in found if m["move"] == "one-term deletion"]
        self.assertEqual(len(replace), 3 * (size - 3) + 2 * (size - 2))
        self.assertEqual(len(drop), 3 + 2)
        keys = [(tuple(sorted(p["a"])), tuple(sorted(p["b"]))) for p, _ in found]
        self.assertEqual(len(keys), len(set(keys)))

    def test_two_term_samples_change_two_terms(self):
        pres = self.parent["presentation"]
        found = list(neighbours(pres, moves=(), two_term_samples=20,
                                rng=random.Random(1)))
        self.assertTrue(found)
        for _, move in found:
            self.assertEqual(len(move["changes"]), 2)


class ReachTests(unittest.TestCase):

    def setUp(self):
        self.state = build_presentation({"info": _abelian_info((6, 6)),
                                         "a": BB72_A, "b": BB72_B})

    def test_threshold(self):
        board = [(72, 12, 6, 6)]
        self.assertEqual(reach_threshold(72, 12, 6, board), 7)
        self.assertEqual(reach_threshold(80, 12, 7, board), 7)
        self.assertEqual(reach_threshold(72, 13, 6, board), 1)
        self.assertEqual(reach_threshold(72, 12, 5, board), 1)
        self.assertEqual(reach_threshold(70, 12, 6, board), 1)

    def test_prune_never_drops_at_or_below_the_true_distance(self):
        # d = 6: no witness lighter than 6 exists, so nothing is dropped.
        for seed in range(4):
            for d_star in (2, 5, 6):
                out = reach_prune(self.state, d_star, seed=seed, schedule=[12, 48])
                self.assertFalse(out["drop"])
                self.assertGreaterEqual(out["d_upper"], d_star)

    def test_prune_drops_when_a_witness_is_below_the_threshold(self):
        out = reach_prune(self.state, 7, seed=0, schedule=[12, 48, 192])
        self.assertTrue(out["drop"])
        self.assertLess(out["d_upper"], 7)
        for side, support in out["witnesses"].items():
            validate_witness(self.state, side, support, len(support))

    def test_survivor_returns_its_witnesses(self):
        out = reach_prune(self.state, 6, seed=0, schedule=[48])
        self.assertTrue(out["witnesses"])
        self.assertEqual(out["d_upper"], min(len(s) for s in out["witnesses"].values()))

    def test_depth_grows_with_n_and_threshold(self):
        self.assertEqual(screening_trials(50, 5), 100)
        self.assertLess(screening_trials(100, 10), screening_trials(300, 10))
        self.assertLess(screening_trials(300, 10), screening_trials(600, 10))
        self.assertLess(screening_trials(300, 10), screening_trials(300, 30))
        self.assertEqual(screening_trials(10000, 100, cap=500), 500)
        stages = depth_schedule(300, 20, probe=12)
        self.assertEqual(stages[0], 12)
        self.assertEqual(sum(stages), screening_trials(300, 20))
        self.assertTrue(all(b >= a for a, b in zip(stages, stages[1:-1])))


class SourceTests(unittest.TestCase):

    def setUp(self):
        self.parent, _ = rebuild_parent(bb72_entry(), "72-12-6")
        self.board = [(72, 12, 6, 6), (72, 8, 8, 6)]

    def test_candidates_carry_the_parent_link(self):
        source = NeighbourhoodSource([self.parent], self.board, chunk=64,
                                     prune_kwargs={"schedule": [12, 24]})
        out = source.propose(6, beam=[], rng=random.Random(0))
        stats = source.stats["bivariate-bicycle"]
        self.assertEqual(stats["kept"], len(out))
        self.assertEqual(stats["screened"], stats["kept"] + stats["pruned"])
        for cand in out:
            prov = cand["provenance"]
            self.assertEqual(prov["parent"], "codes/72-12-6.json")
            self.assertEqual(prov["operation"], "L-GROUP-ALGEBRA")
            self.assertGreaterEqual(cand["state"].k(), 1)
            upper = cand["ledger"].full.upper
            # A kept candidate's upper bound is at least its threshold.
            self.assertTrue(upper is None or upper >= prov["reach"]["d_star"])
            self.assertEqual(cand["ledger"].full.lower, 0)

    def test_same_d_mode_targets_higher_k_or_lower_w(self):
        # A k = 8 neighbour of the [[72, 12, 6]] code as the parent: the
        # [[72, 12, 6]] code is then one of its same-d, higher-k neighbours.
        pres = next(p for p, _ in neighbours(self.parent["presentation"])
                    if build_presentation(p).k() == 8)
        parent = dict(self.parent, presentation=pres, state=build_presentation(pres),
                      point=(72, 8, 6, 6), slug="72-8-6")
        board = [(72, 8, 6, 6)]
        source = NeighbourhoodSource([parent], board, mode="same-d",
                                     prune=False, chunk=1000)
        out = source.propose(1000, beam=[], rng=random.Random(0))
        self.assertTrue(source.exhausted())
        self.assertTrue(out)
        self.assertIn((72, 12), [(c["state"].n(), c["state"].k()) for c in out])
        for cand in out:
            k, w = cand["state"].k(), cand["state"].w()
            self.assertTrue((k > 8 and w <= 6) or (k == 8 and w < 6), (k, w))
            self.assertLessEqual(reach_threshold(72, k, w, board), 6)
        ranks = [c["state"].k() for c in out]
        self.assertEqual(ranks, sorted(ranks, reverse=True))
        stats = source.stats["bivariate-bicycle"]
        self.assertEqual(stats["enumerated"],
                         stats["k_zero"] + stats["disconnected"] + stats["off_target"] + stats["kept"]
                         + stats["refused"])

    def test_unknown_mode_is_refused(self):
        with self.assertRaises(Malformed):
            NeighbourhoodSource([self.parent], self.board, mode="nope")

    def test_runs_inside_the_frontier_search(self):
        source = NeighbourhoodSource([self.parent], self.board, chunk=32,
                                     prune_kwargs={"schedule": [12]})
        search = FrontierSearch(self.board, [source], confirm=False,
                                search={"budget": 1, "max_weight": 1,
                                        "information_set_trials": 8})
        report = search.run(rounds=1, per_round=3)
        self.assertEqual(report["sources"]["neighbourhood"]["rounds"], 1)


if __name__ == "__main__":
    unittest.main()
