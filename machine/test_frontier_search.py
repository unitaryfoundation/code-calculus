"""Candidate sources and the frontier search.

Offline: the boards are small lists of ``(n, k, d, w)`` points. The search
is search control, so these tests pin its bookkeeping (screens, statuses,
source choice, stopping) and that ``d`` stays an upper bound unless a
verifier answers.
"""

import json
import random
import unittest

from machine.compositional_pool import predict_concat_params, predict_product_params
from machine.constructors import construct
from machine.discovery_sources import FactorSource, TwoBlockSource, UnarySource
from machine.frontier_search import FrontierSearch, state_fingerprint
from machine.intervals import DistanceLedger
from machine.intervals import Interval
from machine.priced_calculus import Malformed
from machine.state import CodeState, Row
from machine.test_planner_reach import toric
from machine.witness_search import information_set_witness

# The [[72, 12, 6]] bivariate bicycle code.
BB72 = {"constructor": "L-GROUP-ALGEBRA", "group": [6, 6],
        "a": [(3, 0), (0, 1), (0, 2)], "b": [(0, 3), (1, 0), (2, 0)]}


def _built(spec, source="test"):
    state = construct(spec)["state"]
    return {"source": source, "state": state,
            "ledger": DistanceLedger.for_constructed(state), "provenance": {}}


class _Fixed:
    """A source that hands out a fixed list once."""

    def __init__(self, name, candidates):
        self.name = name
        self.candidates = list(candidates)

    def propose(self, budget, *, beam, rng):
        out, self.candidates = self.candidates[:budget], self.candidates[budget:]
        for c in out:
            c["source"] = self.name
        return out


def _rep_code(sector, n=3):
    """The repetition code of length ``n`` with checks in one sector."""
    rows = tuple(Row(("a" if sector == "X" else "b") + str(i + 1), sector, (i, i + 1))
                 for i in range(n - 1))
    return CodeState(tuple(range(n)), rows, frozenset(r.id for r in rows))


def _exact_ledger(dx, dz):
    return DistanceLedger(Interval(min(dx, dz), min(dx, dz)),
                          {"X": Interval(dx, dx), "Z": Interval(dz, dz)})


class SectorPredictionTests(unittest.TestCase):
    """Predictions bound each sector, not the product of full distances."""

    def test_unbalanced_factors_are_not_underestimated(self):
        from machine.oracle import exact_distances
        from machine.constructors import css_tensor_product
        a, b = _rep_code("Z"), _rep_code("X")          # (d_X, d_Z) = (3, 1), (1, 3)
        la, lb = _exact_ledger(3, 1), _exact_ledger(1, 3)
        child, _ = css_tensor_product(a, b)
        exact = exact_distances(child)["d"]
        self.assertEqual(exact, 3)
        self.assertEqual(predict_product_params(a, la, b, lb)[2], 3)
        self.assertGreaterEqual(predict_concat_params(a, la, b, lb)[2], 3)

    def test_no_sector_endpoint_predicts_nothing(self):
        a = _rep_code("Z")
        unknown = DistanceLedger.for_constructed(a)
        self.assertIsNone(predict_product_params(a, unknown, a, unknown)[2])

    def test_equivalent_factors_are_kept_once(self):
        a = _rep_code("Z")
        relabeled = CodeState((0, 1, 2), (Row("b1", "Z", (0, 2)), Row("b2", "Z", (1, 2))),
                              frozenset({"b1", "b2"}))
        factors = [{"state": a, "ledger": _exact_ledger(3, 1), "label": "a"},
                   {"state": relabeled, "ledger": _exact_ledger(3, 1), "label": "b"}]
        source = FactorSource(factors, [(1000, 1, 1, 99)])
        self.assertEqual([f["label"] for f in source.factors], ["a"])


class TwoBlockSourceTests(unittest.TestCase):

    def test_samples_have_logicals_and_are_deterministic(self):
        board = [(72, 12, 6, 6)]
        a = TwoBlockSource([24, 30, 36], board).propose(4, beam=[], rng=random.Random(5))
        b = TwoBlockSource([24, 30, 36], board).propose(4, beam=[], rng=random.Random(5))
        self.assertTrue(a)
        self.assertEqual([state_fingerprint(c["state"]) for c in a],
                         [state_fingerprint(c["state"]) for c in b])
        for c in a:
            self.assertGreaterEqual(c["state"].k(), 1)
            self.assertIn(c["state"].n(), (24, 30, 36))
            self.assertEqual(c["ledger"].full.upper, None)  # [0, +inf) until searched

    def test_sparse_lengths_weigh_more_and_sizes_are_checked(self):
        source = TwoBlockSource([24, 30], [(24, 2, 4, 6)] * 3)
        self.assertLess(source.weights[0], source.weights[1])
        with self.assertRaises(Malformed):
            TwoBlockSource([7], [])


class FactorSourceTests(unittest.TestCase):

    def _factor(self, spec, label):
        built = _built(spec)
        return {"state": built["state"], "ledger": built["ledger"], "label": label}

    def test_builds_products_and_runs_out(self):
        rep3 = [[1, 1, 0], [0, 1, 1]]
        factor = self._factor({"constructor": "L-HGP", "H1": rep3, "H2": rep3}, "hgp3")
        source = FactorSource([factor], [(1000, 1, 1, 99)], operations=["A-PRODUCT"])
        out = source.propose(5, beam=[], rng=random.Random(0))
        self.assertEqual(len(out), 1)
        self.assertEqual(out[0]["provenance"]["operation"]["op"], "A-PRODUCT")
        self.assertTrue(source.exhausted())

    def test_a_dominated_prediction_is_not_built(self):
        rep3 = [[1, 1, 0], [0, 1, 1]]
        factor = self._factor({"constructor": "L-HGP", "H1": rep3, "H2": rep3}, "hgp3")
        tightened = dict(factor, ledger=factor["ledger"].propagate(
            {"op": "C-SKIP"}, factor["state"], observations={
                side: list(information_set_witness(factor["state"], side, trials=8)[0])
                for side in "XZ"}))
        # Any product of [[13,1,3]] with itself is dominated by this point.
        source = FactorSource([tightened], [(1, 9, 99, 1)], operations=["A-PRODUCT"])
        self.assertEqual(source.propose(5, beam=[], rng=random.Random(0)), [])


class UnarySourceTests(unittest.TestCase):

    def test_children_of_the_beam(self):
        state = toric(3)
        beam = [{"state": state, "ledger": DistanceLedger.for_constructed(state),
                 "label": "toric3"}]
        out = UnarySource({"E-PEEL": True}).propose(3, beam=beam, rng=random.Random(0))
        self.assertTrue(out)
        for c in out:
            self.assertEqual(c["provenance"]["operation"]["op"], "E-PEEL")
            self.assertEqual(c["provenance"]["parent"], "toric3")


class FrontierSearchTests(unittest.TestCase):

    def test_statuses(self):
        bb = _built(BB72)
        dup = _built(BB72)
        disconnected = _built({"constructor": "L-HGP", "H1": [[1, 1]], "H2": [[1, 1]]})
        disconnected["state"] = construct({"constructor": "A-DOUBLE", "state": toric(2),
                                           "wiring": {}})["state"]
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])])
        for c in (bb, dup, disconnected):
            c["source"] = "s"
        statuses = [search.evaluate(c) for c in (bb, dup, disconnected)]
        self.assertEqual(statuses, ["promising", "duplicate", "disconnected"])
        self.assertEqual(bb["d_upper"], 6)
        self.assertEqual(bb["d_status"], "upper bound")

        for board, expected in (([(70, 12, 6, 6)], "dominated"),
                                ([(72, 12, 6, 8)], "occupied")):
            fresh = _built(BB72)
            search = FrontierSearch(board, [_Fixed("s", [])])
            self.assertEqual(search.evaluate(dict(fresh, source="s")), expected)

    def test_a_verifier_can_refute(self):
        search = FrontierSearch([(72, 12, 5, 6)], [_Fixed("s", [])],
                                verifier=lambda state: {"d": 5})
        candidate = dict(_built(BB72), source="s")
        self.assertEqual(search.evaluate(candidate), "refuted")
        self.assertEqual(search.stats["s"]["refuted"], 1)

    def test_a_failed_gate_is_never_promising(self):
        def gate(answer):
            def verify(state, ledger):
                return answer
            verify.takes_ledger = True
            return verify
        refuting = {"d": 5, "passes": False, "tier": None,
                    "failed": ["distance_not_refuted"]}
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])], verifier=gate(refuting))
        candidate = dict(_built(BB72), source="s")
        self.assertEqual(search.evaluate(candidate), "refuted")
        self.assertEqual(candidate["d_status"], "refuted by gate")
        self.assertEqual(search.stats["s"]["promising"], 0)
        failing = {"d": None, "passes": False, "tier": None, "failed": ["schema_valid"]}
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])], verifier=gate(failing))
        self.assertEqual(search.evaluate(dict(_built(BB72), source="s")), "rejected")

    def test_a_verifier_answer_equal_to_the_witness_is_verified(self):
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])],
                                verifier=lambda state: 6)
        candidate = dict(_built(BB72), source="s")
        self.assertEqual(search.evaluate(candidate), "promising")
        self.assertEqual(candidate["d_status"], "verified")
        above = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])],
                               verifier=lambda state: 9)
        candidate = dict(_built(BB72), source="s")
        above.evaluate(candidate)
        self.assertEqual(candidate["d_status"], "verifier disagrees with witness")
        self.assertEqual(candidate["point"][2], 6)

    def test_no_witness_is_counted_as_unmeasured(self):
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])],
                                search={"budget": 1, "max_weight": 1,
                                        "information_set_trials": 0})
        self.assertEqual(search.evaluate(dict(_built(BB72), source="s")), "unmeasured")
        self.assertEqual(search.stats["s"]["unmeasured"], 1)
        self.assertEqual(search.stats["s"]["dominated"], 0)

    def test_untried_sources_first_and_dry_sources_stop(self):
        dry = _Fixed("dry", [dict(_built({"constructor": "L-HGP", "H1": [[1, 1, 0], [0, 1, 1]],
                                          "H2": [[1, 1, 0], [0, 1, 1]]}))])
        good = _Fixed("good", [_built(BB72)])
        # The board holds the HGP point, so the "dry" source yields nothing.
        search = FrontierSearch([(13, 1, 3, 4)], [dry, good], patience=1)
        report = search.run(rounds=10, per_round=1)
        self.assertEqual([r["source"] for r in report["rounds"]][:2], ["dry", "good"])
        self.assertTrue(report["sources"]["dry"]["stopped"])
        self.assertEqual(report["sources"]["good"]["promising"], 1)
        self.assertEqual(report["promising"][0]["d"], 6)
        json.dumps(report)

    def test_an_empty_source_reports_why_it_stopped(self):
        # A-QUOTIENT and L-CLIFFORD-IMAGE run alone evaluated nothing, with
        # no word on why.
        from machine.composite_sources import CliffordImageSource, QuotientSource
        # Not CSS after any single-qubit Cliffords: XZZX on four qubits has
        # an anticommuting pair at every local frame (the [[5,1,3]] code).
        five = {"name": "5-1-3", "n": 5, "code_type": "stabilizer", "checks": {"S": [
            {"X": [0, 3], "Z": [1, 2]}, {"X": [1, 4], "Z": [2, 3]},
            {"X": [0, 2], "Z": [3, 4]}, {"X": [1, 3], "Z": [0, 4]}]}}
        big = dict(five, name="big", n=500)
        search = FrontierSearch([(13, 1, 3, 4)],
                                [QuotientSource(), CliffordImageSource([five, big])])
        report = search.run(rounds=4, per_round=2)
        quotient = report["sources"]["A-QUOTIENT"]
        self.assertEqual(quotient["evaluated"], 0)
        self.assertEqual(quotient["stop_reason"], "proposed nothing")
        self.assertEqual(quotient["diagnostics"]["beam_empty"], 1)
        self.assertEqual(quotient["diagnostics"]["parents_considered"], 0)
        clifford = report["sources"]["L-CLIFFORD-IMAGE"]
        self.assertEqual(clifford["stop_reason"], "proposed nothing")
        self.assertEqual(clifford["diagnostics"]["above_max_n"], 1)
        self.assertEqual(clifford["diagnostics"]["checked"], 1)
        self.assertEqual(clifford["diagnostics"]["no_lc_image"], 1)
        json.dumps(report)

    def test_quotient_diagnostics_count_the_parents(self):
        from machine.composite_sources import QuotientSource
        source = QuotientSource(max_parent_n=50)
        bb = _built(BB72)
        beam = [{"state": bb["state"], "ledger": bb["ledger"], "label": "bb72"}]
        source.propose(4, beam=beam, rng=None)
        counts = source.diagnostics()
        self.assertEqual(counts["parents_considered"], 1)
        self.assertEqual(counts["parent_too_large"], 1)
        source.max_parent_n = 400
        source.propose(4, beam=beam + beam, rng=None)
        counts = source.diagnostics()
        self.assertEqual(counts["parents_considered"], 3)
        self.assertEqual(counts["parent_already_tried"], 1)

    def test_the_report_keeps_only_the_frontier_of_finds(self):
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])])
        weak = {"point": (80, 12, 6, 8), "source": "s"}
        search._record_find(weak)
        strong = dict(_built(BB72), source="s")
        self.assertEqual(search.evaluate(strong), "promising")
        search._record_find(strong)
        self.assertEqual([c["point"] for c in search.found], [(72, 12, 6, 6)])
        # The same point again (here the same code, past the duplicate
        # screen) is superseded.
        again = dict(_built(BB72), source="s")
        search.seen.clear()
        self.assertEqual(search.evaluate(again), "superseded")

    def test_confirmation_lowers_an_overestimated_distance(self):
        candidate = dict(_built(BB72), source="s")
        state = candidate["state"]
        heavy = {}
        for side in ("X", "Z"):
            # A lightest logical plus a disjoint stabilizer row: still a
            # logical of the same class, twice as heavy.
            light = information_set_witness(state, side, trials=16)[0]
            row = next(r for r in state.sector_rows(side)
                       if not set(r.support) & set(light))
            heavy[side] = sorted(set(light) ^ set(row.support))
        candidate["ledger"] = candidate["ledger"].propagate(
            {"op": "C-SKIP"}, state, observations=heavy)
        weak = {"budget": 1, "max_weight": 1, "information_set_trials": 0}
        unconfirmed = FrontierSearch([(72, 12, 6, 6)], [_Fixed("s", [])], search=weak,
                                     confirm=False)
        self.assertEqual(unconfirmed.evaluate(dict(candidate)), "promising")
        search = FrontierSearch([(72, 12, 6, 6)], [_Fixed("s", [])], search=weak)
        self.assertEqual(search.evaluate(candidate), "refuted on confirmation")
        self.assertEqual(candidate["point"][2], 6)
        self.assertEqual(search.stats["s"]["refuted_on_confirm"], 1)

    def test_distance_floor(self):
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])], min_distance=7)
        self.assertEqual(search.evaluate(dict(_built(BB72), source="s")),
                         "below min distance")

    def test_needs_a_board_and_distinct_sources(self):
        with self.assertRaises(Malformed):
            FrontierSearch([], [_Fixed("s", [])])
        with self.assertRaises(Malformed):
            FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", []), _Fixed("s", [])])


if __name__ == "__main__":
    unittest.main()
