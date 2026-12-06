"""Tests for lower-bound transport, pruning, and inflation detection."""

import unittest

from machine.intervals import DistanceLedger, Interval
from machine.planner import (
    detect_candidate_inflation,
    new_applicability_record,
    plan,
    prune_by_lower_bound,
)
from machine.priced_calculus import (
    CodeState,
    Malformed,
    NoDerivation,
    Row,
    apply_operation,
)


def _steane_like_state():
    # Simple well-formed CSS state on 4 qubits with X{0,1,2,3} and Z{0,1,2,3}
    return CodeState(
        (0, 1, 2, 3),
        (
            Row("a9001", "X", (0, 1, 2, 3)),
            Row("b9001", "Z", (0, 1, 2, 3)),
        ),
        frozenset(("a9001", "b9001")),
    )


def _sourced_ledger(d_val=2):
    return DistanceLedger(
        Interval(d_val, d_val),
        {"X": Interval(d_val, d_val), "Z": Interval(d_val, d_val)},
        conditions=[{"cell": "input lower bound", "property": "d", "source": "test"}],
    )


class TestLowerBoundPropagationAndHardening(unittest.TestCase):
    def test_unpriced_add_check_carries_lower_bounds_without_duplicate_conditions(self):
        parent = _steane_like_state()
        ledger = _sourced_ledger(2)
        op = {"op": "C-ADD-CHECK", "sector": "X", "support": [0, 1]}
        child = apply_operation(parent, op)
        out1 = ledger.propagate(op, child, parent_state=parent)
        self.assertEqual(out1.full.lower, 2)
        self.assertEqual(out1.sector["X"].lower, 2)
        self.assertEqual(out1.sector["Z"].lower, 2)
        op2 = {"op": "C-ADD-CHECK", "sector": "Z", "support": [2, 3]}
        child2 = apply_operation(child, op2)
        out2 = out1.propagate(op2, child2, parent_state=child)
        add_conds = [
            c for c in out2.conditions
            if c.get("cell") == "C-ADD-CHECK" and c.get("status") == "structural"
        ]
        self.assertEqual(len(add_conds), 1)

    def test_empty_lower_bounds_hypothesis_is_noop(self):
        parent = _steane_like_state()
        ledger = _sourced_ledger(2)
        op = {"op": "C-SKIP"}
        out = ledger.propagate(op, parent, parent_state=parent, hypothesis={"lower_bounds": {}})
        self.assertEqual(out.full.lower, 2)

    def test_add_check_strict_improvement_carries_and_raises(self):
        parent = _steane_like_state()
        ledger = _sourced_ledger(2)
        op = {"op": "C-ADD-CHECK", "sector": "X", "support": [0, 1]}
        child = apply_operation(parent, op)
        out = ledger.propagate(
            op,
            child,
            parent_state=parent,
            hypothesis={
                "strict_improvement": {
                    "base_distance": 2,
                    "all_minimum_classes_killed": True,
                    "enumeration_id": "enum-test-1",
                }
            },
        )
        self.assertEqual(out.full.lower, 3)
        self.assertIsNone(out.full.upper)

    def test_unsourced_bounds_raise_no_derivation_or_malformed(self):
        parent = _steane_like_state()
        ledger = _sourced_ledger(2)
        op = {"op": "C-ADD-CHECK", "sector": "X", "support": [0, 1]}
        child = apply_operation(parent, op)
        with self.assertRaises(NoDerivation):
            ledger.propagate(
                op, child, parent_state=parent,
                hypothesis={"lower_bounds": {"d": 3}},
            )
        with self.assertRaises(NoDerivation):
            ledger.propagate(
                op, child, parent_state=parent,
                hypothesis={
                    "strict_improvement": {
                        "base_distance": 2,
                        "all_minimum_classes_killed": True,
                    }
                },
            )
        with self.assertRaises(Malformed):
            DistanceLedger.for_constructed(parent, lower_bounds={"d": 2})

    def test_contradictory_witness_or_price_raises_no_derivation(self):
        parent = _steane_like_state()
        ledger = _sourced_ledger(3)
        # Weight-2 Z logical [0, 1] commutes with X{0,1,2,3} and is not in Z{0,1,2,3} span
        with self.assertRaises(NoDerivation):
            ledger.propagate(
                {"op": "C-SKIP"},
                parent,
                observations={"Z": [0, 1]},
            )


class TestInflationDetectionAndPruning(unittest.TestCase):
    def test_detect_inflation_flags_upper_and_lower_contradictions_separately(self):
        state = _steane_like_state()
        ledger = _sourced_ledger(3)
        res_ok = ledger.detect_inflation(state, reported_distance=3)
        self.assertFalse(res_ok["inflated"])
        self.assertFalse(res_ok["lower_contradiction"])
        self.assertFalse(res_ok["contradiction"])
        self.assertEqual(res_ok["full_lower"], 3)

        # Reported distance above full.upper flags inflation (not lower_contradiction).
        res_high = ledger.detect_inflation(state, reported_distance=10)
        self.assertTrue(res_high["inflated"])
        self.assertFalse(res_high["lower_contradiction"])
        self.assertTrue(res_high["contradiction"])
        self.assertEqual(ledger.full.lower, 3)

        # When upper is +inf (None), high reported distance is not inflated and never raises lower.
        unbounded_upper = DistanceLedger(
            Interval(3, None),
            {"X": Interval(3, None), "Z": Interval(3, None)},
        )
        res_unbounded = unbounded_upper.detect_inflation(state, reported_distance=10)
        self.assertFalse(res_unbounded["inflated"])
        self.assertFalse(res_unbounded["contradiction"])

        # Reported distance below carried lower bound flags lower_contradiction (not inflated).
        res_bad = ledger.detect_inflation(state, reported_distance=2)
        self.assertFalse(res_bad["inflated"])
        self.assertTrue(res_bad["lower_contradiction"])
        self.assertTrue(res_bad["contradiction"])
        with self.assertRaises(NoDerivation):
            ledger.detect_inflation(state, reported_distance=2, raise_on_contradiction=True)

        # Witness lighter than carried lower bound flags lower_contradiction only when state is given.
        res_no_state = ledger.detect_inflation(None, witnesses={"Z": [[0, 1]]})
        self.assertFalse(res_no_state["contradiction"])
        res_wit = ledger.detect_inflation(state, witnesses={"Z": [[0, 1]]})
        self.assertTrue(res_wit["lower_contradiction"])
        self.assertFalse(res_wit["inflated"])

    def test_prune_by_lower_bound_and_plan_hooks(self):
        state = _steane_like_state()
        ledger = _sourced_ledger(2)
        diag = new_applicability_record()
        all_cands = plan(state, ledger, target=3, structural=False)
        self.assertTrue(all_cands)

        # Prune candidates whose carried lower bound falls below 2.
        pruned_cands = plan(
            state, ledger, target=3, structural=False,
            min_child_lower=2, diagnostics=diag,
        )
        for cand in pruned_cands:
            if cand["ledger"].full.lower is not None:
                self.assertGreaterEqual(cand["ledger"].full.lower, 2)
        # C-DELETE-CHECK resets lower to 0 so it should be dropped under min_lower.
        self.assertGreater(diag["C-DELETE-CHECK"]["min_lower"], 0)
        self.assertEqual(diag["C-DELETE-CHECK"]["max_lower_drop"], 0)

        # max_lower_drop records under its own drop reason separate from min_lower.
        diag_drop = new_applicability_record()
        plan(state, ledger, target=3, structural=False,
             max_lower_drop=0, diagnostics=diag_drop)
        self.assertGreater(diag_drop["C-DELETE-CHECK"]["max_lower_drop"], 0)
        self.assertEqual(diag_drop["C-DELETE-CHECK"]["min_lower"], 0)

        # Standalone prune_by_lower_bound with max_drop=0 drops C-DELETE-CHECK.
        filtered = prune_by_lower_bound(all_cands, parent_ledger=ledger, max_drop=0)
        self.assertTrue(all(
            c["ledger"].full.lower is None or c["ledger"].full.lower >= 2
            for c in filtered
        ))

        # detect_candidate_inflation helper works on planner candidates.
        cand = {"state": state, "ledger": _sourced_ledger(2)}
        info_ok = detect_candidate_inflation(cand, reported_distance=2)
        self.assertFalse(info_ok["inflated"])
        info_bad = detect_candidate_inflation(cand, reported_distance=1)
        self.assertTrue(info_bad["lower_contradiction"])
        self.assertFalse(info_bad["inflated"])
        info_inflated = detect_candidate_inflation(cand, reported_distance=3)
        self.assertTrue(info_inflated["inflated"])
        self.assertFalse(info_inflated["lower_contradiction"])


if __name__ == "__main__":
    unittest.main()
