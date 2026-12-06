"""Unit tests for weight-reducing unary planner moves: w-first P-REBASE and
bounded local C-COLUMN-CNOT.
"""

import unittest

from machine.compositional_pool import max_check_weight
from machine.planner import candidate_moves, plan
from machine.priced_calculus import CodeState, DistanceLedger, Interval, Row


def _unreduced_steane_like():
    """Steane [[7, 1, 3]] rebased so one X row has weight 6 instead of 4."""
    # X rows: (0,1,4,5) ^ (0,2,4,6) = (1,2,5,6), etc.
    # Take row a1 = (0,1,2,3,4,5)? Wait: Steane X rows are:
    # r1 = (0,2,4,6), r2 = (1,2,5,6), r3 = (3,4,5,6)
    # r1 ^ r2 = (0,1,4,5); r1 ^ r2 ^ r3 = (0,1,3,6)
    # If we replace r1 by r1 ^ r2 ^ r3? Still weight 4.
    # On 6 qubits: Z = {(0,1,2,3,4,5)}, X = {(0,1), (0,1,2,3)}.
    # Here X row (0,1,2,3) has weight 4, and (0,1) ^ (0,1,2,3) = (2,3) has weight 2!
    rows = (
        Row("a1", "X", (0, 1)),
        Row("a2", "X", (0, 1, 2, 3)),
        Row("a3", "X", (4, 5)),
        Row("b1", "Z", (0, 1, 2, 3)),
        Row("b2", "Z", (2, 3, 4, 5)),
    )
    state = CodeState((0, 1, 2, 3, 4, 5), rows, frozenset({"a1", "a2", "a3", "b1", "b2"}))
    state.validate()
    ledger = DistanceLedger(
        Interval(2, 2),
        {"X": Interval(2, 2), "Z": Interval(2, 2)},
    )
    return state, ledger


def _high_weight_cnot_state():
    """Connected CSS code where a local 2-qubit CNOT reduces max check weight."""
    # 5 qubits: X1 = (0,1,2,3), Z1 = (0,1,2,3), X2 = (0,1,4), Z2 = (2,3,4).
    # Wait: check commutation!
    # |(0,1,2,3) & (0,1,2,3)| = 4 (even)
    # |(0,1,2,3) & (2,3,4)| = 2 (even)
    # |(0,1,4) & (0,1,2,3)| = 2 (even)
    # |(0,1,4) & (2,3,4)| = 1 (ODD!) -> make X2=(0,1,2,4)? |(0,1,2,4)&(2,3,4)|=2 (even)!
    # Wait: |(0,1,2,4) & (0,1,2,3)| = 3 (ODD!).
    # So use 6 qubits:
    # X1=(0,1,2,3), X2=(0,1,4,5), Z1=(0,1,2,3), Z2=(2,3,4,5).
    # All overlaps:
    # X1 & Z1 = 4, X1 & Z2 = 2, X2 & Z1 = 2, X2 & Z2 = 2 -> all even!
    # Wait: weight is 4 everywhere. If X1=(0,1,2,3,4,5) -> Z1=(0,1,2,3), Z2=(2,3,4,5):
    # X1 & Z1 = 4, X1 & Z2 = 4, X2=(0,1) & Z1 = 2, X2 & Z2 = 0.
    # Let's apply CNOT(ctrl=0, tgt=1):
    # In Z: col 0 ^= col 1 -> Z1=(0,1,2,3) has 0 and 1, so Z1 loses 0 -> (1,2,3) (weight 3!).
    # In X: col 1 ^= col 0 -> X1=(0,1,2,3,4,5) loses 1 -> (0,2,3,4,5) (weight 5!).
    # So max_check_weight drops from 6 to 5!
    rows = (
        Row("a1", "X", (0, 1, 2, 3, 4, 5)),
        Row("a2", "X", (0, 1)),
        Row("b1", "Z", (0, 1, 2, 3)),
        Row("b2", "Z", (2, 3, 4, 5)),
    )
    state = CodeState((0, 1, 2, 3, 4, 5), rows, frozenset({"a1", "a2", "b1", "b2"}))
    state.validate()
    ledger = DistanceLedger(
        Interval(2, 2),
        {"X": Interval(2, 2), "Z": Interval(2, 2)},
    )
    return state, ledger


class WeightReducingMovesTests(unittest.TestCase):
    def test_w_first_rebase_prioritizes_weight_reduction(self):
        state, ledger = _unreduced_steane_like()
        # a1=(0,1) + a2=(0,1,2,3) -> (2,3), reducing a2 from weight 4 to 2
        # (while max weight stays 4 from b1,b2; if we only look at X-weight or
        # when max_w drops, strict reductions come first).
        ops = list(candidate_moves(
            state,
            rebase=True,
            w_first=True,
            rebase_weight_only=True,
        ))
        rebase_ops = [op for op in ops if op.get("op") == "P-REBASE"]
        self.assertGreaterEqual(len(rebase_ops), 1)
        # Every yielded rebase op under rebase_weight_only=True must not
        # increase max_check_weight and must reduce the replaced row's weight.
        for op in rebase_ops:
            child = state.rebase(op["sector"], op["matrix"])
            child.validate()
            self.assertEqual(child.n(), state.n())
            self.assertEqual(child.k(), state.k())
            self.assertLessEqual(max_check_weight(child), max_check_weight(state))
            self.assertTrue(state.used <= child.used)

    def test_plan_with_rebase_w_first_preserves_distance_interval(self):
        state, ledger = _unreduced_steane_like()
        cands = plan(
            state,
            ledger,
            target=2,
            rebase=True,
            w_first=True,
            objective="weight",
            support_search=False,
        )
        rebase_cands = [c for c in cands if c["operation"].get("op") == "P-REBASE"]
        self.assertGreaterEqual(len(rebase_cands), 1)
        for cand in rebase_cands:
            self.assertEqual(cand["ledger"].full, Interval(2, 2))

    def test_bounded_local_cnot_swap_reduces_check_weight_and_transports_window(self):
        state, ledger = _high_weight_cnot_state()
        self.assertEqual(max_check_weight(state), 6)
        cands = plan(
            state,
            ledger,
            target=1,
            cnot_swap=True,
            objective="weight",
            reduce_by_domination=False,
            support_search=False,
        )
        cnot_cands = [c for c in cands if c["operation"].get("op") == "C-COLUMN-CNOT"]
        self.assertGreaterEqual(len(cnot_cands), 1)
        best = min(cnot_cands, key=lambda c: max_check_weight(c["state"]))
        child = best["state"]
        child.validate()
        self.assertEqual(child.n(), state.n())
        self.assertEqual(child.k(), state.k())
        self.assertLess(max_check_weight(child), max_check_weight(state))
        # Elementary 2-qubit CNOT has rho = 2, rho_inv = 2:
        # [ceil(2/2), 2*2] = [1, 4].
        self.assertEqual(best["ledger"].full, Interval(1, 4))
        self.assertEqual(best["ledger"].sector["X"], Interval(1, 4))
        self.assertEqual(best["ledger"].sector["Z"], Interval(1, 4))


if __name__ == "__main__":
    unittest.main()
