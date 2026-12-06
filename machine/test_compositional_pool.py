"""Unit tests for pool-level E-GLUE, A-CONCAT, and A-PRODUCT planning."""

import unittest

from machine.connectivity import is_tanner_connected
from machine.constructors import construct
from machine.compositional_pool import (
    ParentPool,
    board_annotation,
    board_objective_improvement,
    load_board,
    relabel_disjoint,
)
from machine.planner import new_applicability_record, plan_pool, run_pool_campaign
from machine.priced_calculus import CodeState, DistanceLedger, Interval, Row


def _steane_713():
    """Steane [[7, 1, 3]] CSS code (connected, w=4)."""
    supports = [
        (0, 2, 4, 6),
        (1, 2, 5, 6),
        (3, 4, 5, 6),
    ]
    rows = []
    used = []
    for idx, sup in enumerate(supports, start=1):
        xid = f"a{idx}"
        zid = f"b{idx}"
        rows.append(Row(xid, "X", sup))
        rows.append(Row(zid, "Z", sup))
        used.extend([xid, zid])
    state = CodeState(tuple(range(7)), tuple(rows), frozenset(used))
    state.validate()
    ledger = DistanceLedger(
        Interval(3, 3),
        {"X": Interval(3, 3), "Z": Interval(3, 3)},
    )
    ledger.record_witness(state, "X", (0, 1, 2), source="test witness")
    ledger.record_witness(state, "Z", (0, 1, 2), source="test witness")
    return state, ledger


def _four_two_two():
    """[[4, 2, 2]] CSS code (connected, w=4)."""
    state = CodeState(
        (0, 1, 2, 3),
        (Row("a1", "X", (0, 1, 2, 3)), Row("b1", "Z", (0, 1, 2, 3))),
        frozenset({"a1", "b1"}),
    )
    state.validate()
    return state


def _disconnected_code():
    """Two disjoint [[2, 1]] components (Tanner-disconnected)."""
    s1 = CodeState((0, 1), (Row("c1", "Z", (0, 1)),), frozenset({"c1"}))
    s2 = CodeState((2, 3), (Row("c2", "Z", (2, 3)),), frozenset({"c2"}))
    return CodeState.direct_sum(s1, s2)


class ParentPoolTests(unittest.TestCase):
    def test_relabel_disjoint_makes_q_and_used_disjoint(self):
        s1, l1 = _steane_713()
        s2, l2 = _steane_713()
        rel_s, rel_l, sigma = relabel_disjoint(s1, s2, l2)
        self.assertEqual(set(s1.Q) & set(rel_s.Q), set())
        self.assertEqual(set(s1.used) & set(rel_s.used), set())
        self.assertEqual(len(sigma), s2.n())
        self.assertEqual(len(rel_l.witnesses["X"]), 1)

    def test_board_objective_improvement_allows_d_le_min_when_k_improves(self):
        board = load_board([{"n": 7, "k": 1, "d": 3, "w": 4}])
        # Glued child with d_child = 3 <= min(3, 3) still improves the board
        # because k' = 2 > 1 and no (14, 2, 3, 4) entry dominates it.
        self.assertTrue(board_objective_improvement((14, 2, 3, 4), board))
        # A strictly dominated tuple (same or larger n, smaller/equal k, d, larger/equal w)
        self.assertFalse(board_objective_improvement((14, 1, 3, 4), board))

    def test_stabilizer_entries_do_not_dominate_pool_candidates(self):
        # The pool shares the planner's board parser (machine/board.py), so a
        # stabilizer entry is ranked on its own board, not against CSS points.
        stabilizer = {"n": 7, "k": 2, "d": 3, "w": 4, "code_type": "stabilizer"}
        self.assertEqual(load_board([stabilizer]), [])
        self.assertTrue(board_objective_improvement((14, 1, 3, 4),
                                                    load_board([stabilizer])))

    def test_board_annotation_does_not_raise_uncertified_lower_endpoints(self):
        s1, _ = _steane_713()
        ledger = DistanceLedger(Interval(0, 3), {"X": Interval(0, 3), "Z": Interval(0, 3)})
        cand = {"n": 7, "k": 1, "w": 4, "ledger": ledger}
        ann = board_annotation(cand, [{"n": 10, "k": 1, "d": 3, "w": 4}])
        self.assertTrue(ann["board_objective_improvement"])
        self.assertFalse(ann["board_dominated"])
        self.assertEqual(ann["ledger"].full.lower, 0)

    def test_plan_pool_proposes_connected_eglue_and_screens_disconnected(self):
        c1 = _four_two_two()
        l1 = DistanceLedger(Interval(2, 2), {"X": Interval(2, 2), "Z": Interval(2, 2)})
        l1.record_witness(c1, "X", (0, 1), source="test")
        l1.record_witness(c1, "Z", (0, 2), source="test")
        c2 = _four_two_two()
        l2 = DistanceLedger(Interval(2, 2), {"X": Interval(2, 2), "Z": Interval(2, 2)})
        l2.record_witness(c2, "X", (0, 1), source="test")
        l2.record_witness(c2, "Z", (0, 2), source="test")
        disc = _disconnected_code()
        pool = ParentPool([(c1, l1), (c2, l2), (disc, None)])
        diag = new_applicability_record()
        cands = plan_pool(
            pool,
            target=2,
            board=[{"n": 4, "k": 2, "d": 2, "w": 4}],
            moves=("E-GLUE",),
            max_seam_checks=1,
            support_search=False,
            diagnostics=diag,
        )
        self.assertGreaterEqual(len(cands), 1)
        self.assertEqual(diag["E-GLUE"]["disconnected"], 1)
        for cand in cands:
            self.assertEqual(cand["move"], "E-GLUE")
            self.assertTrue(is_tanner_connected(cand["state"]))
            self.assertEqual(cand["k"], 3)
            # Without a seam certificate, lower endpoint must remain 0.
            self.assertEqual(cand["ledger"].full.lower, 0)
            self.assertTrue(cand["board_objective_improvement"])

    def test_plan_pool_enforces_weight_cap(self):
        s1, l1 = _steane_713()
        s2, l2 = _steane_713()
        pool = ParentPool([(s1, l1), (s2, l2)])
        diag = new_applicability_record()
        cands = plan_pool(
            pool,
            target=3,
            moves=("E-GLUE",),
            weight_cap=4,
            support_search=False,
            diagnostics=diag,
        )
        # Steane + Steane seam check has weight 3 + 3 = 6 > 4.
        self.assertEqual(cands, [])

    def test_run_pool_campaign_admits_survivor(self):
        s1, l1 = _steane_713()
        s2, l2 = _steane_713()
        pool = ParentPool([(s1, l1), (s2, l2)])
        history = run_pool_campaign(
            pool,
            target=3,
            steps=1,
            moves=("E-GLUE",),
            support_search=False,
        )
        self.assertEqual(len(history), 1)
        self.assertIsNotNone(history[0]["chosen"])
        self.assertEqual(history[0]["pool_size"], 3)

    def test_plan_pool_aconcat_and_aproduct_with_board_filter(self):
        c422 = _four_two_two()
        l_422 = DistanceLedger(Interval(2, 2), {"X": Interval(2, 2), "Z": Interval(2, 2)})
        l_422.record_witness(c422, "X", (0, 1), source="test")
        l_422.record_witness(c422, "Z", (0, 2), source="test")
        s1, l1 = _steane_713()
        pool = ParentPool([(s1, l1), (c422, l_422)])

        # Without board dominance, A-PRODUCT and A-CONCAT produce candidates.
        cands = plan_pool(
            pool,
            target=4,
            moves=("A-CONCAT", "A-PRODUCT"),
            support_search=False,
        )
        moves_seen = {c["move"] for c in cands}
        self.assertIn("A-PRODUCT", moves_seen)
        for cand in cands:
            self.assertTrue(is_tanner_connected(cand["state"]))
            # No uncertified lower-endpoint elevation on constructed children.
            self.assertEqual(cand["ledger"].full.lower, 0)

        # With a dominating board entry (n=1, k=100, d=100, w=1), filter_by_board
        # prunes all pairs before construction.
        filtered = plan_pool(
            pool,
            target=4,
            board=[{"n": 1, "k": 100, "d": 100, "w": 1}],
            moves=("A-CONCAT", "A-PRODUCT"),
            support_search=False,
            filter_by_board=True,
        )
        self.assertEqual(filtered, [])


if __name__ == "__main__":
    unittest.main()
