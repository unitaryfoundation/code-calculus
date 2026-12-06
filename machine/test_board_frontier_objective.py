"""Tests for the board-frontier-aware search objective."""

import json
import os
import tempfile
import unittest

from machine.intervals import DistanceLedger, Interval
from machine.planner import (
    board_frontier_assessment,
    bounded_sector_search,
    objective_improvement,
    plan,
    rank_by_board_frontier,
)
from machine.priced_calculus import CodeState, Malformed, Row


def _parent_state():
    return CodeState(
        (0, 1, 2, 3),
        (
            Row("a9001", "X", (0, 1, 2, 3)),
            Row("b9001", "Z", (0, 1, 2, 3)),
        ),
        frozenset(("a9001", "b9001")),
    )


def _parent_ledger(d=2):
    return DistanceLedger(
        Interval(d, d),
        {"X": Interval(d, d), "Z": Interval(d, d)},
    )


class TestBoardFrontierAssessment(unittest.TestCase):
    def test_empty_or_malformed_board_is_refused(self):
        cand = {
            "n": 6,
            "k": 2,
            "w": 4,
            "verdict": "re-measure",
            "ledger": _parent_ledger(3),
        }
        with self.assertRaises(Malformed):
            board_frontier_assessment(cand, [])
        for bad_board in ([], [(6, 2, 3, 4)], [{"bad": 1}]):
            with self.assertRaises(Malformed):
                rank_by_board_frontier([cand], board=bad_board)
            with self.assertRaises(Malformed):
                plan(_parent_state(), _parent_ledger(2), target=3,
                     structural=False, board=bad_board, objective="board_frontier")

    def test_board_objective_refuses_an_empty_snapshot(self):
        # A list of bare (n, k, d, w) tuples (what load_board returns) reads
        # as no entries; the board objective must refuse it, as
        # board_frontier does, not rank every child against an empty board.
        for bad_board in ([], [(6, 2, 3, 4)], [{"bad": 1}]):
            with self.assertRaises(Malformed):
                plan(_parent_state(), _parent_ledger(2), target=2,
                     structural=False, board=bad_board, objective="board")

    def test_exact_collision_and_domination_have_max_collision_risk(self):
        board = [(6, 2, 3, 4)]
        colliding = {
            "n": 6,
            "k": 2,
            "w": 4,
            "verdict": "re-measure",
            "ledger": _parent_ledger(3),
        }
        res_col = board_frontier_assessment(colliding, board)
        self.assertEqual(res_col["advances_by"], 0)
        self.assertEqual(res_col["collision_risk"], 1.0)
        self.assertEqual(res_col["new_slug_score"], 0.0)

        dominated = {
            "n": 7,
            "k": 2,
            "w": 4,
            "verdict": "re-measure",
            "ledger": _parent_ledger(3),
        }
        res_dom = board_frontier_assessment(dominated, board)
        self.assertTrue(res_dom["board_dominated"])
        self.assertEqual(res_dom["advances_by"], 0)
        self.assertEqual(res_dom["collision_risk"], 1.0)

    def test_advancement_uses_lower_endpoint_not_loose_upper(self):
        board = [(6, 2, 3, 4)]
        loose = {
            "id": "loose",
            "n": 6,
            "k": 2,
            "w": 4,
            "verdict": "re-measure",
            "ledger": DistanceLedger(
                Interval(2, 10),
                {"X": Interval(2, 10), "Z": Interval(2, 10)},
            ),
        }
        certified = {
            "id": "certified",
            "n": 6,
            "k": 2,
            "w": 4,
            "verdict": "certify",
            "ledger": _parent_ledger(4),
        }
        res_loose = board_frontier_assessment(loose, board)
        res_cert = board_frontier_assessment(certified, board)
        self.assertEqual(res_loose["advances_by"], 0)
        self.assertEqual(res_cert["advances_by"], 1)
        ranked = rank_by_board_frontier(
            [loose, certified],
            board=[{"n": 6, "k": 2, "d": 3, "w": 4}],
        )
        self.assertEqual([c["id"] for c in ranked], ["certified", "loose"])

    def test_zero_lower_and_unannotated_objective_improvement(self):
        board = [(6, 2, 3, 4)]
        unmeasured = {
            "n": 8,
            "k": 3,
            "w": 4,
            "verdict": "re-measure",
            "ledger": DistanceLedger(
                Interval(0, None),
                {"X": Interval(0, None), "Z": Interval(0, None)},
            ),
        }
        res = board_frontier_assessment(unmeasured, board)
        self.assertEqual(res["advances_by"], 0)
        with self.assertRaises(Malformed):
            objective_improvement(
                {"state": _parent_state(), "ledger": _parent_ledger(2)},
                _parent_state(),
                _parent_ledger(2),
                "board_frontier",
                "X",
            )

    def test_frontier_advancing_candidate_ranks_first(self):
        board = [{"n": 6, "k": 2, "d": 3, "w": 4}]
        colliding = {
            "id": "colliding",
            "n": 6,
            "k": 2,
            "w": 4,
            "verdict": "re-measure",
            "ledger": _parent_ledger(3),
        }
        advancing = {
            "id": "advancing",
            "n": 6,
            "k": 2,
            "w": 4,
            "verdict": "re-measure",
            "ledger": _parent_ledger(4),
        }
        ranked = rank_by_board_frontier([colliding, advancing], board=board)
        self.assertEqual([c["id"] for c in ranked], ["advancing", "colliding"])
        self.assertGreater(ranked[0]["advances_by"], 0)
        self.assertLess(ranked[0]["collision_risk"], ranked[1]["collision_risk"])


class TestPlannerBoardFrontierObjective(unittest.TestCase):
    def test_plan_annotates_and_ranks_with_board_frontier(self):
        state = _parent_state()
        ledger = _parent_ledger(2)
        board = [
            {"n": 4, "k": 2, "distance": {"d": 2}, "w": 4},
            {"n": 3, "k": 1, "distance": {"d": 2}, "w": 3},
        ]
        results = plan(
            state,
            ledger,
            target=3,
            structural=False,
            board=board,
            objective="board_frontier",
        )
        self.assertTrue(results)
        for cand in results:
            self.assertIn("advances_by", cand)
            self.assertIn("collision_risk", cand)
            self.assertIn("new_slug_score", cand)
            self.assertIn("board_dominated", cand)

    def test_board_snapshot_directory_and_bounded_search(self):
        state = _parent_state()
        ledger = _parent_ledger(2)
        with tempfile.TemporaryDirectory() as tmpdir:
            with open(os.path.join(tmpdir, "entry.json"), "w", encoding="utf-8") as fh:
                json.dump({"n": 4, "k": 2, "d": 2, "w": 4}, fh)
            out = bounded_sector_search(
                state,
                ledger,
                "X",
                target=3,
                budget=16,
                structural=False,
                objective="board_frontier",
                board=tmpdir,
            )
            self.assertEqual(out["objective"], "board_frontier")
            self.assertIn("candidates", out)

    def test_existing_objectives_remain_available(self):
        state = _parent_state()
        ledger = _parent_ledger(2)
        for obj in (None, "distance", "weight", "n", "k"):
            res = plan(state, ledger, target=3, structural=False, objective=obj)
            self.assertIsInstance(res, list)


if __name__ == "__main__":
    unittest.main()
