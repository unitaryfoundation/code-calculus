"""The planner's admissibility test is the board's connectivity rule.

qldpc-challenge verify requires two checks: `tanner_connected` (the Tanner
graph of the rows) and `stabilizer_group_connected` (the stabilizer group is
one block). The Tanner check alone admits a child whose group splits: here a
weight-1 X stabilizer freezes qubit 1 into its own block, yet the Tanner graph
is connected. The planner must refuse such a child before staging.
"""

import unittest

from machine.connectivity import (board_connected, is_stabilizer_group_connected,
                                  tanner_components)
from machine.priced_calculus import CodeState


def _state(n, k, X, Z):
    return CodeState.from_challenge(
        {"n": n, "k": k, "code_type": "CSS", "checks": {"X": X, "Z": Z}})


class BoardConnectivityTest(unittest.TestCase):

    def test_frozen_qubit_is_refused_although_tanner_is_connected(self):
        state = _state(4, 0, [[1], [0, 2], [0, 1, 3]], [[0, 2, 3]])
        self.assertEqual(tanner_components(state), 1)
        self.assertFalse(is_stabilizer_group_connected(state))
        self.assertFalse(board_connected(state))

    def test_connected_code_is_admitted(self):
        # [[4,2,2]]: one block, both sectors span all four qubits.
        state = _state(4, 2, [[0, 1, 2, 3]], [[0, 1, 2, 3]])
        self.assertTrue(board_connected(state))


class PlannerDefaultsTest(unittest.TestCase):
    """The planner's default search never returns a child the board refuses."""

    def test_default_plan_drops_frozen_qubit_children(self):
        from machine.planner import plan
        from machine.test_planner import carried_ledger
        from machine.state import CodeState, Row
        state = CodeState((0, 1), (Row("a9001", "X", (0, 1)),),
                          frozenset(("a9001",)))
        for result in plan(state, carried_ledger(), 2):
            self.assertTrue(board_connected(result["state"]),
                            result["operation"])


if __name__ == "__main__":
    unittest.main()
