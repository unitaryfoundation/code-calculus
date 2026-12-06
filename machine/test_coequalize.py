"""Focused tests for A-QUOTIENT self-zipping coequalizer."""

import unittest

from machine.constructors import coequalize_code, construct
from machine.intervals import DistanceLedger, Interval, propagate_coequalize
from machine.state import CodeState, Malformed, NoDerivation, Row


def _make_state(n, rows):
    Q = tuple(range(n))
    check_rows = tuple(
        Row(f"a{i + 1}", sector, tuple(sorted(supp)))
        for i, (sector, supp) in enumerate(rows)
    )
    used = frozenset(r.id for r in check_rows)
    state = CodeState(Q, check_rows, used)
    state.validate()
    return state


class CoequalizeTests(unittest.TestCase):
    def test_fold_4_to_2_qubits(self):
        # 4-qubit code with X: {0, 1}, {2, 3} and Z: {0, 1, 2, 3}
        # Identifying (0, 2) and (1, 3) maps X checks to {0, 1} and Z check to empty (even overlap mod 2)
        parent = _make_state(4, [("X", {0, 1}), ("X", {2, 3}), ("Z", {0, 1, 2, 3})])
        child, dropped = coequalize_code(parent, [(0, 2), (1, 3)])
        child.validate()
        self.assertEqual(child.Q, (0, 1))
        self.assertEqual(len(child.rows), 1)
        self.assertEqual(child.rows[0].sector, "X")
        self.assertEqual(child.rows[0].support, (0, 1))
        self.assertEqual(dropped, 2)

    def test_transitive_equivalence_classes(self):
        parent = _make_state(4, [("X", {0, 1, 2, 3})])
        child, dropped = coequalize_code(parent, [(0, 1), (1, 2)])
        child.validate()
        self.assertEqual(child.Q, (0, 1))
        # Class 0 = {0, 1, 2} has 3 elements in support -> parity 1; class 1 = {3} -> parity 1
        self.assertEqual(child.rows[0].support, (0, 1))
        self.assertEqual(dropped, 0)

    def test_empty_pairs_preserves_structure(self):
        parent = _make_state(3, [("X", {0, 1}), ("Z", {0, 1, 2})])
        child, dropped = coequalize_code(parent, [])
        child.validate()
        self.assertEqual(child.Q, (0, 1, 2))
        self.assertEqual(len(child.rows), 2)
        self.assertEqual(dropped, 0)

    def test_non_commuting_projection_rejected(self):
        # X: {0, 1}, Z: {1, 2}. Identifying (0, 2) gives X: {0, 1}, Z: {0, 1} -> commute!
        # Instead X: {0, 1, 2}, Z: {1, 2}. Identifying (0, 2) gives X: {1}, Z: {1, 0}? Wait:
        # On 4 qubits: X: {0, 1}, Z: {2, 3} -> identifying (1, 2) gives X: {0, 1}, Z: {1, 2} (odd overlap 1!)
        parent = _make_state(4, [("X", {0, 1}), ("Z", {2, 3})])
        with self.assertRaises(NoDerivation):
            coequalize_code(parent, [(1, 2)])

    def test_malformed_inputs(self):
        parent = _make_state(3, [("X", {0, 1})])
        with self.assertRaises(Malformed):
            coequalize_code("not_a_state", [])
        with self.assertRaises(Malformed):
            coequalize_code(parent, "not_a_list")
        with self.assertRaises(Malformed):
            coequalize_code(parent, [(0,)])
        with self.assertRaises(Malformed):
            coequalize_code(parent, [(0, 99)])

    def test_construct_dispatch(self):
        parent = _make_state(4, [("X", {0, 1}), ("X", {2, 3})])
        r1 = construct({
            "constructor": "A-QUOTIENT",
            "state": parent,
            "pairs": [(0, 2), (1, 3)],
        })
        r2 = construct({
            "constructor": "A-QUOTIENT-COEQUALIZE",
            "state": parent,
            "pairs": [(0, 2), (1, 3)],
        })
        c1, c2 = r1["state"], r2["state"]
        self.assertEqual(c1.Q, (0, 1))
        self.assertEqual(c2.Q, (0, 1))
        self.assertEqual(len(c1.rows), 1)
        self.assertEqual(len(c2.rows), 1)

    def test_propagate_coequalize_starts_unpriced_and_accepts_witnesses_or_sourced_bounds(self):
        parent = _make_state(4, [("X", {0, 1}), ("X", {2, 3})])
        child, _ = coequalize_code(parent, [(0, 2), (1, 3)])
        parent_ledger = DistanceLedger(
            Interval(4, None),
            {"X": Interval(4, None), "Z": Interval(5, None)},
            {"X": [], "Z": []},
            [],
        )
        unpriced = propagate_coequalize(parent_ledger, child)
        self.assertEqual(unpriced.full.lower, 0)
        self.assertIsNone(unpriced.full.upper)

        sourced = propagate_coequalize(
            parent_ledger,
            child,
            lower_bounds={"d": {"value": 1, "source": "explicit caller bound"}},
        )
        self.assertEqual(sourced.full.lower, 1)

        with self.assertRaises(Malformed):
            propagate_coequalize(
                parent_ledger,
                child,
                lower_bounds={"d": {"value": 1, "source": ""}},
            )


if __name__ == "__main__":
    unittest.main()
