"""Tests for incremental pruning-tree certificate updates."""

import unittest

from machine.certificates import (
    NoCertificate,
    build_sector_lower_bound_tree_certificate,
    certify_strict_improvement_with_trees,
    check_sector_lower_bound_tree_certificate,
    lean_tree_instance_block,
    project_tree_certificate,
    update_tree_certificate_add_check,
)
from machine.oracle import exact_distances
from machine.priced_calculus import (
    CodeState,
    DistanceLedger,
    Interval,
    Row,
    apply_operation,
)


def _twelve_qubit_d2():
    """12-qubit CSS code (k = 2, d_X = 3, d_Z = 2); adding X(3..11) gives d = 3, k = 1."""
    x_rows = [
        Row("a1", "X", (0, 1, 2, 3, 4, 5, 6, 7, 8)),
        Row("a2", "X", (6, 7, 8, 9, 10, 11)),
    ]
    z_rows = [
        Row("b1", "Z", (0, 1)),
        Row("b2", "Z", (1, 2)),
        Row("b3", "Z", (3, 4)),
        Row("b4", "Z", (4, 5)),
        Row("b5", "Z", (6, 7)),
        Row("b6", "Z", (7, 8)),
        Row("b7", "Z", (9, 10)),
        Row("b8", "Z", (10, 11)),
    ]
    rows = tuple(x_rows + z_rows)
    return CodeState(tuple(range(12)), rows, frozenset(r.id for r in rows))


def _four_qubit_4_2_2():
    """[[4, 2, 2]] CSS code: X0123, Z0123."""
    rows = (
        Row("a1", "X", (0, 1, 2, 3)),
        Row("b1", "Z", (0, 1, 2, 3)),
    )
    return CodeState((0, 1, 2, 3), rows, frozenset(("a1", "b1")))


class IncrementalAddCheckTreeTests(unittest.TestCase):
    def test_add_check_strict_improvement_at_d2_to_d3(self):
        state = _twelve_qubit_d2()
        dists = exact_distances(state)
        self.assertEqual((dists["X"], dists["Z"]), (3, 2))

        parent_x = build_sector_lower_bound_tree_certificate(state, "X", 2)
        parent_z = build_sector_lower_bound_tree_certificate(state, "Z", 2)

        # Adding X(3, 4, 5, 6, 7, 8, 9, 10, 11) raises d_Z from 2 to 3!
        added = (3, 4, 5, 6, 7, 8, 9, 10, 11)
        res = certify_strict_improvement_with_trees(
            state, added, "X", base_distance=2,
            parent_trees={"X": parent_x, "Z": parent_z},
        )
        self.assertTrue(res["certifiable"])
        for side in ("X", "Z"):
            ok, failures = check_sector_lower_bound_tree_certificate(res["trees"][side])
            self.assertTrue(ok, failures)
            self.assertEqual(res["trees"][side]["bound"], 3)

        # Transport through DistanceLedger.propagate with the returned hypothesis
        ledger = DistanceLedger.for_constructed(
            state,
            intervals={
                "X": {"lower": 3, "upper": 3, "source": "test"},
                "Z": {"lower": 2, "upper": 2, "source": "test"},
                "d": {"lower": 2, "upper": 2, "source": "test"},
            },
        )
        child_ledger = ledger.propagate(
            {"op": "C-ADD-CHECK", "sector": "X", "support": list(added)},
            res["child_state"],
            parent_state=state,
            hypothesis={"strict_improvement": res["strict_improvement"]},
        )
        self.assertEqual(child_ledger.full.lower, 3)
        cdists = exact_distances(res["child_state"])
        self.assertEqual((cdists["X"], cdists["Z"]), (3, 3))

        # Lean export compatibility
        block = lean_tree_instance_block("child_d3", res["child_state"], res["trees"]["Z"])
        self.assertIn("PruneCertificate", block)
        self.assertIn("exactDistance?", block)

    def test_add_check_surviving_logical_is_refused(self):
        state = _four_qubit_4_2_2()
        # Adding X{0,1} leaves Z{0,1} (or Z{2,3}) commuting and of weight 2!
        res = certify_strict_improvement_with_trees(
            state, (0, 1), "X", base_distance=2,
        )
        self.assertFalse(res["certifiable"])

    def test_update_tree_certificate_add_check_rejects_bad_parent(self):
        state = _four_qubit_4_2_2()
        cert = build_sector_lower_bound_tree_certificate(state, "X", 2)
        cert["bound"] = 99
        child = apply_operation(state, {"op": "C-ADD-CHECK", "sector": "Z", "support": (0, 1)})
        with self.assertRaises(ValueError):
            update_tree_certificate_add_check(cert, child, target_bound=3)


class IncrementalProjectTreeTests(unittest.TestCase):
    def test_project_tree_across_peel_preserves_valid_bounds(self):
        # 6-qubit CSS code (k = 2) where qubit 5 appears only in X-row a2 = (4, 5)
        rows = (
            Row("a1", "X", (0, 1, 2, 3)),
            Row("a2", "X", (4, 5)),
            Row("b1", "Z", (0, 1)),
            Row("b2", "Z", (2, 3)),
            Row("b3", "Z", (0, 1, 4, 5)),
        )
        state = CodeState((0, 1, 2, 3, 4, 5), rows, frozenset(r.id for r in rows))
        dists = exact_distances(state)
        dx, dz = dists["X"], dists["Z"]
        self.assertGreaterEqual(dx, 1)
        self.assertGreaterEqual(dz, 1)

        parent_x = build_sector_lower_bound_tree_certificate(state, "X", dx)
        parent_z = build_sector_lower_bound_tree_certificate(state, "Z", dz)

        child = apply_operation(
            state, {"op": "E-PEEL", "sector": "X", "qubit": 5, "row_id": "a2"}
        )
        cdists = exact_distances(child)
        cdx, cdz = cdists["X"], cdists["Z"]

        # Selected sector (X): d_X' >= d_X
        proj_x = project_tree_certificate(parent_x, child, target_bound=dx)
        ok_x, fail_x = check_sector_lower_bound_tree_certificate(proj_x)
        self.assertTrue(ok_x, fail_x)
        self.assertGreaterEqual(cdx, dx)

        # Opposite sector (Z): d_Z' >= max(0, d_Z - 1)
        proj_z = project_tree_certificate(parent_z, child, target_bound=max(0, dz - 1))
        ok_z, fail_z = check_sector_lower_bound_tree_certificate(proj_z)
        self.assertTrue(ok_z, fail_z)
        self.assertGreaterEqual(cdz, max(0, dz - 1))

        # Requesting a bound above actual child distance raises NoCertificate
        with self.assertRaises(NoCertificate):
            project_tree_certificate(parent_x, child, target_bound=cdx + 1)

    def test_project_tree_across_graft(self):
        from machine.test_priced_calculus import graftable_code

        state = CodeState.from_challenge(graftable_code())
        dx = exact_distances(state)["X"]
        parent_x = build_sector_lower_bound_tree_certificate(state, "X", dx)
        child = apply_operation(
            state, {"op": "E-GRAFT", "sector": "X", "qubit": 0, "ordered_row_ids": ["a1", "a2"]}
        )
        proj_x = project_tree_certificate(parent_x, child, target_bound=dx)
        ok, failures = check_sector_lower_bound_tree_certificate(proj_x)
        self.assertTrue(ok, failures)


if __name__ == "__main__":
    unittest.main()
