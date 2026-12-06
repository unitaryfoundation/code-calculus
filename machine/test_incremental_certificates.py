"""Unit tests for incremental certificate reuse across C-ADD-CHECK and E-GLUE.
"""

import unittest

from machine.certificates import (
    build_sector_lower_bound_certificate,
    build_sector_lower_bound_tree_certificate,
    check_sector_lower_bound_certificate,
    check_sector_lower_bound_tree_certificate,
    reuse_certificate_add_check,
    reuse_certificate_glue,
)
from machine.priced_calculus import CodeState, Row, apply_operation


def _four_two_two(q_offset=0, prefix="a"):
    q = tuple(range(q_offset, q_offset + 4))
    rows = (
        Row(f"{prefix}1", "X", q),
        Row(f"{prefix}2", "Z", q),
    )
    state = CodeState(q, rows, frozenset({f"{prefix}1", f"{prefix}2"}))
    state.validate()
    return state


def _steane_713():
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
    return state


class IncrementalCertificateReuseTests(unittest.TestCase):
    def test_reuse_flat_and_tree_across_add_check(self):
        parent = _four_two_two()
        child = apply_operation(
            parent,
            {"op": "C-ADD-CHECK", "sector": "X", "support": (0, 1)},
        )
        for builder, checker in (
            (build_sector_lower_bound_certificate, check_sector_lower_bound_certificate),
            (build_sector_lower_bound_tree_certificate, check_sector_lower_bound_tree_certificate),
        ):
            cert = builder(parent, "X", 2)
            res = reuse_certificate_add_check(cert, child)
            self.assertTrue(res["valid"], res["failures"])
            ok, failures = checker(res["certificate"])
            self.assertTrue(ok, failures)
            self.assertEqual(res["certificate"]["bound"], 2)

    def test_reuse_add_check_rejects_when_parent_row_deleted(self):
        parent = _four_two_two()
        reduced = apply_operation(
            parent,
            {"op": "C-DELETE-CHECK", "row_id": "a2"},
        )
        cert = build_sector_lower_bound_tree_certificate(parent, "X", 2)
        res = reuse_certificate_add_check(cert, reduced)
        self.assertFalse(res["valid"])
        self.assertIsNone(res["certificate"])

    def test_reuse_glue_tree_and_flat_certificates(self):
        left = _four_two_two(q_offset=0, prefix="a")
        right = _four_two_two(q_offset=4, prefix="b")
        child = left.glue(right, seam_checks=[("X", (0, 1, 4, 5))])

        for builder, checker in (
            (build_sector_lower_bound_certificate, check_sector_lower_bound_certificate),
            (build_sector_lower_bound_tree_certificate, check_sector_lower_bound_tree_certificate),
        ):
            l_cert = builder(left, "Z", 2)
            r_cert = builder(right, "Z", 2)
            res = reuse_certificate_glue(l_cert, r_cert, child)
            self.assertTrue(res["valid"], res["failures"])
            ok, failures = checker(res["certificate"])
            self.assertTrue(ok, failures)
            self.assertEqual(res["certificate"]["bound"], 2)

    def test_reuse_glue_rejects_over_bound_and_sector_mismatch(self):
        left = _steane_713()
        right = _four_two_two(q_offset=7, prefix="c")
        child = left.glue(right, seam_checks=[("X", (0, 1, 2, 7, 8))])

        l_cert = build_sector_lower_bound_tree_certificate(left, "Z", 3)
        r_cert = build_sector_lower_bound_tree_certificate(right, "Z", 2)
        # min(3, 2) = 2 succeeds
        ok_res = reuse_certificate_glue(l_cert, r_cert, child)
        self.assertTrue(ok_res["valid"], ok_res["failures"])
        self.assertEqual(ok_res["certificate"]["bound"], 2)

        # requesting bound=3 > min(3, 2) is rejected
        bad_bound = reuse_certificate_glue(l_cert, r_cert, child, bound=3)
        self.assertFalse(bad_bound["valid"])

        # sector mismatch is rejected
        r_x = build_sector_lower_bound_tree_certificate(right, "X", 2)
        bad_sec = reuse_certificate_glue(l_cert, r_x, child)
        self.assertFalse(bad_sec["valid"])


if __name__ == "__main__":
    unittest.main()
