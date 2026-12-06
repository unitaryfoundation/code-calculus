"""Finite checks behind `spec/TAXONOMY.md` §2.10, *Seamless regime*.
Agreement is evidence on the inputs enumerated and confirms
nothing beyond them."""

import io
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "experiments"))

import seamless_glue_checks as checks  # noqa: E402


class SeamlessGlueTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inst = checks.fusion_instance()

    def test_glue_with_no_seam_check_is_the_direct_sum(self):
        result = checks.check_empty_glue_is_direct_sum(trials=40)
        self.assertEqual(result, {"checked": 40})

    def test_union_layout_fusion_consumes_a_logical_and_raises_d(self):
        sa, sb, su = self.inst["states"]
        for factor in (sa, sb):
            self.assertEqual(checks.parameters(factor),
                             {"n": 8, "k": 1, "dX": 2, "dZ": 3, "d": 2})
        self.assertEqual(checks.parameters(su),
                         {"n": 13, "k": 1, "dX": 3, "dZ": 3, "d": 3})
        shared = len(self.inst["shared"])
        self.assertEqual(su.n(), sa.n() + sb.n() - shared)
        # delta = k_A + k_B - k' = 1: logical-consuming with no seam check.
        self.assertEqual(sa.k() + sb.k() - su.k(), 1)

    def test_identification_without_deformation_is_refused(self):
        self.assertIsNotNone(checks.naive_identification_refused(self.inst))

    def test_elementary_word_reaches_the_union_patch(self):
        word = checks.elementary_word(self.inst)
        self.assertTrue(word["same_qubits"])
        self.assertTrue(word["same_row_spaces"])
        self.assertEqual(len(word["word"]), 10)

    def test_split_with_empty_cut_set_does_not_invert_fusion(self):
        result = checks.split_with_empty_r(self.inst)
        self.assertTrue(result["refused"])
        self.assertEqual(result["crossing"], 5)

    def test_report_runs(self):
        report = checks.run(out=io.StringIO())
        self.assertIn("fusion", report)


if __name__ == "__main__":
    unittest.main()
