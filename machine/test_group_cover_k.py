"""Checks of the cover dimension laws, spec/OPERATIONAL_SEMANTICS.md section 4.60.

A finite check can refute Proposition 1 or 2 of section 4.60, or the
consumer's rank computation, and never proves either.
"""

import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for path in (ROOT, os.path.join(HERE, "experiments")):
    if path not in sys.path:
        sys.path.insert(0, path)

import group_cover_k as gck  # noqa: E402


class FreeZ2CoverTests(unittest.TestCase):
    def test_the_gross_base_keeps_k_and_the_108_base_does_not(self):
        rows = {name: gck.free_z2_cover_check(l, m, a, b)
                for name, l, m, a, b in gck.NAMED_FREE_Z2}
        kept, grown = rows.values()
        self.assertEqual((kept["k"], kept["k_cover"]), (12, 12))
        self.assertTrue(kept["one_plus_x_l_in_ideal"])
        self.assertEqual((grown["k"], grown["k_cover"]), (8, 12))
        self.assertFalse(grown["one_plus_x_l_in_ideal"])
        self.assertEqual(grown["excess"], 2)

    def test_proposition_1_on_a_reduced_random_sweep(self):
        report = gck.run(samples=40, odd_samples=10, seed=4601)
        free = report["free_z2"]
        self.assertEqual(free["law_failures"], [])
        self.assertEqual(free["iff_failures"], [])
        self.assertEqual(free["card_failures"], [])
        # both branches of the equivalence occur
        self.assertGreater(free["k_preserved"], 0)
        self.assertGreater(free["k_grows"], 0)
        odd = report["odd_cover"]
        self.assertEqual(odd["law_failures"], [])
        self.assertGreater(odd["k_grows"], 0)


class OddCoverTests(unittest.TestCase):
    def test_the_90_base_is_dimension_static_at_s_3(self):
        _, l, m, a, b = gck.NAMED_ODD[0]
        row = gck.odd_cover_check(l, m, a, b, 3)
        self.assertEqual((row["k"], row["k_cover"], row["delta_Z"]), (8, 8, 0))
        self.assertTrue(row["spectral_k_holds"])

    def test_the_root_count_undercounts_k_on_an_even_grid(self):
        # Scope of Proposition 2: on Z_6 x Z_6 the roots of unity are those of
        # Z_3 x Z_3, and the distinct common zeros give 2 * 4 = 8, not 12.
        zeros = gck.common_zeros(3, 3, gck.GROSS_A, gck.GROSS_B)
        self.assertEqual(len(zeros), 4)
        self.assertEqual(gck.code_k((6, 6), gck.GROSS_A, gck.GROSS_B), 12)


if __name__ == "__main__":
    unittest.main()
