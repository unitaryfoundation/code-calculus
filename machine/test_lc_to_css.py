"""Tests for machine/lc_to_css.py."""

import unittest

from machine.lc_to_css import (
    is_lc_css,
    lc_to_css_seed,
    lc_to_css_spec,
    synthesize_lc_cliffords,
)
from machine.symplectic_calculus import SymplecticState


class LcToCssTests(unittest.TestCase):
    def test_already_css_code_returns_valid_spec(self):
        stabs = ["XXXX", "ZZZZ"]
        spec = lc_to_css_spec(stabs)
        self.assertIsNotNone(spec)
        self.assertEqual(spec["constructor"], "L-CLIFFORD-IMAGE")
        self.assertEqual(spec["block_size"], 1)
        seed = lc_to_css_seed(stabs)
        self.assertIsNotNone(seed)
        self.assertEqual(seed["n"], 4)
        self.assertEqual(seed["k"], 2)

    def test_rotated_bell_and_steane_lc_equivalent(self):
        # 2-qubit rotated stabilizer code <XY, ZX> -> LC-CSS.
        self.assertTrue(is_lc_css(["XY", "ZX"]))
        seed = lc_to_css_seed(["XY", "ZX"])
        self.assertIsNotNone(seed)
        self.assertEqual(seed["n"], 2)
        self.assertEqual(seed["k"], 0)

        # Steane [[7,1,3]] with Y/Z/X mixed by single-qubit Cliffords:
        # Start from Steane X/Z checks and conjugate qubits 0->H, 1->S, 2->SH, 3->HS, 4->HSH.
        steane_x = ["IIIXXXX", "IXXIIXX", "XIXIXIX"]
        steane_z = ["IIIZZZZ", "IZZIIZZ", "ZIZIZIZ"]
        # Apply H on qubit 0 (X<->Z), S on qubit 1 (X->Y, Z->Z), SH on qubit 2 (X->Z, Z->Y).
        def twist(p: str) -> str:
            chars = list(p)
            chars[0] = {"I": "I", "X": "Z", "Z": "X", "Y": "Y"}[chars[0]]
            chars[1] = {"I": "I", "X": "Y", "Z": "Z", "Y": "X"}[chars[1]]
            chars[2] = {"I": "I", "X": "Z", "Z": "Y", "Y": "X"}[chars[2]]
            return "".join(chars)

        twisted = [twist(s) for s in steane_x + steane_z]
        self.assertTrue(is_lc_css(twisted))
        steane_seed = lc_to_css_seed(twisted)
        self.assertIsNotNone(steane_seed)
        self.assertEqual(steane_seed["n"], 7)
        self.assertEqual(steane_seed["k"], 1)

    def test_five_qubit_code_is_cleanly_refused(self):
        five_qubit = ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]
        self.assertFalse(is_lc_css(five_qubit))
        self.assertIsNone(synthesize_lc_cliffords(five_qubit))
        self.assertIsNone(lc_to_css_spec(five_qubit))
        self.assertIsNone(lc_to_css_seed(five_qubit))

    def test_symplectic_state_adapter(self):
        # <X_0 Z_1, Z_0 X_1> as SymplecticState -> LC-CSS (H on qubit 1).
        code = SymplecticState(
            [0, 1],
            [("a1", (0,), (1,)), ("a2", (1,), (0,))],
        )
        seed = lc_to_css_seed(code)
        self.assertIsNotNone(seed)
        self.assertEqual(seed["n"], 2)
        self.assertEqual(seed["k"], 0)


if __name__ == "__main__":
    unittest.main()
