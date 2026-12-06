"""The Lean slice of the gate-realization rows.

`lean/CodeCalculus/GateRealization.lean` defines Row A's any-angle test as a
computable function and proves its carry cells. These tests pin the names the
ledger cites and check that the instance the Lean module decides, the
`C-DELETE-CHECK` counterexample of `spec/OPERATIONAL_SEMANTICS.md` §4.37,
gets the same two verdicts from the Python harness. Agreement is evidence that
the two transcriptions state the same test on that instance, nothing more.
"""

import os
import re
import sys
import unittest
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(HERE, "experiments"))

from gate_realization_rows import Display, Pauli, preserves_any_angle  # noqa: E402

LEAN_MODULE = os.path.join(ROOT, "lean", "CodeCalculus", "GateRealization.lean")


class GateRowsLeanTests(unittest.TestCase):
    def test_cited_theorems_are_declared(self):
        with open(LEAN_MODULE, encoding="utf-8") as handle:
            text = handle.read()
        declared = set(re.findall(r"^theorem\s+([\w.']+)", text, re.M))
        for name in ("preserves_skip", "preserves_addCheck", "preserves_addCheck_commuting",
                     "preserves_commutingAdds", "preservesIn_add", "phaseTest_of_refines",
                     "imageScalarTest_of_refines", "preservesTest_deletion_counterexample"):
            self.assertIn(name, declared)

    def test_deletion_counterexample_agrees_with_the_harness(self):
        # Rows X0X1 and Z0Z1; the gate exp(i pi/4 X0) exp(-i pi/4 X1).
        parent = Display.from_supports(2, [[0, 1]], [[0, 1]])
        gens = [Pauli(0b01, 0), Pauli(0b10, 0)]
        eps = [1, -1]
        thetas = [Fraction(1, 4), Fraction(1, 4)]
        self.assertTrue(preserves_any_angle(parent, gens, eps, thetas))
        self.assertFalse(preserves_any_angle(parent.delete("X", 0), gens, eps, thetas))

    def test_lean_instance_is_that_instance(self):
        with open(LEAN_MODULE, encoding="utf-8") as handle:
            text = handle.read()
        self.assertIn("rows := [⟨0, Sector.X, [0, 1]⟩, ⟨10000, Sector.Z, [0, 1]⟩]", text)
        self.assertIn("den := 4", text)
        self.assertIn("⟨false, 1, ⟨0, [true, false], [false, false]⟩⟩", text)
        self.assertIn("⟨true, 1, ⟨0, [false, true], [false, false]⟩⟩", text)


if __name__ == "__main__":
    unittest.main()
