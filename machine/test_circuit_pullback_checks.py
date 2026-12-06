"""Finite checks behind the circuit-pullback record, `spec/TAXONOMY.md` §3.9.
Agreement is evidence about the CSS-basis argument on the
rounds enumerated, and confirms nothing beyond them."""

import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "experiments"))

import circuit_pullback_checks as checks  # noqa: E402

# Two data qubits, a Z-ancilla measuring Z0 Z1, then an X-ancilla (reset in
# Z, Hadamard, gates, Hadamard, measured in Z) measuring X0 X1. The two
# checks run one after the other; interleaving their CX orders the wrong way
# makes both measurements nondeterministic, which the pullback reports.
ROUND = """\
QUBIT_COORDS(0, 0) 0
QUBIT_COORDS(2, 0) 1
QUBIT_COORDS(1, 1) 2
QUBIT_COORDS(1, -1) 3
RX 0 1
R 2 3
TICK
H 3
TICK
CX 0 2
TICK
CX 1 2
TICK
CX 3 0
TICK
CX 3 1
TICK
H 3
TICK
M 2 3
"""


class CssBasisRounds(unittest.TestCase):
    def test_random_css_basis_rounds_give_commuting_pure_rows(self):
        got = checks.check_css_rounds(trials=400)
        self.assertGreater(got["rows"], 100)
        self.assertGreater(got["deterministic_rounds"], 50)
        self.assertEqual(got["noncommuting"], 0)

    def test_hadamard_between_two_qubit_gates_can_give_a_mixed_row(self):
        found = checks.mixed_with_hadamard(trials=400)
        self.assertIsNotNone(found)
        prep, gates, meas, data = found
        self.assertIn("H", [name for name, _ in gates])

    def test_known_counterexample_pulls_back_to_y_on_the_data(self):
        prep = {0: "X", 1: "X"}
        gates = [("CXSWAP", [1, 0]), ("H", [0]), ("CX", [0, 1])]
        xs, zs, bad = checks.pullback(prep, gates, [(1, "Z")], {0})
        self.assertEqual((xs, zs, bad), ([], [], 1))


class StimSubsetReplay(unittest.TestCase):
    def test_absorbed_hadamards_and_small_round(self):
        coords, insts = checks.parse_stim(ROUND)
        prep, gates, meas = checks.first_round(insts)
        self.assertEqual(prep[3], "X")
        self.assertEqual(dict(meas), {2: "Z", 3: "X"})
        xs, zs, bad = checks.pullback(prep, gates, meas, {0, 1})
        self.assertEqual((xs, zs, bad), ([[0, 1]], [[0, 1]], 0))

    def test_hadamard_between_two_qubit_gates_is_refused(self):
        text = ROUND.replace("CX 3 1", "H 3\nCX 3 1")
        _, insts = checks.parse_stim(text)
        with self.assertRaises(ValueError):
            checks.first_round(insts)

    def test_instruction_outside_the_subset_is_refused(self):
        with self.assertRaises(ValueError):
            checks.parse_stim("RX 0\nS 0\nMX 0\n")

    @unittest.skipUnless(os.environ.get("VINE_CIRCUITS_DIR"),
                         "set VINE_CIRCUITS_DIR to the Zenodo Files_for_paper")
    def test_published_vine_circuits_match_the_reconstruction_table(self):
        root = os.environ["VINE_CIRCUITS_DIR"]
        for name, (n, k, weights, diam) in checks.REFERENCE.items():
            with self.subTest(name=name):
                got = checks.replay(os.path.join(root, name))
                self.assertEqual((got["n"], got["k"], got["weights"],
                                  got["max_diameter"]), (n, k, weights, diam))
                self.assertTrue(got["commute"])
                self.assertEqual(got["bad"], 0)


if __name__ == "__main__":
    unittest.main()
