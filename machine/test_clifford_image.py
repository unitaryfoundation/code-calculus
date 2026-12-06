"""`L-CLIFFORD-IMAGE`, admitted as the Clifford-image constructor.

The constructor takes a stabilizer code (Pauli strings) and declared block
Cliffords and emits the CSS image, when the image splits into pure-X and
pure-Z stabilizers (`spec/OPERATIONAL_SEMANTICS.md` section 2 card, section
4.55). These tests check the worked examples, the parameters n and k against
the parent, randomized pullbacks of CSS codes under random symplectic blocks,
and the refusals. They are evidence about the transcription, not a
confirmation of the derivation, and they do not validate any distance.
"""

import random
import unittest

from machine.constructors import clifford_image_code
from machine.gf2 import in_span, rank
from machine.priced_calculus import construct
from machine.state import Malformed, NoDerivation

IDENTITY2 = [[1, 0], [0, 1]]
HADAMARD = [[0, 1], [1, 0]]  # swaps x and z on one qubit

# Block size 2, coordinates (x1, x2, z1, z2): CNOT with control 1, target 2.
CNOT2 = [[1, 0, 0, 0], [1, 1, 0, 0], [0, 0, 1, 1], [0, 0, 0, 1]]
# Hadamard on the second qubit of the block (swaps x2 and z2).
H_SECOND = [[1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0]]
IDENTITY4 = [[int(i == j) for j in range(4)] for i in range(4)]


def mat_mul(a, b):
    return [[sum(a[i][k] & b[k][j] for k in range(len(b))) & 1
             for j in range(len(b[0]))] for i in range(len(a))]


def symplectic_inverse(matrix, b):
    """M^{-1} = J M^T J over F_2 for a symplectic 2b x 2b matrix M."""
    m = 2 * b
    j = [[0] * m for _ in range(m)]
    for i in range(b):
        j[i][b + i] = 1
        j[b + i][i] = 1
    transpose = [[matrix[c][r] for c in range(m)] for r in range(m)]
    return mat_mul(mat_mul(j, transpose), j)


def pauli_bits(label):
    return ([1 if c in "XY" else 0 for c in label], [1 if c in "ZY" else 0 for c in label])


def stabilizer_full_vectors(state):
    """The stabilizer group of a CSS state as 2n-bit vectors (x | z << n)."""
    n = len(state.Q)
    vectors = []
    for row in state.rows:
        mask = sum(1 << q for q in row.support)
        vectors.append(mask if row.sector == "X" else mask << n)
    return vectors


def cover(group, vectors):
    return all(in_span(v, group) for v in vectors) and all(in_span(v, vectors) for v in group)


class CliffordImageExamples(unittest.TestCase):
    def test_hadamard_on_one_qubit_gives_the_toric_pair(self):
        # XXXZ and ZZZX become XXXX and ZZZZ under a Hadamard on the last qubit.
        identity, swap = IDENTITY2, HADAMARD
        result = construct({"constructor": "L-CLIFFORD-IMAGE", "n": 4, "block_size": 1,
                            "stabilizers": ["XXXZ", "ZZZX"],
                            "cliffords": [identity, identity, identity, swap]})
        self.assertEqual((result["n"], result["k"]), (4, 2))
        rows = sorted((r.sector, r.support) for r in result["state"].rows)
        self.assertEqual(rows, [("X", (0, 1, 2, 3)), ("Z", (0, 1, 2, 3))])
        self.assertEqual(result["dropped_rows"], 2)

    def test_block_clifford_pulls_a_mixed_code_back_to_css(self):
        # The parent XXXI, ZZIX is not CSS (ZZIX mixes Z and X), but the block
        # Clifford CNOT . H_2 on the second block maps it to the CSS pair XXXX, ZZZZ.
        block = mat_mul(CNOT2, H_SECOND)
        self.assertEqual(mat_mul(block, symplectic_inverse(block, 2)), IDENTITY4)
        result = construct({"constructor": "L-CLIFFORD-IMAGE", "n": 4, "block_size": 2,
                            "stabilizers": ["XXXI", "ZZIX"],
                            "cliffords": [IDENTITY4, block]})
        self.assertEqual((result["n"], result["k"]), (4, 2))
        rows = sorted((r.sector, r.support) for r in result["state"].rows)
        self.assertEqual(rows, [("X", (0, 1, 2, 3)), ("Z", (0, 1, 2, 3))])

    def test_css_input_under_identity_is_reproduced(self):
        result = construct({"constructor": "L-CLIFFORD-IMAGE", "n": 3, "block_size": 1,
                            "stabilizers": ["XXI", "IXX", "ZZZ"],
                            "cliffords": [IDENTITY2, IDENTITY2, IDENTITY2]})
        self.assertEqual(result["k"], 0)
        self.assertTrue(cover(stabilizer_full_vectors(result["state"]),
                              [0b011, 0b110, (0b111) << 3]))


class CliffordImageRandomPullbacks(unittest.TestCase):
    """Parents S = M^{-1} C for a CSS code C and random block Cliffords M:
    the construction recovers C, with k = n - rank(S) = n - rank(C)."""

    def random_block_clifford(self, rng, b):
        m = 2 * b
        matrix = [[int(i == j) for j in range(m)] for i in range(m)]
        for _ in range(6):
            kind = rng.randrange(3)
            e = [[int(i == j) for j in range(m)] for i in range(m)]
            if kind == 0 and b >= 2:  # CNOT between two qubits of the block
                c, t = rng.sample(range(b), 2)
                e[t][c] = 1  # x_t += x_c
                e[b + c][b + t] = 1  # z_c += z_t
            elif kind == 1:  # Hadamard on one qubit
                q = rng.randrange(b)
                e[q][q], e[b + q][b + q] = 0, 0
                e[q][b + q], e[b + q][q] = 1, 1
            else:  # phase gate on one qubit: z += x
                q = rng.randrange(b)
                e[b + q][q] = 1
            matrix = mat_mul(e, matrix)
        return matrix

    def test_random_pullbacks_recover_the_css_image(self):
        rng = random.Random(702)
        checked = 0
        for trial in range(120):
            b = rng.choice([1, 2])
            blocks = rng.choice([2, 3])
            n = b * blocks
            # A random CSS code: X-checks with even overlap with Z-checks.
            x_checks = [rng.getrandbits(n) for _ in range(rng.randrange(1, 3))]
            z_checks = [v for v in (rng.getrandbits(n) for _ in range(6))
                        if all(bin(v & x).count("1") % 2 == 0 for x in x_checks)][:2]
            if not z_checks:
                continue
            css = [(x, 0) for x in x_checks] + [(0, z) for z in z_checks]
            vectors = [x | (z << n) for x, z in css]
            if rank(vectors) != len(vectors):
                continue
            cliffords = [self.random_block_clifford(rng, b) for _ in range(blocks)]
            # Parent generators: M^{-1} applied to each CSS generator, block by block.
            inverses = [symplectic_inverse(m, b) for m in cliffords]
            parent = []
            for x, z in css:
                xb = [(x >> q) & 1 for q in range(n)]
                zb = [(z >> q) & 1 for q in range(n)]
                px, pz = [], []
                for j in range(blocks):
                    w = xb[j * b:(j + 1) * b] + zb[j * b:(j + 1) * b]
                    v = [sum(inverses[j][r][c] & w[c] for c in range(2 * b)) & 1
                         for r in range(2 * b)]
                    px += v[:b]
                    pz += v[b:]
                parent.append("".join("Y" if a and c else "X" if a else "Z" if c else "I"
                                      for a, c in zip(px, pz)))
            result = construct({"constructor": "L-CLIFFORD-IMAGE", "n": n, "block_size": b,
                                "stabilizers": parent, "cliffords": cliffords})
            self.assertEqual(result["n"], n, msg="trial %d" % trial)
            self.assertEqual(result["k"], n - rank(vectors), msg="trial %d" % trial)
            self.assertTrue(cover(stabilizer_full_vectors(result["state"]), vectors),
                            msg="trial %d" % trial)
            checked += 1
        self.assertGreater(checked, 40)


class CliffordImageRefusals(unittest.TestCase):
    def test_malformed_inputs_are_refused(self):
        identity = IDENTITY4
        cases = [
            ({"n": 4, "block_size": 3, "stabilizers": ["XXXX"],
              "cliffords": [identity, identity]}, "does not divide"),
            ({"n": 4, "block_size": 2, "stabilizers": ["XXXX"],
              "cliffords": [identity]}, "one block Clifford per block"),
            ({"n": 4, "block_size": 2, "stabilizers": ["XXXX"],
              "cliffords": [identity, [[1, 1, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0],
                                       [0, 0, 0, 1]]]}, "not symplectic"),
            ({"n": 4, "block_size": 2, "stabilizers": ["-XXXX"],
              "cliffords": [identity, identity]}, "Pauli strings"),
            ({"n": 4, "block_size": 2, "stabilizers": ["XXXQ"],
              "cliffords": [identity, identity]}, "Pauli strings"),
        ]
        for spec, fragment in cases:
            with self.subTest(fragment=fragment):
                with self.assertRaisesRegex(Malformed, fragment):
                    construct(dict(spec, constructor="L-CLIFFORD-IMAGE"))

    def test_non_css_image_is_refused(self):
        # XXXY under the identity is not a CSS code: its pure-X part XXXI is not
        # in the stabilizer group.
        with self.assertRaisesRegex(NoDerivation, "does not split"):
            construct({"constructor": "L-CLIFFORD-IMAGE", "n": 4, "block_size": 2,
                       "stabilizers": ["XXXY"],
                       "cliffords": [IDENTITY4, IDENTITY4]})

    def test_non_commuting_parent_is_refused(self):
        # XI and ZI anticommute; under the identity the emitted rows overlap oddly.
        with self.assertRaisesRegex(NoDerivation, "do not commute"):
            clifford_image_code(2, 1, ["XI", "ZI"], [IDENTITY2, IDENTITY2])


if __name__ == "__main__":
    unittest.main()
