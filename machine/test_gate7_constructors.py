"""`L-BRUHAT`, `L-MONOMIAL` and `L-BOOTSTRAP`, admitted 2026-11-27.

The three constructors build presented CSS states
from typed lower-level data (`spec/OPERATIONAL_SEMANTICS.md` section 2 cards,
sections 4.50-4.52). These tests check the outputs against the derived
parameter cells, the classical facts the derivations cite, the exact-distance
oracle on small instances, and the refusals. They are evidence about the
transcription, not confirmation of the derivations, and they do not validate
any supplied distance (AGENTS.md, *Priced hypotheses are inputs*).
"""

import itertools
import random
import unittest

from machine.constructors import (
    _canonical_word,
    _coxeter_cartan,
    _word_weight,
    lift_monomial_witnesses,
    monomial_distance_formula,
)
from machine.oracle import exact_distances
from machine.priced_calculus import Malformed, NoDerivation, construct
from machine.gf2 import rank


A2 = [[1, 3], [3, 1]]
A3 = [[1, 3, 2], [3, 1, 3], [2, 3, 1]]
B2 = [[1, 4], [4, 1]]
G2 = [[1, 6], [6, 1]]
AFFINE_A1 = [[1, 0], [0, 1]]
A3_W0 = [0, 1, 0, 2, 1, 0]


def bruhat(coxeter, words, degree):
    return construct({"constructor": "L-BRUHAT", "coxeter": coxeter,
                      "words": words, "degree": degree})


def interval_elements(coxeter, word):
    """Weight -> descent word of every element of [e, w]."""
    cartan = _coxeter_cartan(coxeter)
    out = {}
    for mask in range(1 << len(word)):
        sub = [word[a] for a in range(len(word)) if (mask >> a) & 1]
        key = _word_weight(cartan, sub)
        out[key] = _canonical_word(cartan, key, len(sub))
    return out


def orthogonal(state):
    xs = [r.mask for r in state.sector_rows("X")]
    zs = [r.mask for r in state.sector_rows("Z")]
    return all(bin(x & z).count("1") % 2 == 0 for x in xs for z in zs)


class BruhatTests(unittest.TestCase):
    def test_s3_union_instance(self):
        result = bruhat(A2, [[0, 1], [1, 0]], 2)
        self.assertEqual((result["n"], result["k"]), (2, 1))
        rows = [(r.sector, r.support) for r in result["state"].rows]
        self.assertEqual(rows, [("X", (0, 1))])

    def test_rank_sizes_of_s4_are_mahonian(self):
        elements = interval_elements(A3, A3_W0)
        self.assertEqual(len(elements), 24)
        sizes = [sum(1 for w in elements.values() if len(w) == p) for p in range(7)]
        self.assertEqual(sizes, [1, 3, 5, 6, 5, 3, 1])

    def test_full_interval_has_no_logical_qubit_in_middle_degrees(self):
        # A single Bruhat interval is a regular CW sphere: k = 0 in every
        # middle degree (proposed (classical); evidence only).
        for coxeter, word in ((A3, A3_W0), (B2, [0, 1, 0, 1]),
                              (G2, [0, 1, 0, 1, 0, 1]), (AFFINE_A1, [0, 1, 0, 1, 0])):
            for degree in range(1, len(word)):
                with self.subTest(coxeter=coxeter, degree=degree):
                    result = bruhat(coxeter, [word], degree)
                    self.assertEqual(result["k"], 0)
                    self.assertTrue(orthogonal(result["state"]))

    def test_finite_dihedral_orders(self):
        self.assertEqual(len(interval_elements(B2, [0, 1, 0, 1])), 8)
        self.assertEqual(len(interval_elements(G2, [0, 1, 0, 1, 0, 1])), 12)

    def test_thinness_on_s4(self):
        # Every length-2 Bruhat interval of S_4 has exactly two middle elements
        # (Bjorner-Brenti, Lemma 2.7.3; checked here, not proved).
        elements = interval_elements(A3, A3_W0)
        cartan = _coxeter_cartan(A3)
        length = {k: len(w) for k, w in elements.items()}

        def covers(key):
            word = elements[key]
            return {_word_weight(cartan, word[:a] + word[a + 1:])
                    for a in range(len(word))
                    if length[_word_weight(cartan, word[:a] + word[a + 1:])] == len(word) - 1}

        below = {k: covers(k) for k in elements}
        for c in elements:
            for a in elements:
                if length[c] != length[a] + 2:
                    continue
                middle = [b for b in below[c] if a in below[b]]
                self.assertIn(len(middle), (0, 2))

    def test_down_closed_unions_in_s4(self):
        # Matches machine/experiments/bruhat_orthogonality.py: none of the 276
        # down-closed unions of two lower intervals fails orthogonality, and 26
        # have k > 0 at some middle rank with both sectors present.
        words = sorted(w for w in interval_elements(A3, A3_W0).values() if w)
        pairs = list(itertools.combinations_with_replacement(words, 2))
        self.assertEqual(len(pairs), 276)
        positive = 0
        for a, b in pairs:
            hit = False
            for degree in range(1, 6):
                result = bruhat(A3, [a, b], degree)
                self.assertTrue(orthogonal(result["state"]))
                state = result["state"]
                if (result["k"] > 0 and state.sector_rows("X")
                        and state.sector_rows("Z")):
                    hit = True
            positive += hit
        self.assertEqual(positive, 26)

    def test_weight_encoding_is_faithful_on_singular_cartan_matrices(self):
        # Section 4.50: the rho weight coordinates determine the element even
        # when the generalized Cartan matrix is singular (every affine type).
        # Compare with the action on the root lattice, which is faithful
        # (evidence, not proof). Labels: affine A_1, A~_2, C~_2, G~_2.
        for coxeter in (AFFINE_A1, [[1, 3, 3], [3, 1, 3], [3, 3, 1]],
                        [[1, 4, 2], [4, 1, 4], [2, 4, 1]],
                        [[1, 6, 2], [6, 1, 3], [2, 3, 1]]):
            cartan = _coxeter_cartan(coxeter)
            r = len(cartan)

            def act(images, i):
                # s_i(alpha_k) = alpha_k - <alpha_i^vee, alpha_k> alpha_i,
                # with <alpha_i^vee, alpha_k> = cartan[i][k] in this encoding.
                out = []
                for vec in images:
                    coeff = sum(vec[k] * cartan[i][k] for k in range(r))
                    out.append(tuple(vec[j] - (coeff if j == i else 0) for j in range(r)))
                return tuple(out)

            identity = tuple(tuple(int(j == k) for j in range(r)) for k in range(r))
            seen = {_word_weight(cartan, []): identity}
            frontier = [([], identity)]
            for _ in range(6):
                nxt = []
                for word, images in frontier:
                    for i in range(r):
                        w2 = [i] + word
                        key = _word_weight(cartan, w2)
                        img = act(images, i)
                        if key in seen:
                            self.assertEqual(seen[key], img)
                        else:
                            self.assertNotIn(img, seen.values())
                            seen[key] = img
                            nxt.append((w2, img))
                frontier = nxt
            # 1 + 2 * 6 elements of length <= 6 for affine A_1, more otherwise.
            self.assertGreaterEqual(len(seen), 13)

    def test_degree_above_top_rank_is_the_empty_state(self):
        result = bruhat(A2, [[0, 1, 0]], 5)
        self.assertEqual((result["n"], result["k"]), (0, 0))

    def test_order_is_independent_of_the_reduced_word(self):
        self.assertEqual(bruhat(A2, [[0, 1, 0]], 1)["state"],
                         bruhat(A2, [[1, 0, 1]], 1)["state"])

    def test_small_instance_against_the_oracle(self):
        words = sorted(w for w in interval_elements(A3, A3_W0).values() if w)
        for a, b in itertools.combinations(words, 2):
            for degree in range(2, 5):
                result = bruhat(A3, [a, b], degree)
                if result["k"] > 0 and result["n"] <= 12:
                    exact = exact_distances(result["state"])
                    self.assertIsNotNone(exact["d"])
                    return
        self.fail("no small down-closed union with k > 0")

    def test_refusals(self):
        for coxeter, words, degree in (
                ([[1, 5], [5, 1]], [[0, 1]], 1),        # non-crystallographic
                ([[1, 3], [4, 1]], [[0, 1]], 1),        # not symmetric
                ([[2, 3], [3, 1]], [[0, 1]], 1),        # bad diagonal
                (A2, [[0, 0]], 1),                      # not reduced
                (A2, [[0, 2]], 1),                      # index out of range
                (A2, [[0, 1]], 0),                      # degree 0
                (A2, [], 1)):                           # no word
            with self.subTest(coxeter=coxeter, words=words, degree=degree):
                with self.assertRaises(Malformed):
                    bruhat(coxeter, words, degree)


def monomial(m, delta, gamma):
    return construct({"constructor": "L-MONOMIAL", "m": m,
                      "delta": delta, "gamma": gamma})


def downset(m, gens):
    masks = [sum(1 << v for v in g) for g in gens]
    return {x for x in range(1 << m) if any(x & g == x for g in masks)}


def random_admissible(rng, m):
    """Random generators with {} in Gamma <= Delta <= Delta^perp."""
    full = (1 << m) - 1
    while True:
        gens = [[v for v in range(m) if rng.random() < 0.35] for _ in range(rng.randint(1, 3))]
        D = downset(m, gens)
        if any((a | b) == full for a in D for b in D):
            continue
        members = sorted(D)
        gamma = [[v for v in range(m) if (x >> v) & 1]
                 for x in rng.sample(members, rng.randint(1, min(3, len(members))))]
        return gens, gamma


class MonomialTests(unittest.TestCase):
    def test_n_and_k_cells(self):
        rng = random.Random(673)
        for _ in range(40):
            m = rng.randint(2, 6)
            delta, gamma = random_admissible(rng, m)
            with self.subTest(m=m, delta=delta, gamma=gamma):
                result = monomial(m, delta, gamma)
                size = len(downset(m, gamma))
                self.assertEqual(result["n"], 2 ** m - size)
                self.assertEqual(result["k"], size)
                self.assertEqual(result["dropped_rows"], 0)
                self.assertTrue(orthogonal(result["state"]))

    def test_closed_form_distance_against_the_oracle(self):
        # Wills, arXiv 2608.24000, Proposition "downsets to quantum code":
        # d = d_Z = min_{A in Delta^perp} |{V <= complement(A) : V not in Gamma}|.
        # Agreement at small n is evidence for the transcription of the cited
        # closed form, never a proof of it.
        checked = 0
        rng = random.Random(1673)
        for _ in range(60):
            m = rng.randint(2, 4)
            delta, gamma = random_admissible(rng, m)
            result = monomial(m, delta, gamma)
            if result["n"] > 16:
                continue
            exact = exact_distances(result["state"])
            formula = monomial_distance_formula(m, delta, gamma)
            self.assertEqual(exact["Z"], formula)
            self.assertEqual(exact["d"], formula)
            checked += 1
        self.assertGreater(checked, 20)

    def test_closed_form_witness_is_valid(self):
        m, delta, gamma = 4, [[0], [1], [2], [3]], [[]]
        result = monomial(m, delta, gamma)
        lifted = lift_monomial_witnesses(m, delta, gamma, state=result["state"])
        self.assertTrue(lifted["Z"])
        self.assertEqual(lifted["Z"][0]["value"], monomial_distance_formula(m, delta, gamma))
        ledger = construct({"constructor": "L-MONOMIAL", "m": m, "delta": delta,
                            "gamma": gamma, "lift_witnesses": True})["ledger"]
        self.assertEqual(ledger.sector["Z"].upper, 3)
        self.assertEqual(ledger.sector["Z"].lower, 0)

    def test_refusals(self):
        for m, delta, gamma in (
                (3, [[0]], []),                  # Gamma empty
                (3, [[0]], [[1]]),               # Gamma not in Delta
                (2, [[0, 1]], [[]]),             # Delta not in Delta^perp
                (3, [[3]], [[]]),                # index out of range
                (0, [[]], [[]])):                # m = 0
            with self.subTest(m=m, delta=delta, gamma=gamma):
                with self.assertRaises(Malformed):
                    monomial(m, delta, gamma)


def rep(length):
    return [[1 if j in (i, (i + 1) % length) else 0 for j in range(length)]
            for i in range(length)]


def bootstrap(checks, q, w, solutions):
    return construct({"constructor": "L-BOOTSTRAP", "checks": checks,
                      "q": q, "w": w, "solutions": solutions})


def transpose(matrix):
    return [list(col) for col in zip(*matrix)]


class BootstrapTests(unittest.TestCase):
    def test_210_is_the_hypergraph_product_up_to_relabeling(self):
        rng = random.Random(674)
        for _ in range(25):
            m1, n1, m2, n2 = (rng.randint(1, 3) for _ in range(4))
            H1 = [[rng.randint(0, 1) for _ in range(n1)] for _ in range(m1)]
            H2 = [[rng.randint(0, 1) for _ in range(n2)] for _ in range(m2)]
            boot = bootstrap([H1, transpose(H2)], 1, 0, [[[0, 1], [[0], [1]]]])
            hgp = construct({"constructor": "L-HGP", "H1": H1, "H2": H2})
            self.assertEqual((boot["n"], boot["k"]), (hgp["n"], hgp["k"]))

    def test_x_cube(self):
        # (3, 2, 0) with the two independent solutions: the X-cube code,
        # k = 6L - 3 on the L x L x L torus (proposed (classical)).
        solutions = [[[0, 1, 2], [[0], [1]]], [[0, 1, 2], [[0], [2]]]]
        for length in (2, 3):
            result = bootstrap([rep(length)] * 3, 2, 0, solutions)
            self.assertEqual(result["n"], 3 * length ** 3)
            self.assertEqual(result["k"], 6 * length - 3)
        # The third solution is the sum of the other two: no new check.
        three = solutions + [[[0, 1, 2], [[1], [2]]]]
        self.assertEqual(bootstrap([rep(3)] * 3, 2, 0, three)["k"], 15)

    def test_four_dimensional_toric_code(self):
        solutions = [[list(I), [[j] for j in I]]
                     for I in itertools.combinations(range(4), 3)]
        result = bootstrap([rep(3)] * 4, 2, 1, solutions)
        self.assertEqual(result["n"], 6 * 3 ** 4)
        self.assertEqual(result["k"], 6)

    def test_bootstrap_equation_implies_orthogonality(self):
        rng = random.Random(1674)
        for _ in range(20):
            checks = [[[rng.randint(0, 1) for _ in range(rng.randint(1, 2))]
                       for _ in range(rng.randint(1, 2))] for _ in range(3)]
            width = [len(h[0]) for h in checks]
            checks = [[row[:width[i]] + [0] * (width[i] - len(row)) for row in h]
                      for i, h in enumerate(checks)]
            result = bootstrap(checks, 2, 0, [[[0, 1, 2], [[0], [1]]]])
            self.assertTrue(orthogonal(result["state"]))

    def test_small_instance_against_the_oracle(self):
        result = bootstrap([rep(2)] * 3, 2, 0, [[[0, 1, 2], [[0], [1]]],
                                                [[0, 1, 2], [[0], [2]]]])
        self.assertEqual(result["n"], 24)
        small = bootstrap([[[1, 1]], [[1], [1]]], 1, 0, [[[0, 1], [[0], [1]]]])
        hgp = construct({"constructor": "L-HGP", "H1": [[1, 1]], "H2": [[1, 1]]})
        self.assertEqual(small["k"], 1)
        self.assertEqual(exact_distances(small["state"])["d"],
                         exact_distances(hgp["state"])["d"])

    def test_equation_failure_is_no_derivation(self):
        with self.assertRaises(NoDerivation):
            bootstrap([rep(3)] * 3, 2, 0, [[[0, 1, 2], [[0]]]])

    def test_refusals(self):
        for checks, q, w, solutions in (
                ([rep(2)], 1, 0, [[[0, 1], [[0]]]]),             # p < 2
                ([rep(2)] * 2, 2, 0, [[[0, 1], [[0]]]]),         # q >= p
                ([rep(2)] * 2, 1, 1, [[[0, 1], [[0]]]]),         # w >= q
                ([rep(2)] * 3, 2, 0, [[[0, 1], [[0]]]]),         # t <= q
                ([rep(2)] * 3, 2, 0, [[[0, 1, 2], [[0, 1]]]]),   # wrong degree
                ([rep(2)] * 3, 1, 0, [[[0, 1], [[2]]]]),         # outside support
                ([rep(2)] * 3, 2, 0, [[[0, 1, 2], [[0], [0]]]]),  # repeated
                ([rep(2)] * 3, 2, 0, [])):                       # no solution
            with self.subTest(q=q, w=w, solutions=solutions):
                with self.assertRaises(Malformed):
                    bootstrap(checks, q, w, solutions)


if __name__ == "__main__":
    unittest.main()
