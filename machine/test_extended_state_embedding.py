"""Evidence for the embedding claims of a development design note
proposing an extended-state layer.

The note proposes embedding a CSS state into the stabilizer sort by reading
an X row with support ``s`` as the pair ``(s, {})`` and a Z row as
``({}, s)``. These tests check, on small random CSS states against the
exhaustive oracles, that the embedding keeps well-formedness, ``n``, ``k``,
and ``w``, that the Pauli distance of the image is the smaller sector
distance, that the four kernel moves commute with it, and that the two
sector distances of a halving parent agree. Agreement is evidence about the
proposal's statements. It confirms nothing and admits nothing.
"""

import os
import random
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
EXP = os.path.join(HERE, "experiments")
for path in (EXP, HERE):
    if path not in sys.path:
        sys.path.insert(0, path)

import symplectic_conformance_harness as harness

from machine.oracle import exact_distances
from machine.priced_calculus import CodeState, NoDerivation, Row
from machine.symplectic_calculus import SymplecticState

SEED = 20261128


def random_css_state(rng, labels, prefix="a"):
    """A well-formed random CSS state: rows are drawn sector by sector and
    kept when ``add_check`` accepts them."""
    state = CodeState(tuple(labels), (), frozenset())
    for _ in range(rng.randrange(0, 3 * len(labels))):
        support = tuple(q for q in labels if rng.random() < 0.5)
        if not support:
            continue
        try:
            state = state.add_check(rng.choice("XZ"), support)
        except NoDerivation:
            continue
    state.validate()
    return state


def css_states(count, low=2, high=5):
    rng = random.Random(SEED)
    for _ in range(count):
        n = rng.randint(low, high)
        yield rng, random_css_state(rng, list(range(n)))


class EmbeddingTests(unittest.TestCase):
    def test_image_is_well_formed_with_the_same_n_k_w(self):
        mixed = 0
        for _, css in css_states(120):
            image = SymplecticState.from_css(css)
            image.validate()
            self.assertEqual(image.n(), css.n())
            self.assertEqual(image.k(), css.k())
            self.assertEqual(image.w(), css.w())
            self.assertEqual(image.used, css.used)
            back = image.to_css()
            self.assertEqual(sorted((r.id, r.sector, tuple(r.support)) for r in back.rows),
                             sorted((r.id, r.sector, tuple(r.support)) for r in css.rows))
            if css.sector_rows("X") and css.sector_rows("Z"):
                mixed += 1
        self.assertGreater(mixed, 20)

    def test_pauli_distance_of_the_image_is_the_smaller_sector_distance(self):
        finite = 0
        unequal = 0
        for _, css in css_states(120):
            exact = exact_distances(css)
            pauli, _ = harness.pauli_distance(SymplecticState.from_css(css))
            self.assertEqual(pauli, exact["d"])
            if exact["d"] is not None:
                finite += 1
            if exact["X"] != exact["Z"]:
                unequal += 1
        self.assertGreater(finite, 20)
        self.assertGreater(unequal, 10)

    def test_kernel_moves_commute_with_the_embedding(self):
        deletions = 0
        additions = 0
        for rng, css in css_states(120):
            image = SymplecticState.from_css(css)
            for row in css.rows:
                child = css.delete_check(row.id)
                self.assertEqual(SymplecticState.from_css(child).as_json(),
                                 image.delete_check(row.id).as_json())
                deletions += 1
            support = tuple(q for q in css.Q if rng.random() < 0.5)
            sector = rng.choice("XZ")
            pair = (support, ()) if sector == "X" else ((), support)
            try:
                child = css.add_check(sector, support)
            except NoDerivation:
                with self.assertRaises(NoDerivation):
                    image.add_check(*pair)
                continue
            self.assertEqual(SymplecticState.from_css(child).as_json(),
                             image.add_check(*pair).as_json())
            additions += 1
        self.assertGreater(deletions, 50)
        self.assertGreater(additions, 5)

    def test_direct_sum_commutes_with_the_embedding(self):
        rng = random.Random(SEED)
        for _ in range(40):
            left = random_css_state(rng, [0, 1, 2])
            right_rows = random_css_state(rng, [0, 1, 2])
            # Shift the right factor onto disjoint labels and identifiers.
            right = CodeState(
                (10, 11, 12),
                tuple(Row("b%d" % (i + 1), r.sector, tuple(q + 10 for q in r.support))
                      for i, r in enumerate(right_rows.rows)),
                frozenset("b%d" % (i + 1) for i in range(len(right_rows.rows))))
            right.validate()
            css_sum = CodeState.direct_sum(left, right)
            sym_sum = SymplecticState.direct_sum(SymplecticState.from_css(left),
                                                 SymplecticState.from_css(right))
            self.assertEqual(sorted(map(str, SymplecticState.from_css(css_sum).as_json()["rows"])),
                             sorted(map(str, sym_sum.as_json()["rows"])))
            self.assertEqual(SymplecticState.from_css(css_sum).used, sym_sum.used)


class HalvingParentTests(unittest.TestCase):
    def test_sector_distances_of_a_halving_parent_agree(self):
        rng = random.Random(SEED)
        finite = 0
        for _ in range(60):
            n = rng.randint(2, 4)
            state = harness.random_stabilizer_state(rng, list(range(n)))
            parent = state.double()
            # The copy swap is a halving involution of every doubled code.
            SymplecticState.halve(parent, state.doubling_pairs())
            exact = exact_distances(parent)
            self.assertEqual(exact["X"], exact["Z"])
            self.assertEqual(exact["d"], exact["X"])
            if exact["d"] is not None:
                finite += 1
        self.assertGreater(finite, 10)


if __name__ == "__main__":
    unittest.main()
