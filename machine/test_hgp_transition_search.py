"""The HGP counterexample of OPERATIONAL_SEMANTICS.md 4.59, Proposition 6,
checked by exhaustive enumeration of the family."""

import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "experiments"))

import hgp_transition_search as search  # noqa: E402

C1 = ((0, 1), frozenset({0b11}), frozenset({0b11}))  # hgp([1], [1])
C2 = ((0, 1), frozenset(), frozenset())               # hgp([0], [0])


class FamilyTests(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.family = {n: search.hgp_family(n)[0] for n in (2, 3)}

    def is_member(self, state):
        n = len(state[0])
        return n >= 2 and search.code_key(*state) in self.family.get(n, set())

    def test_both_ends_are_members(self):
        self.assertTrue(self.is_member(C1))
        self.assertTrue(self.is_member(C2))
        self.assertNotEqual(search.code_key(*C1), search.code_key(*C2))

    def test_the_two_qubit_family_has_three_codes(self):
        self.assertEqual(len(self.family[2]), 3)

    def test_every_move_from_c1_leaves_the_family(self):
        moves = list(search.moves(C1))
        labels = sorted(label for label, _ in moves)
        # No add-check applies: only {0, 1} commutes with {0, 1}, and it is
        # already in both spans.
        self.assertEqual(labels, ["delete X", "delete Z", "extend",
                                  "puncture", "puncture"])
        for label, child in moves:
            self.assertFalse(self.is_member(child), label)

    def test_c1_cannot_reach_a_check_free_member(self):
        result = search.search_from(C1, self.family, n_cap=3)
        self.assertFalse(result["reached"])
        self.assertEqual(result["explored"], 1)


if __name__ == "__main__":
    unittest.main()
