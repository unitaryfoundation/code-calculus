"""`plan`, `run_campaign` and `candidate_moves` take only keywords they read.

Before this change a misspelled option (``supprot_search=True``) was dropped
silently, and any keyword whose name merely contained ``rebase``,
``deletion``, ``priced``, ``priorit``, ``deep`` or ``verify`` switched a move
family, deletion pricing, sector targeting or a verifier on.
"""

import unittest
from collections import Counter

from machine.planner import (
    CANDIDATE_MOVES_EXTRA_KEYWORDS,
    PLAN_EXTRA_KEYWORDS,
    candidate_moves,
    plan,
    run_campaign,
)
from machine.test_support_search import four_qubit_state, ledger


def _families(state, **kwargs):
    return Counter(op["op"] for op in candidate_moves(state, **kwargs))


class UnknownKeywordTests(unittest.TestCase):

    def test_misspelled_options_raise(self):
        state = four_qubit_state()
        with self.assertRaises(TypeError) as caught:
            plan(state, ledger(4), 2, supprot_search=True)
        self.assertIn("supprot_search", str(caught.exception))
        with self.assertRaises(TypeError):
            run_campaign(state, ledger(4), 2, steps=1, add_chek=True)
        with self.assertRaises(TypeError):
            list(candidate_moves(state, rebsae=True))

    def test_substring_names_no_longer_switch_moves_on(self):
        state = four_qubit_state()
        with self.assertRaises(TypeError):
            list(candidate_moves(state, my_rebase_note="x"))
        with self.assertRaises(TypeError):
            plan(state, ledger(4), 2, priced_deletion_note=True)
        with self.assertRaises(TypeError):
            plan(state, ledger(4), 2, deep_verify_children=lambda *_: 2)

    def test_declared_and_listed_keywords_still_work(self):
        state = four_qubit_state()
        self.assertGreaterEqual(_families(state, rebase=True)["P-REBASE"],
                                _families(state)["P-REBASE"])
        plan(state, ledger(4), 2, w_first=True, cnot_swap=False,
             targeted_sector="X")
        self.assertTrue({"w_first", "cnot_swap"} <= PLAN_EXTRA_KEYWORDS)
        self.assertTrue({"w_first", "objective"} <= CANDIDATE_MOVES_EXTRA_KEYWORDS)


if __name__ == "__main__":
    unittest.main()
