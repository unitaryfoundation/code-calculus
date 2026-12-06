"""A staged refutation is evidence: the screen's witness tightens the child.

On the board parent [[16,6,4]] (``machine/fixtures/qldpc_16_6_4_parent.json``,
copied from a qldpc-challenge parent-pool record), a single ``E-PEEL`` step
gives a child whose full interval is ``[3, 4]``. The staged screen finds a
weight-3 Z logical, so the carried upper endpoint 4 is not tight. Before this
change the campaign refused the child outright. Now the witness is fed through
the consumer's transport, the child becomes exact ``[3, 3]``, and it is
adopted only when it still reaches the campaign target: staged at target 3,
refused at target 4.

These tests pin that fallback, so their campaign turns the plan-time
information-set stage off: with it on, the planner finds the weight-3 Z
logical itself and the child is exact before staging (the last test class).
"""

import json
import os
import unittest

from machine.parent_pool import ledger_from_record
from machine.planner import run_campaign

HERE = os.path.dirname(os.path.abspath(__file__))
FIXTURE = os.path.join(HERE, "fixtures", "qldpc_16_6_4_parent.json")
STAGED = (2000, 20000)


def _parent():
    with open(FIXTURE) as fh:
        record = json.load(fh)
    return ledger_from_record(record)


def _campaign(target, information_set_trials=0, **kwargs):
    state, ledger = _parent()
    return run_campaign(state, ledger, target, steps=1,
                        support_search={"budget": 64, "max_weight": 3,
                                        "information_set_trials":
                                            information_set_trials},
                        staged=True, staged_depths=STAGED,
                        return_states=True, **kwargs)


class ScreenTighteningTest(unittest.TestCase):

    def test_refuted_child_is_tightened_and_staged_at_lower_target(self):
        history = _campaign(3)
        step = history[0]
        self.assertIn("tightened_from_screen", step)
        self.assertEqual(step["tightened_from_screen"]["full_after"], [3, 3])
        self.assertFalse(step["staged"]["refuted"])
        self.assertEqual([step["ledger"].full.lower, step["ledger"].full.upper],
                         [3, 3])

    def test_tightened_child_below_target_is_not_adopted(self):
        # At target 4 the k = 7 puncture of qubit 0 survives domination (k is
        # a guard, and the peel is behind on k) and ranks first.  Requiring a
        # child lower endpoint of 3 leaves the E-PEEL child this test is about.
        history = _campaign(4, min_child_lower=3)
        step = history[0]
        self.assertEqual(step["operation"]["op"], "E-PEEL")
        self.assertNotIn("tightened_from_screen", step)
        self.assertTrue(step["staged"]["refuted"])
        self.assertEqual(step["staged"]["refuted_side"], "Z")
        self.assertEqual(step["staged"]["refuted_witness"]["value"], 3)


class PlanTimeInformationSetTest(unittest.TestCase):
    """With the stage on, the weight-3 logical is found while planning."""

    def test_child_is_exact_before_staging_at_target_3(self):
        step = _campaign(3, information_set_trials=8)[0]
        self.assertEqual(step["operation"]["op"], "E-PEEL")
        self.assertEqual(step["verdict"], "certify")
        self.assertNotIn("tightened_from_screen", step)
        self.assertEqual(list(step["full"]), [3, 3])
        self.assertFalse(step["staged"]["refuted"])

    def test_no_peel_child_survives_at_target_4(self):
        step = _campaign(4, information_set_trials=8)[0]
        self.assertNotEqual((step.get("operation") or {}).get("op"), "E-PEEL")


if __name__ == "__main__":
    unittest.main()
