"""End-to-end coverage of two campaign paths that real runs had not reached.

A pre-v0.3.3 discovery campaign (74 runs) only ever saw the ``certified``
certification outcome and never adopted a ``tightened_from_screen`` ledger:
every carried upper endpoint already equalled the exact distance. The unit
tests in `machine/test_staging.py` and `machine/test_campaign_screen_tightening.py`
cover both mechanisms; these tests drive them from a real ``run_campaign``
history, the way `machine/experiments/campaign_with_gate.py` does, and check
the result against the exhaustive oracle.

The input is the board parent [[16,6,4]]
(``machine/fixtures/qldpc_16_6_4_parent.json``). With the plan-time
information-set stage off, one ``E-PEEL`` step gives a child whose carried
interval is ``[3, 4]`` while its exact distance is 3 (Z side): the upper
endpoint 4 is a validated but non-minimal witness.

1. **Certification ``refuted``.** Without the staged screen, that child is
   exported with ``export_challenge_entry`` (claiming d = 4) and staged with
   an exhaustive-oracle certifier: the outcome is ``refuted``, the updated
   ledger's upper endpoint drops to 3, and no file is written.
2. **``tightened_from_screen``.** With the staged screen, the screen's
   weight-3 witness is adopted at target 3 (the final upper equals the
   witness weight and is never below the oracle's exact d), and refused at
   target 4, where the tightened lower endpoint would fall below the target.
"""

import json
import os
import tempfile
import unittest

from machine.intervals import validate_witness
from machine.layout import export_challenge_entry
from machine.oracle import exact_distances
from machine.parent_pool import ledger_from_record
from machine.planner import run_campaign
from machine.priced_calculus import staged_distance_check
from machine.staging import certify_candidate, stage_candidates
from machine.test_staging import oracle_certifier

HERE = os.path.dirname(os.path.abspath(__file__))
FIXTURE = os.path.join(HERE, "fixtures", "qldpc_16_6_4_parent.json")
STAGED = (2000, 20000)
DATE = "2026-12-05"


def _parent():
    with open(FIXTURE) as fh:
        record = json.load(fh)
    state, ledger = ledger_from_record(record)
    return record, state, ledger


def _peel_step(target, staged, **kwargs):
    _, state, ledger = _parent()
    history = run_campaign(state, ledger, target, steps=1,
                           support_search={"budget": 64, "max_weight": 3,
                                           "information_set_trials": 0},
                           staged=staged, staged_depths=STAGED,
                           return_states=True, **kwargs)
    step = history[0]
    assert step["operation"]["op"] == "E-PEEL", step["operation"]
    return step


def _export(step):
    record, _, _ = _parent()
    # A parent-pool record carries no provenance block, which the exporter
    # copies from its parent entry; give it a minimal one.
    record = dict(record, provenance={"authors": ["test"],
                                      "origin": "submission"})
    return export_challenge_entry(
        record, step["state"], step["ledger"],
        "[[16,6,4]] campaign step %d" % step["step"],
        "run_campaign step %d from qldpc_16_6_4_parent" % step["step"], DATE)


class CampaignCertificationRefutedTest(unittest.TestCase):
    """Path 1: an inflated campaign child is refuted by the certifier."""

    @classmethod
    def setUpClass(cls):
        # One campaign and one oracle run for the class; the tests only read
        # them (certification returns a new ledger, checked below).
        cls.step = _peel_step(3, staged=False)
        cls.exact = exact_distances(cls.step["state"])

    def test_campaign_child_carries_an_inflated_upper_endpoint(self):
        self.assertNotIn("staged", self.step)
        self.assertEqual(tuple(self.step["full"]), (3, 4))
        self.assertEqual(self.exact["d"], 3)
        self.assertGreater(self.step["ledger"].full.upper, self.exact["d"])

    def test_certify_candidate_refutes_the_exported_claim(self):
        document = _export(self.step)
        self.assertEqual(document["distance"]["d"], 4)
        before = self.step["ledger"].as_json()
        ledger, record = certify_candidate(
            self.step["state"], self.step["ledger"], oracle_certifier,
            time_limit=30)
        self.assertEqual(record["claimed"], 4)
        self.assertEqual(record["outcome"], "refuted")
        self.assertEqual(ledger.full.upper, self.exact["d"])
        self.assertEqual((ledger.full.lower, ledger.full.upper), (3, 3))
        self.assertTrue(record["exact"])
        # The campaign's ledger is not mutated by certification.
        self.assertEqual(self.step["ledger"].as_json(), before)

    def test_stage_candidates_reports_the_refutation_and_writes_nothing(self):
        document = _export(self.step)
        with tempfile.TemporaryDirectory() as root:
            report = stage_candidates(
                [{"state": self.step["state"], "ledger": self.step["ledger"],
                  "document": document}],
                root, certifier=oracle_certifier, time_limit=30)
            (entry,) = report["candidates"]
            self.assertEqual(entry["outcome"], "refuted")
            self.assertFalse(entry["written"])
            self.assertEqual(entry["certification"]["outcome"], "refuted")
            self.assertEqual(entry["certification"]["after"]["d"],
                             {"lower": 3, "upper": 3})
            self.assertEqual(os.listdir(root), [])

    def test_screened_campaign_child_certifies_instead(self):
        # The campaign_with_gate shape: with the staged screen on, the same
        # child is tightened before export, so its claim certifies.
        step = _peel_step(3, staged=True)
        document = _export(step)
        self.assertEqual(document["distance"]["d"], 3)
        with tempfile.TemporaryDirectory() as root:
            report = stage_candidates(
                [{"state": step["state"], "ledger": step["ledger"],
                  "document": document}],
                root, certifier=oracle_certifier, time_limit=30)
            (entry,) = report["candidates"]
            self.assertEqual(entry["outcome"], "staged")
            self.assertEqual(entry["certification"]["outcome"], "certified")
            self.assertEqual(os.listdir(root), ["%d-%d-3.json" % (
                step["state"].n(), step["state"].k())])


class CampaignScreenTighteningTest(unittest.TestCase):
    """Path 2: the staged screen's witness through a real run_campaign."""

    def _screen_of_untightened_child(self):
        step = _peel_step(3, staged=False)
        screen = staged_distance_check(step["state"], claimed=4,
                                       depths=STAGED)
        self.assertTrue(screen["refuted"])
        return step, screen

    def test_adopted_upper_is_the_screen_witness_weight_and_sound(self):
        _, screen = self._screen_of_untightened_child()
        step = _peel_step(3, staged=True)
        tightened = step["tightened_from_screen"]
        self.assertEqual(tightened["claimed_before"], 4)
        self.assertEqual(tightened["full_before"], [3, 4])
        self.assertEqual(tightened["full_after"], [3, 3])
        self.assertGreaterEqual(tightened["full_after"][0], 3)  # target
        ledger = step["ledger"]
        self.assertEqual(ledger.full.upper, screen["refuted_witness"]["value"])
        self.assertEqual(tuple(step["full"]),
                         (ledger.full.lower, ledger.full.upper))
        self.assertFalse(step["staged"]["refuted"])
        # The adopted witness is a validated logical of the child.
        side = screen["refuted_side"]
        best = min(ledger._valid_witnesses(step["state"], side),
                   key=lambda w: w["value"])
        self.assertEqual(best["value"], ledger.full.upper)
        validate_witness(step["state"], side, best["support"], best["value"])
        # The oracle: an upper endpoint is never below the exact distance.
        exact = exact_distances(step["state"])
        self.assertGreaterEqual(ledger.full.upper, exact["d"])
        self.assertEqual(ledger.full.upper, exact["d"])
        self.assertGreaterEqual(ledger.sector[side].upper, exact[side])

    def test_tightened_lower_below_target_is_not_adopted(self):
        step = _peel_step(4, staged=True, min_child_lower=3)
        self.assertNotIn("tightened_from_screen", step)
        self.assertTrue(step["staged"]["refuted"])
        self.assertEqual(step["staged"]["refuted_witness"]["value"], 3)
        # The carried ledger is left as the campaign produced it.
        self.assertEqual(tuple(step["full"]), (3, 4))
        self.assertEqual((step["ledger"].full.lower, step["ledger"].full.upper),
                         (3, 4))
        self.assertGreaterEqual(step["ledger"].full.upper,
                                exact_distances(step["state"])["d"])


if __name__ == "__main__":
    unittest.main()
