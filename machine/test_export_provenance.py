"""`export_challenge_entry` and a parent without a provenance block.

A constructor-seeded code, or a board record such as
`machine/fixtures/qldpc_16_6_4_parent.json`, carries no ``provenance``. The
exporter copied ``parent["provenance"]`` and raised ``KeyError``; it now
takes ``provenance=`` explicitly and refuses a parent with neither, without
inventing the authors the board requires.
"""

import json
import os
import unittest

from machine.intervals import DistanceLedger
from machine.priced_calculus import CodeState, Malformed, export_challenge_entry

FIXTURES = os.path.join(os.path.dirname(__file__), "fixtures")


def _load(name):
    with open(os.path.join(FIXTURES, name)) as handle:
        record = json.load(handle)
    state = CodeState.from_challenge(record)
    return record, state, DistanceLedger.from_challenge(state, record)


class ExportProvenanceTests(unittest.TestCase):
    def test_parent_without_provenance_is_refused_clearly(self):
        record, state, ledger = _load("qldpc_16_6_4_parent.json")
        self.assertNotIn("provenance", record)
        with self.assertRaises(Malformed) as caught:
            export_challenge_entry(record, state, ledger, "x", "test",
                                   "2026-12-05")
        self.assertIn("provenance=", str(caught.exception))

    def test_explicit_provenance_supplies_the_authors(self):
        record, state, ledger = _load("qldpc_16_6_4_parent.json")
        doc = export_challenge_entry(
            record, state, ledger, "x", "a construction", "2026-12-05",
            provenance={"authors": ["@someone"], "model": "m"})
        self.assertEqual(doc["provenance"]["authors"], ["@someone"])
        self.assertEqual(doc["provenance"]["model"], "m")
        self.assertEqual(doc["provenance"]["construction"], "a construction")
        self.assertEqual(doc["provenance"]["date"], "2026-12-05")

    def test_parent_provenance_is_used_and_not_mutated(self):
        record, state, ledger = _load("qldpc_10_2_3_b.json")
        before = json.dumps(record["provenance"], sort_keys=True)
        doc = export_challenge_entry(record, state, ledger, "x", "c",
                                     "2026-12-05")
        self.assertEqual(doc["provenance"]["authors"],
                         record["provenance"]["authors"])
        self.assertEqual(json.dumps(record["provenance"], sort_keys=True),
                         before)

    def test_a_non_mapping_provenance_is_named_as_such(self):
        # The parent has a block; the message must be about the argument.
        record, state, ledger = _load("qldpc_10_2_3_b.json")
        with self.assertRaises(Malformed) as caught:
            export_challenge_entry(record, state, ledger, "x", "c",
                                   "2026-12-05", provenance="bad")
        self.assertIn("must be a mapping", str(caught.exception))
        self.assertNotIn("carries none", str(caught.exception))

    def test_explicit_provenance_takes_precedence(self):
        record, state, ledger = _load("qldpc_10_2_3_b.json")
        doc = export_challenge_entry(record, state, ledger, "x", "c",
                                     "2026-12-05",
                                     provenance={"authors": ["@other"]})
        self.assertEqual(doc["provenance"]["authors"], ["@other"])


if __name__ == "__main__":
    unittest.main()
