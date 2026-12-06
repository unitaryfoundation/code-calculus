"""The CSS-vs-stabilizer entry contract (`README.md`,
*Challenge entries: CSS only*): CSS entries convert, stabilizer entries are
set aside and refused by both CSS importers, and mislabelled documents are
malformed to `CodeState.from_challenge` and the filter. No distance is
validated here.
"""

import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path

from machine.challenge_entries import convert_entry, filter_entries, main
from machine.ingestion import ingest
from machine.board import board_entries as _board_entries
from machine.priced_calculus import CodeState, Malformed, challenge_code_type

CSS = {"code_type": "CSS", "n": 4, "k": 2,
       "checks": {"X": [[0, 1, 2, 3]], "Z": [[0, 1, 2, 3]]},
       "distance": {"d": 2}}
# The [[5,1,3]] code in the board's checks.S form.
STABILIZER = {
    "code_type": "stabilizer", "n": 5, "k": 1,
    "checks": {"S": [{"X": [0, 3], "Z": [1, 2]}, {"X": [1, 4], "Z": [2, 3]},
                     {"X": [0, 2], "Z": [3, 4]}, {"X": [1, 3], "Z": [0, 4]}]},
    "distance": {"d": 3}}


def without(document, key):
    return {name: value for name, value in document.items() if name != key}


MISLABELLED = {
    "unknown type": dict(CSS, code_type="subsystem"),
    "lower-case type": dict(CSS, code_type="css"),
    "null type": dict(CSS, code_type=None),
    "stabilizer rows typed CSS": dict(STABILIZER, code_type="CSS"),
    "stabilizer rows untyped": without(STABILIZER, "code_type"),
    "CSS rows typed stabilizer": dict(CSS, code_type="stabilizer"),
    "S not a list": dict(STABILIZER, checks={"S": "garbage"}),
    "both check shapes": dict(CSS, checks=dict(CSS["checks"], S=[])),
    "one sector only": dict(CSS, checks={"X": []}),
    "no checks": without(CSS, "checks"),
    "not an object": [CSS],
}


class EntryType(unittest.TestCase):
    def test_the_two_types(self):
        self.assertEqual(challenge_code_type(CSS), "CSS")
        self.assertEqual(challenge_code_type(without(CSS, "code_type")), "CSS")
        self.assertEqual(challenge_code_type(STABILIZER), "stabilizer")

    def test_mislabelled_documents_are_malformed(self):
        for name, document in MISLABELLED.items():
            for reader in (challenge_code_type, CodeState.from_challenge):
                with self.subTest(case=name, reader=reader.__name__):
                    with self.assertRaises(Malformed):
                        reader(document)
            with self.subTest(case=name, reader="convert_entry"):
                self.assertEqual(convert_entry(document)[0], "refused")


class Parents(unittest.TestCase):
    def test_css_entry_converts_to_its_ingested_state(self):
        group, state, reason = convert_entry(CSS)
        self.assertEqual((group, reason), ("css", None))
        self.assertEqual(state, ingest(CSS))
        self.assertEqual((state.n(), state.k()), (4, 2))

    def test_stabilizer_entry_is_no_parent(self):
        self.assertEqual(convert_entry(STABILIZER),
                         ("stabilizer", None, None))
        with self.assertRaisesRegex(Malformed, "stabilizer entry"):
            CodeState.from_challenge(STABILIZER)
        with self.assertRaisesRegex(Malformed, "X list and a Z list"):
            ingest(STABILIZER)

    def test_ingestion_reads_only_what_section_9_names(self):
        retyped = dict(CSS, code_type="subsystem")
        self.assertEqual(ingest(retyped), ingest(CSS))
        self.assertEqual(convert_entry(retyped)[0], "refused")

    def test_css_entry_that_does_not_ingest_is_refused(self):
        group, state, reason = convert_entry(dict(CSS, k=1))
        self.assertEqual((group, state), ("refused", None))
        self.assertIn("declared k", reason)

    def test_stabilizer_entries_do_not_enter_the_css_board(self):
        board = [dict(CSS, w=4), dict(STABILIZER, w=4)]
        self.assertEqual(_board_entries(board), [(4, 2, 2, 4)])


class Directory(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.codes = Path(scratch.name)
        (self.codes / "a-css.json").write_text(json.dumps(CSS))
        (self.codes / "b-stab.json").write_text(json.dumps(STABILIZER))
        (self.codes / "c-broken.json").write_text("{")
        (self.codes / "notes.txt").write_text("not an entry")

    def run_main(self, *args):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            status = main(list(args))
        return status, out.getvalue().splitlines()

    def test_every_entry_lands_in_one_group(self):
        got = [(path.name, group)
               for path, group, _, _ in filter_entries(self.codes)]
        self.assertEqual(got, [("a-css.json", "css"),
                               ("b-stab.json", "stabilizer"),
                               ("c-broken.json", "refused")])

    def test_command_line(self):
        self.assertEqual(self.run_main(str(self.codes)),
                         (0, ["css 1", "stabilizer 1", "refused 1"]))
        self.assertEqual(self.run_main(str(self.codes), "--list", "css"),
                         (0, [str(self.codes / "a-css.json")]))

    def test_missing_directory_is_an_error(self):
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(self.run_main(str(self.codes / "absent"))[0], 1)


if __name__ == "__main__":
    unittest.main()
