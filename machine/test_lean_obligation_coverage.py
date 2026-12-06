"""The obligation-ledger coverage report."""

import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import lean_obligation_coverage as loc


class LeanObligationCoverageTests(unittest.TestCase):
    def test_report_covers_every_obligation_section(self):
        report = loc.coverage_report()
        with open(loc.OBLIGATIONS, encoding="utf-8") as handle:
            headings = [line for line in handle if line.startswith("## `OBL-")]
        self.assertEqual(report["obligations"], len(headings))
        self.assertGreater(report["lean_theorems_indexed"], 1000)

    def test_a_mechanized_obligation_cites_declared_theorems(self):
        rows = {row["obligation"]: row for row in loc.coverage_report()["rows"]}
        self.assertIn("wf_rebaseState",
                      rows["OBL-WELL-FORMEDNESS-PRESERVATION"]["cited_theorems"])
        self.assertIn("RebaseWellFormedness",
                      rows["OBL-WELL-FORMEDNESS-PRESERVATION"]["modules"])

    def test_no_stale_citation_on_main(self):
        self.assertEqual(loc.coverage_report()["stale_citations"], {})

    def test_a_theorem_with_an_attribute_on_its_line_is_indexed(self):
        with tempfile.TemporaryDirectory() as lean_dir:
            with open(os.path.join(lean_dir, "Demo.lean"), "w", encoding="utf-8") as handle:
                handle.write("@[simp] theorem tagged_fact : True := trivial\n"
                             "@[simp] private theorem hidden_fact : True := trivial\n")
            self.assertEqual(sorted(loc.lean_theorems(lean_dir)),
                             ["hidden_fact", "tagged_fact"])

    def test_a_missing_theorem_cited_with_its_module_is_reported(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean_dir = os.path.join(tmp, "lean")
            os.mkdir(lean_dir)
            with open(os.path.join(lean_dir, "Demo.lean"), "w", encoding="utf-8") as handle:
                handle.write("namespace Demo\ntheorem real_fact : True := trivial\nend Demo\n")
            ledger = os.path.join(tmp, "OBLIGATIONS.md")
            with open(ledger, "w", encoding="utf-8") as handle:
                handle.write(
                    "## `OBL-DEMO` — demo\n\n"
                    "Mechanized as `real_fact` and `gone_fact`\n"
                    "(`lean/CodeCalculus/Demo.lean`).\n\n"
                    "The word `not_a_theorem` in prose is not a citation.\n\n"
                    "## `OBL-OTHER` — other\n\nNo Lean statement.\n")
            report = loc.coverage_report(ledger, lean_dir)
            rows = {row["obligation"]: row for row in report["rows"]}
            self.assertEqual(rows["OBL-DEMO"]["cited_theorems"], ["real_fact"])
            self.assertEqual(report["stale_citations"], {"OBL-DEMO": ["gone_fact"]})
            self.assertEqual(report["without_cited_theorem"], ["OBL-OTHER"])


if __name__ == "__main__":
    unittest.main()
