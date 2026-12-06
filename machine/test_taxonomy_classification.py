"""Structural checks for the local/global operation classification table in spec/TAXONOMY.md.

These tests check table completeness against ``machine/operation_registry.json``,
valid ``local``/``global`` class tags, non-empty columns, and resolving links;
they do not verify the mathematical content of the cited derivations.
"""

import json
import os
import re
import unittest


HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TAXONOMY_PATH = os.path.join(ROOT, "spec", "TAXONOMY.md")
REGISTRY_PATH = os.path.join(ROOT, "machine", "operation_registry.json")

SECTION_HEADING = "## Local/global operation classification"
LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")


def _parse_classification_table():
    with open(TAXONOMY_PATH, encoding="utf-8") as fh:
        lines = fh.readlines()

    in_section = False
    in_table = False
    rows = {}
    for line in lines:
        stripped = line.strip()
        if stripped == SECTION_HEADING:
            in_section = True
            continue
        if in_section and stripped.startswith("## "):
            break
        if not in_section:
            continue
        if stripped.startswith("| Operation |"):
            in_table = True
            continue
        if in_table and stripped.startswith("| ---"):
            continue
        if in_table:
            if not stripped.startswith("|"):
                break
            cells = [c.strip() for c in stripped.strip("|").split("|")]
            if len(cells) != 8:
                raise AssertionError(f"Expected 8 columns in row: {stripped}")
            op_id = cells[0].strip("`")
            op_class = cells[1].strip("`")
            rows[op_id] = {
                "class": op_class,
                "family_effect": cells[2],
                "moves_w": cells[3],
                "moves_r": cells[4],
                "moves_full": cells[5],
                "moves_sector": cells[6],
                "deriving_cell": cells[7],
            }
    return rows


class TaxonomyClassificationTests(unittest.TestCase):
    def test_every_admitted_operation_has_a_row(self):
        with open(REGISTRY_PATH, encoding="utf-8") as fh:
            registry = json.load(fh)
        admitted = {
            op["id"]
            for op in registry["operations"]
            if op["contract_status"] != "taxonomy-only"
        }
        rows = _parse_classification_table()
        missing = sorted(admitted - set(rows))
        self.assertEqual(missing, [], f"Admitted operations missing from table: {missing}")

    def test_every_row_has_valid_class_and_resolving_deriving_cell(self):
        rows = _parse_classification_table()
        self.assertGreater(len(rows), 0)
        spec_dir = os.path.dirname(TAXONOMY_PATH)
        for op_id, row in rows.items():
            self.assertIn(
                row["class"],
                {"local", "global"},
                f"{op_id} has invalid class {row['class']!r}",
            )
            self.assertTrue(row["family_effect"], f"{op_id} missing family_effect")
            for col in ("moves_w", "moves_r", "moves_full", "moves_sector"):
                self.assertTrue(row[col], f"{op_id} missing {col}")
            links = LINK_RE.findall(row["deriving_cell"])
            self.assertTrue(
                links,
                f"{op_id} deriving_cell must link to a spec/, machine/, or lean/ artifact",
            )
            for target in links:
                rel_path = target.split("#", 1)[0]
                resolved = os.path.normpath(os.path.join(spec_dir, rel_path))
                self.assertTrue(
                    os.path.exists(resolved),
                    f"{op_id} deriving_cell link {target!r} does not exist at {resolved}",
                )


if __name__ == "__main__":
    unittest.main()
