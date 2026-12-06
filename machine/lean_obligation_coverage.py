"""Lean coverage of the obligation ledger, by citation.

For each obligation section of `spec/OBLIGATIONS.md` (a heading of the form
``## `OBL-...` ``) this report lists the Lean theorems the section cites by
name, and separates the names that are declared under `lean/CodeCalculus/`
from the names that are not.

It reads text. It does not run Lean, and it does not check that a cited
theorem states what the section says it states: that is checked by reading.
A section with no cited theorem may still be covered by a theorem it does
not name, and a section with a cited theorem may be covered only in part.
The report is a navigation aid and a stale-citation check, not evidence of
mechanization. It complements `lean_fixture_coverage.py`, which reports
coverage of the pinned fixtures.

Usage: ``python machine/lean_obligation_coverage.py [--json]``.
Exit status is non-zero when a section cites a theorem name next to a Lean
module path and no such theorem is declared.
"""

import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OBLIGATIONS = os.path.join(ROOT, "spec", "OBLIGATIONS.md")
LEAN_DIR = os.path.join(ROOT, "lean", "CodeCalculus")

_HEADING = re.compile(r"^## `(OBL-[A-Z0-9-]+)`", re.M)
_DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?theorem\s+([A-Za-z_][\w.?!']*)", re.M)
_TICKED = re.compile(r"`([A-Za-z_][\w.?!']*)`")
# A name written the way the ledger writes Lean theorem names: lower-case
# start and at least one underscore (`wf_of_eval`, `eval_skip_seq_iff`).
_THEOREM_SHAPED = re.compile(r"^[a-z][\w.?!']*_[\w.?!']*$")


def lean_theorems(lean_dir=LEAN_DIR):
    """Map each theorem name declared under `lean_dir` to its module names.

    A theorem declared inside a namespace is indexed by its short name, which
    is how the ledger cites it.
    """
    index = {}
    if not os.path.isdir(lean_dir):
        return index
    for name in sorted(os.listdir(lean_dir)):
        if not name.endswith(".lean"):
            continue
        with open(os.path.join(lean_dir, name), encoding="utf-8") as handle:
            text = handle.read()
        for match in _DECL.finditer(text):
            short = match.group(1).split(".")[-1]
            index.setdefault(short, []).append(name[:-len(".lean")])
    return index


def obligation_sections(path=OBLIGATIONS):
    """The obligation sections, as ``[(obligation_id, section_text)]`` in
    document order. A section runs to the next level-two heading."""
    with open(path, encoding="utf-8") as handle:
        text = handle.read()
    starts = [(m.start(), m.group(1)) for m in _HEADING.finditer(text)]
    level_two = [m.start() for m in re.finditer(r"^## ", text, re.M)]
    out = []
    for start, obligation in starts:
        later = [pos for pos in level_two if pos > start]
        end = later[0] if later else len(text)
        out.append((obligation, text[start:end]))
    return out


def _mechanization_sentences(section):
    """The paragraphs of a section that name a Lean module path. A cited
    theorem that is missing counts as stale only inside one of these."""
    return [para for para in re.split(r"\n\s*\n", section)
            if "lean/CodeCalculus/" in para or ".lean`" in para]


def coverage_report(obligations_path=OBLIGATIONS, lean_dir=LEAN_DIR):
    index = lean_theorems(lean_dir)
    rows = []
    for obligation, section in obligation_sections(obligations_path):
        cited = []
        for name in _TICKED.findall(section):
            short = name.split(".")[-1]
            if short in index and short not in cited:
                cited.append(short)
        stale = []
        for para in _mechanization_sentences(section):
            for name in _TICKED.findall(para):
                short = name.split(".")[-1]
                if (_THEOREM_SHAPED.match(short) and short not in index
                        and short not in stale and _looks_cited_as_lean(para, name)):
                    stale.append(short)
        rows.append({
            "obligation": obligation,
            "cited_theorems": cited,
            "modules": sorted({mod for name in cited for mod in index[name]}),
            "stale_citations": stale,
        })
    return {
        "obligations": len(rows),
        "with_cited_theorem": sum(1 for row in rows if row["cited_theorems"]),
        "without_cited_theorem": [row["obligation"] for row in rows
                                  if not row["cited_theorems"]],
        "stale_citations": {row["obligation"]: row["stale_citations"]
                            for row in rows if row["stale_citations"]},
        "lean_theorems_indexed": len(index),
        "rows": rows,
    }


def _looks_cited_as_lean(paragraph, name):
    """True when `name` is followed, inside its sentence, by a parenthesis
    that names a Lean module, which is how the ledger attributes a theorem:
    ``` `wf_graftState` (`lean/CodeCalculus/GraftWellFormedness.lean`, ...) ```."""
    pattern = r"`%s`\s*\(\s*`lean/CodeCalculus/\w+\.lean`" % re.escape(name)
    return re.search(pattern, paragraph) is not None


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    report = coverage_report()
    if "--json" in argv:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print("obligation sections: %d" % report["obligations"])
        print("citing a declared Lean theorem: %d" % report["with_cited_theorem"])
        print("Lean theorems indexed: %d" % report["lean_theorems_indexed"])
        for row in report["rows"]:
            print("%-40s %3d theorem(s) in %s" % (
                row["obligation"], len(row["cited_theorems"]),
                ", ".join(row["modules"]) or "-"))
        if report["without_cited_theorem"]:
            print("no declared theorem cited: %s"
                  % ", ".join(report["without_cited_theorem"]))
        for obligation, names in sorted(report["stale_citations"].items()):
            print("STALE in %s: %s" % (obligation, ", ".join(names)))
    return 1 if report["stale_citations"] else 0


if __name__ == "__main__":
    sys.exit(main())
