"""Filter qldpc-challenge entries down to the CSS parents, and convert them.

The contract is `README.md`, *Challenge entries: CSS only*: a CSS entry can be
a parent, a stabilizer entry (``checks.S``) cannot.

    python3 machine/challenge_entries.py CODES_DIR [--list css|stabilizer|refused]

Without ``--list`` the three counts are printed. With it, the paths of that
group are printed one per line, a refused path followed by its reason.

An entry is in ``css`` when its type is CSS and `machine.ingestion.ingest`
accepts it. The type check is made here: ingestion itself reads only what
`spec/REPRESENTATION.md` §9 names. A stabilizer entry is classified by its
type, the keys of its checks, and ``checks.S`` being a list: its rows are not
read, and no Clifford making it CSS is searched for. No distance is read or
checked.
"""

import argparse
import json
import sys
from pathlib import Path

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from machine.ingestion import ingest  # noqa: E402
from machine.priced_calculus import Malformed, challenge_code_type  # noqa: E402

GROUPS = ("css", "stabilizer", "refused")


def convert_entry(document):
    """``(group, state, reason)`` for one entry document.

    ``("css", state, None)`` carries the ingested `CodeState`;
    ``("stabilizer", None, None)`` is an entry outside the CSS model;
    ``("refused", None, reason)`` is a document that is neither, including a
    CSS entry the ingestion contract rejects.
    """
    try:
        if challenge_code_type(document) == "stabilizer":
            return "stabilizer", None, None
        return "css", ingest(document), None
    except Malformed as exc:
        return "refused", None, str(exc)


def filter_entries(codes_dir):
    """Yield ``(path, group, state, reason)`` for each ``*.json`` of a
    directory, in file-name order. An unreadable file is ``refused``."""
    codes_dir = Path(codes_dir)
    if not codes_dir.is_dir():
        raise Malformed("%s is not a directory" % codes_dir)
    for path in sorted(codes_dir.glob("*.json")):
        try:
            document = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            yield path, "refused", None, "unreadable entry: %s" % exc
            continue
        yield (path,) + convert_entry(document)


def main(argv=None):
    parser = argparse.ArgumentParser(
        description=__doc__.strip().splitlines()[0])
    parser.add_argument("codes_dir", help="a directory of entries, codes/")
    parser.add_argument("--list", choices=GROUPS, dest="group",
                        help="print the paths of one group")
    args = parser.parse_args(argv)
    counts = dict.fromkeys(GROUPS, 0)
    try:
        for path, group, _, reason in filter_entries(args.codes_dir):
            counts[group] += 1
            if group == args.group:
                print(path if reason is None else "%s\t%s" % (path, reason))
    except Malformed as exc:
        print(exc, file=sys.stderr)
        return 1
    if args.group is None:
        for group in GROUPS:
            print("%s %d" % (group, counts[group]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
