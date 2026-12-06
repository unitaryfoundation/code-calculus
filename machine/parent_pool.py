"""Reading a qldpc-challenge parent pool: ledgers, selection, coverage.

The board exports its entries as a parent-pool manifest
(``research/kit/parent_pool.py`` in qldpc-challenge, ``schema_version`` 1,
``research/kit/parent_pool.schema.json``):
``{"schema_version", "count", "parents": [record, ...], ...}``. Each record is
a presentation ``CodeState.from_challenge`` reads (``n``, ``k``, ``checks``)
whose ``distance`` block holds the entry's witnesses, a ``tier``
(``exact``, ``lower_bounded``, or ``upper_bound``), and a full-distance
``lower_bound`` (equal to ``d`` when exact, null when upper-bound only).
``machine/fixtures/qldpc_parent_pool.json`` is an exported example.

This module is consumer tooling:

* `ledger_from_record` builds a record's state and ledger. Upper endpoints
  come from its validated witnesses; the lower endpoint starts at 0 and is
  raised by the ``lower_bound`` of an ``exact`` or ``lower_bounded`` record
  as an ``input lower bound`` naming what was read
  (`DistanceLedger.from_challenge` with ``document_lower_bound=True``,
  `challenge_lower_bound`). The consumer checks the bound's shape, not its
  truth. A record without one keeps the default lower endpoint of 0, not 1:
  the spec's default interval is ``[0, +inf)`` and a nonzero lower endpoint
  needs a source (`spec/JUDGMENT_LAYER.md` §2b, §2c). A bound under any
  other tier is ignored. A certified tier whose bound breaks the manifest
  contract makes the record malformed.
* `select_parents` filters a pool by tier, stated lower bound, and gap
  ``d - lower_bound``, and can order the survivors by gap. Under every
  filter it leaves out a record whose bound the ledger would refuse
  (`bound_refusal`); it builds no ledger.
* `lower_bound_coverage` reports how much of a pool is exact, lower-bounded,
  or upper-bound only, the distribution of gaps, the ignored bounds, and the
  malformed records.

Run ``python3 -m machine.parent_pool parents.json`` for the coverage report.
"""

import argparse
import json
import sys
from collections import Counter

from machine.intervals import (
    CERTIFIED_LOWER_BOUND_TIERS,
    DistanceLedger,
    challenge_lower_bound,
    uncertified_bound_reason,
)
from machine.state import CodeState, Malformed, NoDerivation

TIERS = ("exact", "lower_bounded", "upper_bound")


def load_pool(source):
    """The records of a pool: a manifest dict, a path to one, or a list."""
    if isinstance(source, str):
        with open(source) as handle:
            source = json.load(handle)
    if isinstance(source, dict):
        if "parents" not in source:
            raise Malformed("a parent-pool manifest has a 'parents' list")
        source = source["parents"]
    if not isinstance(source, list) or not all(isinstance(r, dict)
                                               for r in source):
        raise Malformed("a parent pool is a list of records")
    return list(source)


def record_tier(record):
    """The record's tier: its own, or ``upper_bound`` when it states none."""
    distance = record.get("distance") or {}
    tier = distance.get("tier")
    return tier if tier in TIERS else "upper_bound"


def record_gap(record):
    """``d - lower_bound``, or ``None`` without a readable certified bound."""
    distance = record.get("distance") or {}
    d = distance.get("d", record.get("d"))
    try:
        carried = challenge_lower_bound(record)
    except Malformed:
        return None
    if carried is None or not isinstance(d, int) or isinstance(d, bool):
        return None
    return d - carried["value"]


def ledger_from_record(record, lower_bounds=None):
    """``(state, ledger)`` for a CSS parent-pool record.

    The record's certified lower bound is read (``document_lower_bound``);
    a bound under any other tier is ignored. Raises `Malformed` for a record
    that is not CSS, does not ingest, has a certified tier whose bound breaks
    the manifest contract, or states a bound above its witnesses.
    """
    code_type = record.get("code_type", "CSS")
    if code_type != "CSS":
        raise Malformed("only CSS records can be parents, not %r" % code_type)
    state = CodeState.from_challenge(record)
    ledger = DistanceLedger.from_challenge(state, record, lower_bounds,
                                           document_lower_bound=True)
    return state, ledger


def bound_refusal(record):
    """Why `ledger_from_record` would refuse the record's bound, or ``None``.

    Read from the record's declared fields alone: a certified tier whose
    bound breaks the manifest contract (`challenge_lower_bound`), or a
    certified bound above one of the record's witness values
    ``distance.X.value`` and ``distance.Z.value``. A bound that is ignored
    for its tier is not refused here: the record loads without it. No ledger
    is built, so checks, witnesses, and ``k`` are not validated.
    """
    try:
        carried = challenge_lower_bound(record)
    except Malformed as exc:
        return str(exc)
    if carried is None:
        return None
    for side in ("X", "Z"):
        item = record["distance"].get(side)
        value = item.get("value") if isinstance(item, dict) else None
        if type(value) is int and carried["value"] > value:
            return ("distance.lower_bound %d is above the %s witness value %d"
                    % (carried["value"], side, value))
    return None


def select_parents(pool, *, tiers=None, min_lower_bound=None, max_gap=None,
                   code_types=("CSS",), n_max=None, order=None):
    """The records of ``pool`` that pass every filter given.

    ``tiers`` keeps records whose tier is listed. ``min_lower_bound`` keeps
    records whose certified lower bound is at least that value, and
    ``max_gap`` those whose gap ``d - lower_bound`` is at most that value;
    either drops a record without a certified bound, including one whose
    stated bound is ignored for its tier. ``code_types`` and ``n_max``
    filter on the presentation. ``order="gap"`` sorts the survivors by gap,
    then ``n``, then slug; the default keeps the pool's order.

    Whatever the filters, a record whose bound the ledger would refuse
    (`bound_refusal`) is not returned. No ledger is built here, so a returned
    record can still fail in `ledger_from_record` for a reason unrelated to
    its bound (checks, witnesses, ``k``, a non-CSS type); that raises in the
    caller. `lower_bound_coverage` with ``check_ledgers`` lists every CSS
    record that fails, and why.
    """
    if tiers is not None:
        tiers = tuple(tiers)
        unknown = [t for t in tiers if t not in TIERS]
        if unknown:
            raise Malformed("unknown tier(s) %s; tiers are %s"
                            % (", ".join(unknown), ", ".join(TIERS)))
    if order not in (None, "gap"):
        raise Malformed("order is None or 'gap'")
    out = []
    for record in load_pool(pool):
        if code_types is not None \
                and record.get("code_type", "CSS") not in code_types:
            continue
        if n_max is not None and record.get("n", 0) > n_max:
            continue
        if tiers is not None and record_tier(record) not in tiers:
            continue
        if bound_refusal(record) is not None:
            continue
        if min_lower_bound is not None or max_gap is not None:
            carried = challenge_lower_bound(record)
            if carried is None:
                continue
            if min_lower_bound is not None \
                    and carried["value"] < min_lower_bound:
                continue
            gap = record_gap(record)
            if max_gap is not None and (gap is None or gap > max_gap):
                continue
        out.append(record)
    if order == "gap":
        out.sort(key=lambda r: (record_gap(r) if record_gap(r) is not None
                                else float("inf"), r.get("n", 0),
                                str(r.get("slug", ""))))
    return out


def lower_bound_coverage(pool, *, check_ledgers=False):
    """How much of ``pool`` carries a certified lower bound.

    Returns ``count``; ``tiers``, the counts of well-formed records by
    ``exact``, ``lower_bounded``, and ``upper_only``; ``gaps``, the
    distribution of ``d - lower_bound`` over the records with a certified
    bound; ``refused``, the records whose stated bound is ignored because of
    their tier (they are counted ``upper_only`` and still load); and
    ``malformed``, the records whose certified tier and bound break the
    manifest contract (they are in no tier count). With ``check_ledgers``
    every CSS record, malformed ones included, is also loaded through
    `ledger_from_record`, and ``ledger_failures`` lists each that fails with
    the reason (malformed, a bound above its witnesses, a record that does
    not ingest).
    """
    records = load_pool(pool)
    tiers = Counter()
    gaps = Counter()
    refused = []
    malformed = []
    failed = []
    for record in records:
        slug = record.get("slug")
        try:
            carried = challenge_lower_bound(record)
        except Malformed as exc:
            malformed.append({"slug": slug, "reason": str(exc)})
        else:
            if carried is None:
                tiers["upper_only"] += 1
                reason = uncertified_bound_reason(record)
                if reason is not None:
                    refused.append({"slug": slug, "reason": reason})
            else:
                tiers[carried["tier"]] += 1
                gap = record_gap(record)
                if gap is not None:
                    gaps[gap] += 1
        if check_ledgers and record.get("code_type", "CSS") == "CSS":
            try:
                ledger_from_record(record)
            except (Malformed, NoDerivation) as exc:
                failed.append({"slug": slug, "reason": str(exc)})
    report = {
        "count": len(records),
        "tiers": {tier: tiers.get(tier, 0)
                  for tier in CERTIFIED_LOWER_BOUND_TIERS + ("upper_only",)},
        "gaps": {str(gap): gaps[gap] for gap in sorted(gaps)},
        "refused": refused,
        "malformed": malformed,
    }
    if check_ledgers:
        report["ledger_failures"] = failed
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Lower-bound coverage of a qldpc-challenge parent pool.")
    parser.add_argument("pool", help="parent-pool manifest (JSON)")
    parser.add_argument("--check-ledgers", action="store_true",
                        help="also build every CSS record's ledger")
    args = parser.parse_args(argv)
    json.dump(lower_bound_coverage(args.pool, check_ledgers=args.check_ledgers),
              sys.stdout, indent=2)
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())


__all__ = [
    "TIERS",
    "bound_refusal",
    "ledger_from_record",
    "load_pool",
    "lower_bound_coverage",
    "record_gap",
    "record_tier",
    "select_parents",
]
