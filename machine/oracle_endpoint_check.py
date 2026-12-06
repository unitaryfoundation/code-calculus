"""Compare transported ledger endpoints with exact distances for small codes.

Exact-distance grounding. This module imports the exact oracle,
so it is kept out of the consumer and loop modules: ``machine/README.md``
says the oracle is never imported by the consumer or planner, and the stress
battery's import-hygiene check enforces that over ``CONSUMER_MODULES``.

A ``DistanceLedger`` endpoint of ``None`` is ``+inf`` (``spec/JUDGMENT_LAYER.md``),
so an infinite lower endpoint is a claim that the distance is unbounded below
the target, and an infinite upper endpoint is no claim at all. The check
honours both.

Statuses per field (``d``, ``X``, ``Z``):

- ``consistent``: the exact value lies in the interval, or the sector has no
  logical and the upper endpoint is infinite.
- ``refuted``: the exact value is below the lower endpoint, above a finite
  upper endpoint, or the lower endpoint is infinite while a logical exists;
  or the sector has no logical but the upper endpoint is finite. A
  refutation is a defect report. The check never repairs a ledger from it.
- ``no-logical``: the oracle reports no logical operator and the interval is
  consistent with that.
"""

from __future__ import annotations

from typing import Optional

from machine.oracle import ORACLE_N_CEILING, exact_distances

ENDPOINT_CONSISTENT = "consistent"
ENDPOINT_REFUTED = "refuted"
ENDPOINT_NOT_CHECKED = "not-checked"
FIELD_NO_LOGICAL = "no-logical"


def _endpoint_json(value: Optional[int]):
    return "inf" if value is None else value


def field_status(exact: Optional[int], interval) -> str:
    """Status of one exact value against one closed interval (``None`` = +inf)."""
    if exact is None:
        # No logical operator: distance is +inf, so a finite upper endpoint
        # claims a witness that cannot exist.
        return FIELD_NO_LOGICAL if interval.upper is None else ENDPOINT_REFUTED
    if interval.lower is None:
        # An infinite lower endpoint says the distance is unbounded, but a
        # logical exists with finite weight.
        return ENDPOINT_REFUTED
    if exact < interval.lower:
        return ENDPOINT_REFUTED
    if interval.upper is not None and exact > interval.upper:
        return ENDPOINT_REFUTED
    return ENDPOINT_CONSISTENT


def check_endpoints_against_oracle(state, ledger, *, max_n: Optional[int] = None) -> dict:
    """Compare the ledger's intervals with exact distances for a small code.

    Returns ``{"status", "reason", "fields"}``. ``status`` is ``not-checked``
    when ``n`` exceeds the oracle ceiling (``max_n``, capped at
    ``ORACLE_N_CEILING``). Otherwise it is ``refuted`` if any field is refuted,
    and ``consistent`` if none is.
    """
    limit = ORACLE_N_CEILING if max_n is None else min(max_n, ORACLE_N_CEILING)
    if len(state.Q) > limit:
        return {"status": ENDPOINT_NOT_CHECKED,
                "reason": f"n={len(state.Q)} exceeds the oracle ceiling {limit}",
                "fields": {}}
    exact = exact_distances(state)
    intervals = {"d": ledger.full, "X": ledger.sector["X"], "Z": ledger.sector["Z"]}
    fields = {}
    for name, interval in intervals.items():
        value = exact[name]
        status = field_status(value, interval)
        fields[name] = {
            "status": status,
            "exact": value,
            "interval": {"lower": _endpoint_json(interval.lower),
                         "upper": _endpoint_json(interval.upper)},
        }
    refuted = any(f["status"] == ENDPOINT_REFUTED for f in fields.values())
    return {"status": ENDPOINT_REFUTED if refuted else ENDPOINT_CONSISTENT,
            "reason": None, "fields": fields}
