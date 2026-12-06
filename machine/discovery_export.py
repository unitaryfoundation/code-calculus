"""Versioned, read-only export of a planner batch for downstream harnesses.

The data seam. A downstream decision harness needs the candidate
batch that ``machine.planner.plan`` produced, together with the parent state
and ledger, the verdict of each candidate, and an optional per-candidate
compute cost. This module serialises exactly those fields.

Boundary (see the decision-guided harness design boundary and
``AGENTS.md`` *Hard rules*):

- The exporter is read-only. It never re-runs transport, never recomputes an
  interval endpoint, and never changes a verdict. Every value is copied from
  the ``plan`` result, the parent state, or the parent ledger.
- The schema is versioned by ``SCHEMA_VERSION``, independently of the calculus
  release (``spec/VERSIONING.md``). Bump it when a field changes meaning.
- Exporting a batch is not evidence. A verdict in the export is the consumer's
  verdict, carried through unchanged; the export adds no distance value and
  no lower bound.
"""

from __future__ import annotations

import hashlib
import json
import math
from typing import Any, Iterable, Mapping, Optional

SCHEMA_ID = "code-calculus.discovery-export"
SCHEMA_VERSION = "1.1.0"
SUPPORTED_SCHEMA_VERSIONS = ("1.0.0", "1.1.0")
VERDICTS = ("certify", "prune", "re-measure")


def _endpoint_json(value: Optional[int]) -> str | int:
    return "inf" if value is None else value


def interval_json(interval) -> dict:
    """``{"lower": int|"inf", "upper": int|"inf"}`` for a closed interval."""
    return {
        "lower": _endpoint_json(interval.lower),
        "upper": _endpoint_json(interval.upper),
    }


def ledger_summary(ledger) -> dict:
    """Interval fields and witness counts of a ``DistanceLedger``.

    Witness supports are not exported; only how many valid upper-bound
    witnesses each side carries. The counts are the ledger's own entries.
    """
    witnesses = getattr(ledger, "witnesses", None) or {}
    return {
        "d": interval_json(ledger.full),
        "d_X": interval_json(ledger.sector["X"]),
        "d_Z": interval_json(ledger.sector["Z"]),
        "witness_counts": {
            side: len(witnesses.get(side, [])) for side in ("X", "Z")
        },
    }


def state_digest(state) -> str:
    """SHA-256 over the canonical content of a ``CodeState``.

    Covers ``Q``, the labelled rows in their stored order, and ``used``
    (the state model's equality includes ``used``, ``spec/STATE_MODEL.md``).
    The digest identifies a state for logging; it is not a claim about it.
    """
    payload = {
        "Q": list(state.Q),
        "rows": [[row.id, row.sector, list(row.support)] for row in state.rows],
        "used": sorted(state.used),
    }
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(blob).hexdigest()


def candidate_id(index: int) -> str:
    """Stable identifier of the candidate at ``index`` in the exported batch."""
    return f"c{index:04d}"


def _check_cost(cost) -> Optional[float]:
    if cost is None:
        return None
    if isinstance(cost, bool) or not isinstance(cost, (int, float)):
        raise ValueError("compute cost must be a number of seconds or None")
    if not math.isfinite(cost) or cost < 0:
        raise ValueError("compute cost must be a finite nonnegative number")
    return float(cost)


def export_batch(parent_state, parent_ledger, results: Iterable[Mapping[str, Any]], *,
                 target=None, costs: Optional[Mapping[str, float]] = None,
                 run_label: Optional[str] = None) -> dict:
    """Serialise a ``plan`` batch into the versioned export document.

    ``results`` is the list returned by ``machine.planner.plan`` (or a
    ``candidate_moves``-style batch carrying the same keys). The candidates
    keep the order they were given in, so ``rank`` is the consumer's own
    planner order. ``costs`` maps a candidate id from ``candidate_id`` to a
    measured wall-clock or CPU cost; it is recorded, never computed here.
    """
    costs = dict(costs or {})
    candidates = []
    for index, result in enumerate(results):
        cid = candidate_id(index)
        for key in ("operation", "state", "ledger", "verdict", "n", "k"):
            if key not in result:
                raise ValueError(f"candidate {cid} is missing field {key!r}")
        verdict = result["verdict"]
        if verdict not in VERDICTS:
            raise ValueError(f"candidate {cid} has unknown verdict {verdict!r}")
        child_state = result["state"]
        cand_doc = {
            "id": cid,
            "rank": index,
            "operation": result["operation"],
            "n": result["n"],
            "k": result["k"],
            "verdict": verdict,
            "child_digest": state_digest(child_state),
            "ledger": ledger_summary(result["ledger"]),
            "compute_seconds": _check_cost(costs.get(cid)),
        }
        if "covariance_defect" in result and result["covariance_defect"] is not None:
            defect = result["covariance_defect"]
            if isinstance(defect, bool) or not isinstance(defect, (int, float)) or not math.isfinite(defect) or defect < 0:
                raise ValueError(f"candidate {cid}: covariance_defect must be a finite nonnegative number or None")
            cand_doc["covariance_defect"] = float(defect)
        candidates.append(cand_doc)
    return {
        "schema": SCHEMA_ID,
        "schema_version": SCHEMA_VERSION,
        "run_label": run_label,
        "target": None if target is None else str(target),
        "parent": {
            "digest": state_digest(parent_state),
            "n": parent_state.n(),
            "k": parent_state.k(),
            "ledger": ledger_summary(parent_ledger),
        },
        "candidates": candidates,
    }


def _fail(path: str, message: str):
    raise ValueError(f"invalid discovery export at {path}: {message}")


def _check_interval(obj, path: str):
    if not isinstance(obj, dict) or set(obj) != {"lower", "upper"}:
        _fail(path, "expected an object with exactly lower and upper")
    for side in ("lower", "upper"):
        value = obj[side]
        if value == "inf":
            continue
        if isinstance(value, bool) or not isinstance(value, int) or value < 0:
            _fail(f"{path}.{side}", "expected a nonnegative integer or \"inf\"")


def _check_ledger(obj, path: str):
    if not isinstance(obj, dict) or set(obj) != {"d", "d_X", "d_Z", "witness_counts"}:
        _fail(path, "expected d, d_X, d_Z and witness_counts")
    for key in ("d", "d_X", "d_Z"):
        _check_interval(obj[key], f"{path}.{key}")
    counts = obj["witness_counts"]
    if not isinstance(counts, dict) or set(counts) != {"X", "Z"}:
        _fail(f"{path}.witness_counts", "expected counts for X and Z")
    for side in ("X", "Z"):
        value = counts[side]
        if isinstance(value, bool) or not isinstance(value, int) or value < 0:
            _fail(f"{path}.witness_counts.{side}", "expected a nonnegative integer")


def validate_export(doc: Mapping[str, Any]) -> None:
    """Raise ``ValueError`` unless ``doc`` is a well-formed export document.

    Checks shape, types, the supported schema version, verdict vocabulary and
    unique candidate ids. It does not check that the numbers are correct: the
    export carries consumer outputs, and their truth is the consumer's to
    establish (``spec/CLAIMS.md``).
    """
    if not isinstance(doc, dict):
        _fail("$", "expected an object")
    if doc.get("schema") != SCHEMA_ID:
        _fail("$.schema", f"expected {SCHEMA_ID!r}")
    if doc.get("schema_version") not in SUPPORTED_SCHEMA_VERSIONS:
        _fail("$.schema_version", f"unsupported version {doc.get('schema_version')!r}")
    parent = doc.get("parent")
    if not isinstance(parent, dict) or set(parent) != {"digest", "n", "k", "ledger"}:
        _fail("$.parent", "expected digest, n, k and ledger")
    _check_ledger(parent["ledger"], "$.parent.ledger")
    candidates = doc.get("candidates")
    if not isinstance(candidates, list):
        _fail("$.candidates", "expected a list")
    seen = set()
    for index, cand in enumerate(candidates):
        path = f"$.candidates[{index}]"
        if not isinstance(cand, dict):
            _fail(path, "expected an object")
        if cand.get("id") != candidate_id(index) or cand.get("rank") != index:
            _fail(path, "id and rank must follow the batch order")
        if cand["id"] in seen:
            _fail(path, "duplicate candidate id")
        seen.add(cand["id"])
        if cand.get("verdict") not in VERDICTS:
            _fail(f"{path}.verdict", "unknown verdict")
        _check_ledger(cand.get("ledger"), f"{path}.ledger")
        cost = cand.get("compute_seconds")
        if cost is not None and (isinstance(cost, bool)
                                 or not isinstance(cost, (int, float))
                                 or not math.isfinite(cost) or cost < 0):
            _fail(f"{path}.compute_seconds", "expected null or a finite nonnegative number")
        if "covariance_defect" in cand and cand["covariance_defect"] is not None:
            defect = cand["covariance_defect"]
            if (isinstance(defect, bool) or not isinstance(defect, (int, float))
                    or not math.isfinite(defect) or defect < 0):
                _fail(f"{path}.covariance_defect", "expected null or a finite nonnegative number")


def write_export(doc: Mapping[str, Any], path) -> None:
    """Validate ``doc`` and write it as sorted, indented JSON."""
    validate_export(doc)
    with open(path, "w", encoding="utf-8") as handle:
        json.dump(doc, handle, sort_keys=True, indent=2)
        handle.write("\n")
