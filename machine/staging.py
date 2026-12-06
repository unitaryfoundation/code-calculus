"""Candidate staging for board submissions: collisions, variants, certification.

Staging is the step between a consumer search and the board's pre-submission
gate. It takes candidate states with their distance ledgers and produces one
``codes/<slug>.json``-shaped document per staged candidate. This module is
consumer tooling: it changes no calculus rule, verdict, or claim status, and
the in-repo exhaustive oracle stays off its path.

Two concerns live here.

**Collisions and variant naming.** The board keeps one
representative per ``(n, k, d, w)`` group and gives same-parameter variants
suffixed slugs. `staging_report` reads the existing entries (a staging or
board directory, or a list of documents) and the candidates, and reports for
every ``(n, k, d, w)`` group its distinct fingerprints, the slugs already
taken, and which candidate slugs collide. `stage_candidates` then names and
writes the candidates:

* The **fingerprint** of a presentation is the sha256 of the exact canonical
  form of its rows under qubit relabeling (`machine/planner.py`
  ``_exact_canonical_form``; about 1.5 s for the 144-qubit bivariate-bicycle
  code). Equal fingerprints mean the two presentations are equal up to a
  qubit permutation. Unequal fingerprints do **not** mean the codes are
  inequivalent: two generating sets of one code, or one presentation with a
  redundant row added, can give two fingerprints. The error is therefore
  one-sided -- a duplicate may be staged as a variant, never a variant
  dropped as a duplicate. A candidate that carries a ``document`` is
  fingerprinted, like an existing entry, through the rows that document
  lists, so re-staging an entry that lists redundant checks matches it.
* **The document must describe the candidate.** Before a candidate with a
  ``document`` is named, the document is checked against its state and
  ledger: the same ``n`` and ``k``, the same row space in each sector under
  the relabeling `export_challenge_entry` uses, and a reported ``d`` equal to
  the ledger's upper endpoint. A document that fails is refused
  (``document-mismatch``), so no file sits under a slug that names another
  code.
* The **base slug** is ``<n>-<k>-<d>``, with ``d`` the ledger's finite upper
  endpoint (the witnessed value the exported entry reports).
* **Auto-suffixing** is deterministic. Candidates that request an explicit
  ``slug`` are placed first, then the others are named in the order of
  ``(base slug, fingerprint, input index)``, so the names do not depend on the
  order the candidates were found in, except between candidates with the same
  fingerprint, which are duplicates and stage once. A name is the base slug
  when free, else the first of ``-b``, ``-c``, ..., ``-z``, then ``-2``,
  ``-3``, ... that is free (`variant_slug` in `machine/entrypoints.py`).
  Every slug already present among the existing entries, and every slug given
  out earlier in the batch, counts as taken.
* A candidate whose fingerprint equals an existing entry's is a **duplicate**:
  it is reported with the slug it duplicates and is not written.
* **No overwrite without a flag.** An auto-named candidate never targets a
  taken slug. A candidate that requests an explicit ``slug`` held by an
  existing entry is refused (``slug-taken``) unless ``overwrite=True``; one
  that requests a slug already given out in the same batch is refused
  whatever the flag says, since the flag replaces existing entries, not
  candidates of the batch. A file is written under a temporary name and
  linked into place, so a file that appeared between the report and the
  write is not clobbered (``file-exists``) and a failed write leaves no
  partial file behind.

**Certificate mode.** `certify_candidate` runs an exact-distance
certifier supplied by the caller (a SAT or tropical-distance solver, say)
under a time limit and feeds what it returns into the ledger:

* The certifier is a callable ``certifier(state, sector, time_limit=...)``
  returning a mapping with any of ``witness`` (a support), ``lower`` (an
  integer with a nonempty ``source``), and ``certificate`` (a sector
  lower-bound certificate in a format of `machine/certificates.py`). It is
  untrusted. A witness moves an upper endpoint only after `validate_witness`
  accepts it. A certificate moves a lower endpoint only after the prototype
  checker accepts it for this state; a bare ``lower`` moves it as an
  ``input lower bound`` with its source, exactly like any other supplied bound
  (`spec/JUDGMENT_LAYER.md` §2b). Either way the lower endpoint stays
  ``conditional``: the checker here is the Python prototype, and nothing this
  module returns carries ``certificate-checked`` (`spec/CLAIMS.md`).
* The time limit is passed to the certifier, which is expected to honor it,
  and is also enforced from outside: a call that has not returned when the
  limit expires is recorded as ``timeout`` and its eventual result is ignored.
  A timed-out sector leaves the ledger unchanged. The call runs in a daemon
  thread, which cannot be stopped from outside: a certifier that ignores its
  limit keeps running in the background, one thread per sector it overran.
* The **outcome** compares the updated interval with the candidate's claimed
  distance (by default the ledger's upper endpoint before certification).
  It is ``refuted`` when a validated witness lies below the claim (the claim
  was an inflated upper bound), and ``certified`` only when, in every sector
  with a logical, a certificate the checker accepted in this run reaches the
  claim. ``exact`` likewise needs the checked bounds to meet the upper
  endpoint. A sourced bare ``lower`` still raises the ledger's lower endpoint
  as a conditional input, but it never makes the outcome ``certified`` or
  ``exact``: the outcome is then ``open``, and the record's ``lower_basis``
  says the endpoint rests on an input. A certifier result that contradicts a
  validated witness or the carried interval is ``inconsistent`` and leaves
  the ledger unchanged. `stage_candidates` stages a refuted or inconsistent
  candidate under neither its claimed slug nor a variant: it is reported,
  not staged.
* **Where the result goes.** The exported entry carries witness-backed upper
  bounds only (`export_challenge_entry`), so a certified lower endpoint has no
  place in the written document. The updated ledger, with its conditions and
  witnesses, is returned: by `certify_candidate` directly, and by
  `stage_candidates` under each candidate's ``ledger`` in the report.
"""

import hashlib
import json
import os
import tempfile
import threading

from machine.certificates import (
    SECTOR_LOWER_BOUND_KIND,
    SECTOR_LOWER_BOUND_TREE_KIND,
    certificate_state_block,
    check_sector_lower_bound_certificate,
    check_sector_lower_bound_tree_certificate,
)
from machine.entrypoints import variant_slug
from machine.gf2 import in_span, rank
from machine.ingestion import ingest
from machine.intervals import DistanceLedger, Interval, validate_witness
from machine.planner import _exact_canonical_form
from machine.state import CodeState, Malformed, NoDerivation

SECTORS = ("X", "Z")

CERTIFICATION_OUTCOMES = ("certified", "refuted", "open", "inconsistent")


# ---------------------------------------------------------------------------
# Fingerprints and groups
# ---------------------------------------------------------------------------

def _state_supports(state):
    qubits = sorted(state.Q)
    index = {q: i for i, q in enumerate(qubits)}
    rows = {side: [tuple(sorted(index[q] for q in row.support))
                   for row in state.sector_rows(side)]
            for side in SECTORS}
    return len(qubits), rows


def fingerprint(item):
    """The fingerprint of a ``CodeState`` or a challenge-shaped document.

    A state is read through its displayed rows. A document is read through
    every row it lists, after checking that it ingests
    (`machine/ingestion.py`): the ingested state keeps the first independent
    rows in label order, so which redundant rows it drops depends on the
    labeling, and a fingerprint of it would not be invariant under qubit
    relabeling. Row order does not change the fingerprint; a redundant row
    does. See the module docstring for what an equal and an unequal
    fingerprint mean.
    """
    if isinstance(item, CodeState):
        n, rows = _state_supports(item)
    else:
        ingest(item)
        n = item["n"]
        rows = {side: [tuple(sorted(row)) for row in item["checks"][side]]
                for side in SECTORS}
    form = _exact_canonical_form(n, rows["X"], rows["Z"])
    blob = json.dumps({"n": n, "X": [list(r) for r in form[0]],
                       "Z": [list(r) for r in form[1]]},
                      separators=(",", ":"), sort_keys=True)
    return "sha256:" + hashlib.sha256(blob.encode("ascii")).hexdigest()


def _max_weight(checks):
    weights = [len(row) for side in SECTORS for row in checks.get(side, [])]
    return max(weights) if weights else 0


def _document_d(document):
    distance = document.get("distance")
    if isinstance(distance, dict):
        d = distance.get("d")
    else:
        d = document.get("d")
    if isinstance(d, bool) or not isinstance(d, int):
        return None
    return d


def _ledger_d(ledger):
    upper = ledger.full.upper
    if upper is None:
        raise Malformed("a staged candidate needs a finite distance upper "
                        "endpoint (a validated witness)")
    return upper


def _relabel(state):
    # The relabeling `export_challenge_entry` writes a document in.
    return {q: i for i, q in enumerate(state.Q)}


def _candidate_document(candidate):
    document = candidate.get("document")
    return document if isinstance(document, dict) else None


def _candidate_checks(candidate):
    document = _candidate_document(candidate)
    if document is not None and "checks" in document:
        return document["checks"]
    state = candidate["state"]
    return state.to_challenge_checks(_relabel(state))


def _masks(rows):
    out = []
    for row in rows:
        mask = 0
        for q in row:
            mask |= 1 << q
        out.append(mask)
    return out


def _same_row_space(left, right):
    if rank(left) != rank(right):
        return False
    return all(in_span(mask, right) for mask in left)


def _document_mismatch(state, d, document):
    """Why ``document`` does not describe ``state`` with distance ``d``, or
    ``None`` when it does."""
    try:
        if document.get("n") != state.n():
            return "document n %r is not the state's %d" % (
                document.get("n"), state.n())
        ingested = ingest(document)
    except (Malformed, NoDerivation, KeyError, TypeError, ValueError,
            AttributeError) as exc:
        return "document is not a CSS presentation: %s" % exc
    if ingested.k() != state.k():
        return "document k %d is not the state's %d" % (ingested.k(),
                                                         state.k())
    state_checks = state.to_challenge_checks(_relabel(state))
    for side in SECTORS:
        if not _same_row_space(_masks(document["checks"][side]),
                               _masks(state_checks[side])):
            return "document %s rows span another row space" % side
    reported = _document_d(document)
    if reported is not None and reported != d:
        return "document reports d = %d, the ledger's upper endpoint is %d" % (
            reported, d)
    return None


def _load_existing(existing):
    """Existing entries as ``[(slug, document)]``, from a directory or list.

    A list item is a document with a ``slug`` key, a ``(slug, document)``
    pair, or a path to a JSON file. Unreadable files are reported, not
    skipped silently.
    """
    entries = []
    unreadable = []
    if existing is None:
        return entries, unreadable
    if isinstance(existing, (str, os.PathLike)):
        directory = os.fspath(existing)
        if not os.path.isdir(directory):
            return entries, unreadable
        paths = sorted(os.path.join(directory, name)
                       for name in os.listdir(directory)
                       if name.endswith(".json"))
        existing = paths
    for item in existing:
        if isinstance(item, (str, os.PathLike)):
            path = os.fspath(item)
            slug = os.path.basename(path)[:-len(".json")] \
                if path.endswith(".json") else os.path.basename(path)
            try:
                with open(path) as handle:
                    document = json.load(handle)
            except (OSError, ValueError) as exc:
                unreadable.append({"slug": slug, "path": path,
                                   "error": str(exc)})
                continue
            entries.append((slug, document))
        elif isinstance(item, tuple) and len(item) == 2:
            entries.append((str(item[0]), item[1]))
        elif isinstance(item, dict) and isinstance(item.get("slug"), str):
            entries.append((item["slug"], item))
        else:
            raise Malformed("an existing entry needs a slug")
    return entries, unreadable


def _describe_existing(slug, document):
    record = {"slug": slug}
    try:
        record["fingerprint"] = fingerprint(document)
        record["n"] = int(document["n"])
        record["k"] = ingest(document).k()
        record["w"] = _max_weight(document["checks"])
    except (Malformed, NoDerivation, KeyError, TypeError, ValueError) as exc:
        record["error"] = "not a CSS presentation: %s" % exc
        return record
    record["d"] = _document_d(document)
    return record


def _describe_candidate(index, candidate):
    if not isinstance(candidate, dict) or not isinstance(
            candidate.get("state"), CodeState):
        raise Malformed("a candidate is a mapping with a CodeState 'state'")
    ledger = candidate.get("ledger")
    if not isinstance(ledger, DistanceLedger):
        raise Malformed("a candidate needs a DistanceLedger 'ledger'")
    state = candidate["state"]
    d = _ledger_d(ledger)
    if candidate.get("slug") is not None:
        if not isinstance(candidate["slug"], str) or not candidate["slug"] \
                or "/" in candidate["slug"] or "\\" in candidate["slug"] \
                or candidate["slug"].startswith("."):
            raise Malformed("an explicit slug must be a plain file stem")
    document = _candidate_document(candidate)
    mismatch = None if document is None else _document_mismatch(
        state, d, document)
    record = {
        "index": index,
        # Read the candidate the way an existing entry is read: through the
        # rows its document lists, when it has one that describes it.
        "fingerprint": fingerprint(
            document if document is not None and mismatch is None else state),
        "n": state.n(),
        "k": state.k(),
        "d": d,
        "w": _max_weight(_candidate_checks(candidate) if mismatch is None
                         else state.to_challenge_checks(_relabel(state))),
        "base_slug": "%d-%d-%d" % (state.n(), state.k(), d),
    }
    if candidate.get("slug") is not None:
        record["requested_slug"] = candidate["slug"]
    if mismatch is not None:
        record["mismatch"] = mismatch
    return record


def _validate_batch(candidates):
    """Describe every candidate, raising `Malformed` on the first bad one."""
    return [_describe_candidate(i, c) for i, c in enumerate(candidates)]


def _group_key(record):
    return (record["n"], record["k"], record["d"], record["w"])


def _group_json(key):
    return {"n": key[0], "k": key[1], "d": key[2], "w": key[3]}


def _plan(candidates, existing, overwrite):
    """Name every candidate. Pure: reads nothing and writes nothing."""
    entries, unreadable = existing
    existing_records = [_describe_existing(slug, doc) for slug, doc in entries]
    taken = {record["slug"] for record in existing_records}
    taken.update(item["slug"] for item in unreadable)
    by_fingerprint = {}
    for record in existing_records:
        if "fingerprint" in record:
            by_fingerprint.setdefault(record["fingerprint"], record["slug"])
    records = _validate_batch(candidates)
    # Explicit slugs are reserved before auto-naming, so whether one is
    # refused does not depend on how it sorts against the auto-named ones.
    order = sorted(records, key=lambda r: ("requested_slug" not in r,
                                           r["base_slug"], r["fingerprint"],
                                           r["index"]))
    batch_by_fingerprint = {}
    batch_slugs = set()
    for record in order:
        fp = record["fingerprint"]
        if "mismatch" in record:
            record["outcome"] = "refused"
            record["reason"] = "document-mismatch"
            continue
        if fp in by_fingerprint and not (
                overwrite and record.get("requested_slug") == by_fingerprint[fp]):
            record["outcome"] = "duplicate"
            record["duplicate_of"] = by_fingerprint[fp]
            continue
        if fp in batch_by_fingerprint:
            record["outcome"] = "duplicate"
            record["duplicate_of"] = batch_by_fingerprint[fp]
            continue
        requested = record.get("requested_slug")
        if requested is not None:
            if requested in batch_slugs or (requested in taken
                                            and not overwrite):
                record["outcome"] = "refused"
                record["reason"] = "slug-taken"
                continue
            slug = requested
            record["overwrites"] = requested in taken
        else:
            slug = variant_slug(record["base_slug"], existing=taken)
            record["overwrites"] = False
        record["slug"] = slug
        record["suffixed"] = slug != record["base_slug"]
        record["outcome"] = "staged"
        taken.add(slug)
        batch_slugs.add(slug)
        batch_by_fingerprint[fp] = slug
    return existing_records, unreadable, records


def _report(existing_records, unreadable, records):
    groups = {}

    def group(key):
        return groups.setdefault(key, {"fingerprints": set(),
                                       "existing_slugs": [],
                                       "candidate_slugs": []})

    for record in existing_records:
        if "error" in record or record.get("d") is None:
            continue
        entry = group(_group_key(record))
        entry["fingerprints"].add(record["fingerprint"])
        entry["existing_slugs"].append(record["slug"])
    for record in records:
        entry = group(_group_key(record))
        entry["fingerprints"].add(record["fingerprint"])
        if record.get("slug") is not None:
            entry["candidate_slugs"].append(record["slug"])
    group_list = []
    for key in sorted(groups):
        entry = groups[key]
        group_list.append(dict(_group_json(key), **{
            "distinct_fingerprints": len(entry["fingerprints"]),
            "fingerprints": sorted(entry["fingerprints"]),
            "existing_slugs": sorted(entry["existing_slugs"]),
            "candidate_slugs": sorted(entry["candidate_slugs"]),
        }))
    colliding = sorted(
        {r["base_slug"] for r in records
         if r.get("suffixed") or r.get("outcome") == "duplicate"
         or r.get("reason") == "slug-taken"}
        | {r["requested_slug"] for r in records
           if r.get("reason") == "slug-taken" or r.get("overwrites")})
    candidates = []
    for record in sorted(records, key=lambda r: r["index"]):
        out = {key: record[key] for key in (
            "index", "fingerprint", "n", "k", "d", "w", "base_slug",
            "outcome") if key in record}
        for key in ("slug", "requested_slug", "suffixed", "overwrites",
                    "duplicate_of", "reason", "mismatch", "certification",
                    "ledger"):
            if key in record:
                out[key] = record[key]
        candidates.append(out)
    return {
        "groups": group_list,
        "distinct_fingerprints": len(
            {r["fingerprint"] for r in existing_records if "fingerprint" in r}
            | {r["fingerprint"] for r in records}),
        "colliding_slugs": colliding,
        "candidates": candidates,
        "existing": [r for r in existing_records],
        "unreadable": list(unreadable),
    }


def staging_report(candidates, existing=None, *, overwrite=False):
    """Report collisions and the names `stage_candidates` would give.

    ``candidates`` is a list of mappings with ``state`` (a `CodeState`),
    ``ledger`` (its `DistanceLedger`), and optionally ``slug`` (an explicit
    name) and ``document`` (the exported entry). ``existing`` is a directory
    of ``<slug>.json`` entries or a list (see `_load_existing`). Reads
    ``existing`` and writes nothing.
    """
    loaded = _load_existing(existing)
    return _report(*_plan(list(candidates), loaded, overwrite))


# ---------------------------------------------------------------------------
# Certificate mode
# ---------------------------------------------------------------------------

def _run_with_limit(certifier, state, sector, time_limit):
    """Call the certifier, abandoning it when ``time_limit`` expires."""
    if time_limit is None:
        return "returned", certifier(state, sector, time_limit=None)
    box = {}

    def target():
        try:
            box["value"] = certifier(state, sector, time_limit=time_limit)
        except Exception as exc:  # noqa: BLE001 - reported, not raised
            box["error"] = exc

    worker = threading.Thread(target=target, daemon=True)
    worker.start()
    worker.join(time_limit)
    if worker.is_alive():
        return "timeout", None
    if "error" in box:
        raise box["error"]
    return "returned", box.get("value")


def _check_certificate(state, sector, certificate):
    if not isinstance(certificate, dict):
        raise NoDerivation("the certificate is not a mapping")
    if certificate.get("sector") != sector:
        raise NoDerivation("the certificate is for another sector")
    if certificate.get("state") != certificate_state_block(state):
        raise NoDerivation("the certificate speaks about another state")
    kind = certificate.get("kind")
    if kind == SECTOR_LOWER_BOUND_KIND:
        accepted, failures = check_sector_lower_bound_certificate(certificate)
    elif kind == SECTOR_LOWER_BOUND_TREE_KIND:
        accepted, failures = check_sector_lower_bound_tree_certificate(
            certificate)
    else:
        raise NoDerivation("unknown certificate kind %r" % (kind,))
    if not accepted:
        raise NoDerivation("the certificate is rejected: %s"
                           % "; ".join(str(f) for f in failures[:3]))
    return certificate["bound"]


def _sector_evidence(state, sector, result):
    """Validate one sector's certifier result. Raises `NoDerivation`."""
    if result is None:
        return {}
    if not isinstance(result, dict):
        raise NoDerivation("a certifier result is a mapping")
    evidence = {}
    source = result.get("source")
    if result.get("witness") is not None:
        support = tuple(sorted(result["witness"]))
        validate_witness(state, sector, support, len(support))
        evidence["witness"] = list(support)
    if result.get("certificate") is not None:
        evidence["lower"] = _check_certificate(state, sector,
                                               result["certificate"])
        evidence["lower_cell"] = "checked lower-bound certificate"
    elif result.get("lower") is not None:
        lower = result["lower"]
        if isinstance(lower, bool) or not isinstance(lower, int) or lower < 0:
            raise NoDerivation("a certified lower bound is a nonnegative "
                               "integer")
        if not isinstance(source, str) or not source.strip():
            raise NoDerivation("a certified lower bound needs a source")
        evidence["lower"] = lower
        evidence["lower_cell"] = "input lower bound"
    if evidence:
        if not isinstance(source, str) or not source.strip():
            source = "certifier"
        evidence["source"] = source
    return evidence


def _apply_evidence(state, ledger, evidence):
    """The ledger with the evidence applied. Raises `NoDerivation` when the
    evidence contradicts the carried interval or a validated witness."""
    updated = ledger.copy()
    sector = dict(updated.sector)
    for side in SECTORS:
        item = evidence.get(side) or {}
        carried = sector[side]
        lower, upper = carried.lower, carried.upper
        if lower is None:
            # k = 0: the vacuous interval [+inf, +inf]; nothing to certify.
            continue
        if "witness" in item:
            updated.record_witness(state, side, item["witness"],
                                   source=item["source"])
            upper = len(item["witness"]) if upper is None \
                else min(upper, len(item["witness"]))
        if "lower" in item:
            lower = max(lower, item["lower"])
            updated.conditions.append({"cell": item["lower_cell"],
                                       "property": side,
                                       "source": item["source"]})
        if upper is not None and lower > upper:
            raise NoDerivation(
                "certified %s lower bound %d exceeds the validated upper "
                "endpoint %d" % (side, lower, upper))
        sector[side] = Interval(lower, upper)
    lowers = [sector[s].lower for s in SECTORS if sector[s].lower is not None]
    uppers = [sector[s].upper for s in SECTORS if sector[s].upper is not None]
    full_lower = ledger.full.lower
    if full_lower is not None and lowers:
        full_lower = max(full_lower, min(lowers))
    full_upper = ledger.full.upper
    for value in uppers:
        full_upper = value if full_upper is None else min(full_upper, value)
    if full_lower is not None and full_upper is not None \
            and full_lower > full_upper:
        raise NoDerivation("certified full-distance lower bound %d exceeds "
                           "the upper endpoint %d" % (full_lower, full_upper))
    updated.sector = sector
    updated.full = Interval(full_lower, full_upper)
    return updated


def _intervals(ledger):
    as_json = ledger.as_json()
    return {key: as_json[key] for key in ("d", "d_X", "d_Z")}


def certify_candidate(state, ledger, certifier, *, time_limit=60.0,
                      claimed=None, sectors=SECTORS):
    """Run ``certifier`` on each sector and update the ledger.

    Returns ``(ledger, record)``. ``record`` has ``outcome`` (one of
    `CERTIFICATION_OUTCOMES`), ``claimed``, the interval ``before`` and
    ``after`` (``after`` is the returned ledger's), and per sector the
    ``status`` (``returned``, ``timeout``, ``error``, or ``skipped``) and the
    evidence accepted. The input ledger is never mutated; on ``inconsistent``
    the returned ledger is a copy of it.
    """
    if not isinstance(state, CodeState):
        raise Malformed("certification needs a CodeState")
    if not isinstance(ledger, DistanceLedger):
        raise Malformed("certification needs a DistanceLedger")
    if not callable(certifier):
        raise Malformed("certificate mode needs a certifier callable")
    if time_limit is not None and (isinstance(time_limit, bool)
                                   or not isinstance(time_limit, (int, float))
                                   or time_limit <= 0):
        raise Malformed("time_limit must be a positive number of seconds or "
                        "None")
    if claimed is None:
        claimed = ledger.full.upper
    if claimed is not None and (isinstance(claimed, bool)
                                or not isinstance(claimed, int) or claimed < 1):
        raise Malformed("claimed distance must be a positive integer")
    sectors = tuple(sectors)
    if not sectors or any(s not in SECTORS for s in sectors):
        raise Malformed("sectors must be drawn from X and Z")
    record = {"claimed": claimed, "time_limit": time_limit,
              "before": _intervals(ledger), "sectors": {}}
    evidence = {}
    errors = []
    for side in sectors:
        entry = {}
        if ledger.sector[side].lower is None:
            entry["status"] = "skipped"
            record["sectors"][side] = entry
            continue
        try:
            status, result = _run_with_limit(certifier, state, side, time_limit)
        except Exception as exc:  # noqa: BLE001 - a failed certifier is data
            entry["status"] = "error"
            entry["error"] = repr(exc)
            record["sectors"][side] = entry
            continue
        entry["status"] = status
        if status == "returned":
            try:
                evidence[side] = _sector_evidence(state, side, result)
            except NoDerivation as exc:
                errors.append("%s: %s" % (side, exc))
                entry["rejected"] = str(exc)
            else:
                entry.update({k: v for k, v in evidence[side].items()})
        record["sectors"][side] = entry
    if errors:
        record["outcome"] = "inconsistent"
        record["reason"] = "; ".join(errors)
        record["after"] = record["before"]
        return ledger.copy(), record
    try:
        updated = _apply_evidence(state, ledger, evidence)
    except NoDerivation as exc:
        record["outcome"] = "inconsistent"
        record["reason"] = str(exc)
        record["after"] = record["before"]
        return ledger.copy(), record
    record["after"] = _intervals(updated)
    full = updated.full
    # Only a certificate the checker accepted in this run backs a certified
    # or exact outcome; a bare `lower` moves the endpoint as an input and
    # nothing more (a review finding).
    live = [side for side in SECTORS if updated.sector[side].lower is not None]
    checked = {side: evidence[side]["lower"] for side in live
               if evidence.get(side, {}).get("lower_cell")
               == "checked lower-bound certificate"}
    checked_floor = (min(checked[side] for side in live)
                     if live and len(checked) == len(live) else None)
    inputs = any(evidence.get(side, {}).get("lower_cell")
                 == "input lower bound" for side in live)
    record["lower_basis"] = ("checked certificate" if checked_floor is not None
                             else "input" if inputs else "carried")
    if claimed is not None and full.upper is not None and full.upper < claimed:
        record["outcome"] = "refuted"
    elif claimed is not None and checked_floor is not None \
            and checked_floor >= claimed:
        record["outcome"] = "certified"
    else:
        record["outcome"] = "open"
    record["exact"] = (checked_floor is not None and full.upper is not None
                       and checked_floor >= full.upper)
    record["ledger"] = updated.as_json()
    return updated, record


# ---------------------------------------------------------------------------
# Staging
# ---------------------------------------------------------------------------

def _write(path, document, overwrite):
    """Write ``document`` to ``path`` whole or not at all.

    The JSON goes to a temporary file in the same directory first, so a
    serialization error leaves nothing under ``path``. It is then moved into
    place: with ``overwrite`` by `os.replace`, otherwise by `os.link`, which
    refuses (`FileExistsError`) when ``path`` already exists.
    """
    directory = os.path.dirname(path) or "."
    handle = tempfile.NamedTemporaryFile(
        "w", dir=directory, prefix=".staging-", suffix=".tmp", delete=False)
    try:
        with handle:
            json.dump(document, handle, indent=2)
            handle.write("\n")
        if overwrite:
            os.replace(handle.name, path)
        else:
            os.link(handle.name, path)
    finally:
        if os.path.exists(handle.name):
            os.unlink(handle.name)


def stage_candidates(candidates, staging_dir=None, existing=None, *,
                     overwrite=False, certifier=None, time_limit=60.0):
    """Certify (optionally), name, and write candidates; return the report.

    ``existing`` defaults to ``staging_dir`` itself, so a second run against
    the same directory sees what the first one wrote. When ``certifier`` is
    given, every candidate is certified first (`certify_candidate`), its
    ledger is replaced by the updated one, and refuted or inconsistent
    candidates are reported under ``outcome`` with their ``certification``
    record and are not staged. Each certified candidate's report entry
    carries the updated ledger under ``ledger`` (`DistanceLedger.as_json`),
    since the exported document has no place for a lower endpoint. A staged
    candidate's ``document`` is written to ``<staging_dir>/<slug>.json``; with
    no ``staging_dir`` nothing is written and the report is the plan. A
    candidate with no ``document`` is planned but not written
    (``written: false``). Every candidate is validated before any certifier
    runs, so a malformed batch fails before it spends certifier time.
    """
    candidates = [dict(c) if isinstance(c, dict) else c for c in candidates]
    _validate_batch(candidates)
    certifications = {}
    if certifier is not None:
        kept = []
        for index, candidate in enumerate(candidates):
            ledger, record = certify_candidate(
                candidate.get("state"), candidate.get("ledger"), certifier,
                time_limit=time_limit, claimed=candidate.get("claimed"))
            certifications[index] = record
            if record["outcome"] in ("refuted", "inconsistent"):
                continue
            candidate["ledger"] = ledger
            kept.append((index, candidate))
    else:
        kept = list(enumerate(candidates))
    if existing is None:
        existing = staging_dir
    loaded = _load_existing(existing)
    existing_records, unreadable, records = _plan(
        [c for _, c in kept], loaded, overwrite)
    for record, (index, _) in zip(records, kept):
        record["index"] = index
    for record in records:
        if record["index"] in certifications:
            certification = dict(certifications[record["index"]])
            record["ledger"] = certification.pop("ledger")
            record["certification"] = certification
    for index, record in certifications.items():
        if record["outcome"] in ("refuted", "inconsistent"):
            state = candidates[index]["state"]
            claimed = record["claimed"]
            certification = dict(record)
            ledger_json = certification.pop("ledger", None)
            entry = {
                "index": index,
                "fingerprint": fingerprint(state),
                "n": state.n(), "k": state.k(),
                "d": claimed,
                "w": _max_weight(state.to_challenge_checks(_relabel(state))),
                "base_slug": (None if claimed is None else
                              "%d-%d-%d" % (state.n(), state.k(), claimed)),
                "outcome": record["outcome"],
                "certification": certification,
            }
            if ledger_json is not None:
                entry["ledger"] = ledger_json
            records.append(entry)
    report = _report(existing_records, unreadable,
                     [r for r in records if r["outcome"] not in
                      ("refuted", "inconsistent")])
    report["candidates"] = sorted(
        report["candidates"]
        + [{key: r[key] for key in ("index", "fingerprint", "n", "k", "d",
                                    "w", "base_slug", "outcome",
                                    "certification", "ledger") if key in r}
           for r in records if r["outcome"] in ("refuted", "inconsistent")],
        key=lambda r: r["index"])
    by_index = {i: c for i, c in kept}
    for out in report["candidates"]:
        out["written"] = False
        if out["outcome"] != "staged" or staging_dir is None:
            continue
        document = by_index[out["index"]].get("document")
        if not isinstance(document, dict):
            continue
        os.makedirs(staging_dir, exist_ok=True)
        path = os.path.join(staging_dir, out["slug"] + ".json")
        try:
            _write(path, document, overwrite)
        except FileExistsError:
            out["outcome"] = "refused"
            out["reason"] = "file-exists"
            continue
        out["written"] = True
        out["path"] = path
    return report


__all__ = [
    "CERTIFICATION_OUTCOMES",
    "certify_candidate",
    "fingerprint",
    "stage_candidates",
    "staging_report",
]
