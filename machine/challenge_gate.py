"""Check a candidate against the qldpc-challenge verifier.

`challenge_gate_verifier(root)` returns a verifier for
`machine.frontier_search.FrontierSearch` (and for `planner.plan`'s
``verifier`` hook) that writes a candidate as a challenge entry, runs the
challenge's own ``verify/qldpc_verify.py`` on it, and reads the report. A
CSS candidate passes when every structural check passes, the submitted
witnesses earn the claimed distance in both sectors, and the verifier's
randomized information-set search finds no lighter logical. That is the
standard the board applies to the ``upper_bound`` tier, which most of its
entries carry; it is not a proof of the exact distance.

The answer is a dict: ``d`` (the earned distance on a pass, the weight of a
lighter logical the verifier found, or ``None``), ``passes``, ``tier``
(the earned tier, such as ``upper_bound``), and ``failed`` (the names of
the checks that failed). Search control only: the answer is recorded
beside a candidate and never written into a ledger.
"""

import json
import os
import re
import subprocess
import sys
import tempfile

_REFUTED = re.compile(r"found weight-(\d+) logical")


def candidate_document(state, ledger, *, name=None, construction="code-calculus frontier search",
                       date="1970-01-01", authors=("@code-calculus",)):
    """A challenge entry for ``state`` with the witnesses ``ledger`` carries.

    The document is for running the verifier locally, not for submission:
    its authors and date are placeholders.

    Qubits are relabeled ``0..n-1`` in the order of ``state.Q``.  The
    claimed distance in each sector is the lightest witness the ledger
    holds; a sector without one raises ``ValueError``, since the verifier
    accepts no claim without a witness.
    """
    relabel = {q: index for index, q in enumerate(state.Q)}
    distance = {}
    for side in ("X", "Z"):
        witnesses = [w for w in ledger.witnesses.get(side, ()) if w.get("support")]
        if not witnesses:
            raise ValueError("no %s witness to submit" % side)
        best = min(witnesses, key=lambda w: len(w["support"]))
        support = sorted(relabel[q] for q in best["support"])
        distance[side] = {"value": len(support), "confidence": "upper_bound",
                          "witness": support}
    distance = {"d": min(distance["X"]["value"], distance["Z"]["value"]), **distance}
    n, k = state.n(), state.k()
    return {
        "schema_version": "0.2",
        "name": name or "[[%d,%d,%d]] code-calculus candidate" % (n, k, distance["d"]),
        "code_type": "CSS",
        "n": n,
        "k": k,
        "checks": state.to_challenge_checks(relabel),
        "distance": distance,
        "provenance": {"authors": list(authors), "origin": "submission",
                       "construction": construction, "date": date},
    }


_LIMIT_NAMES = ("BASE_MAX_N", "MAX_N", "EXT_MAX_CHECK_WEIGHT", "EXT_MAX_D",
                "MAX_CHECK_WEIGHT")


def board_limits_from_checkout(challenge_root):
    """The blocklength and weight limits a checkout's verifier enforces.

    Reads the module-level constants of ``verify/qldpc_verify.py``, so a
    search that also runs that verifier applies the same limits.  Raises
    ``ValueError`` if a constant is missing.
    """
    path = os.path.join(str(challenge_root), "verify", "qldpc_verify.py")
    with open(path) as fh:
        text = fh.read()
    limits = {}
    for name in _LIMIT_NAMES:
        match = re.search(r"^%s\s*=\s*([0-9_]+)\s*$" % name, text, re.M)
        if match is None:
            raise ValueError("%s not found in %s" % (name, path))
        limits[name] = int(match.group(1).replace("_", ""))
    return limits


def read_gate_report(report):
    """The verifier answer read from a ``qldpc_verify.py`` JSON report."""
    checks = {c["check"]: c for c in report.get("checks", [])}
    failed = sorted(name for name, c in checks.items() if not c.get("ok"))
    earned = (report.get("earned_distance") or {}).get("d") or {}
    refuted = None
    refute = checks.get("distance_not_refuted")
    if refute is not None and not refute.get("ok"):
        match = _REFUTED.search(refute.get("detail", ""))
        refuted = int(match.group(1)) if match else None
    passes = bool(report.get("ok")) and not failed
    d = earned.get("value") if passes else refuted
    return {"d": d, "passes": passes, "tier": earned.get("tier") if passes else None,
            "failed": failed}


def challenge_gate_verifier(challenge_root, *, timeout=900, python=None):
    """A verifier that runs ``<challenge_root>/verify/qldpc_verify.py``.

    The verifier takes ``(state, ledger)`` and returns the dict of
    `read_gate_report`; it returns ``None`` when the candidate cannot be
    written (a sector without a witness) or the verifier does not answer.
    """
    script = os.path.join(str(challenge_root), "verify", "qldpc_verify.py")
    if not os.path.isfile(script):
        raise FileNotFoundError("no qldpc_verify.py under %s" % challenge_root)
    interpreter = python or sys.executable

    def verify(state, ledger):
        try:
            document = candidate_document(state, ledger)
        except ValueError:
            return None
        with tempfile.TemporaryDirectory(prefix="cc-gate-") as directory:
            path = os.path.join(directory, "candidate.json")
            with open(path, "w") as fh:
                json.dump(document, fh)
            try:
                done = subprocess.run([interpreter, script, path], capture_output=True,
                                      text=True, timeout=timeout)
            except (OSError, subprocess.TimeoutExpired):
                return None
        try:
            report = json.loads(done.stdout)
        except ValueError:
            return None
        return read_gate_report(report)

    verify.takes_ledger = True
    return verify
