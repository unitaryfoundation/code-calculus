"""Optional ``qldpc-challenge`` verifier adapter for ``n > ORACLE_N_CEILING``.

Provides a lightweight challenge-format ``doc`` wrapper around
``heuristic_distance.estimate`` (and optional ``sat_certify.certify`` when
``pycryptosat`` is available) matching the ``discovery_step`` verifier
contract::

    {"passes": bool | None, "distance": int | None,
     "witnesses": {"X": [...], "Z": [...]} | None, "source": str}

The board modules are read through their own contract (``verify/`` in
qldpc-challenge):

* both read a claimed distance from ``doc["distance"]["d"]``. The adapter
  claims ``target`` when one is given, and otherwise ``n`` for the heuristic
  (a vacuous claim: only the lightest logical found is read) and the
  heuristic's distance for SAT;
* ``heuristic_distance.estimate`` reports ``d_heuristic`` and, per side,
  ``sides[side]["witness"]`` (column indices);
* ``sat_certify.certify`` reports, per side, ``sides[side]["status"]``
  (``UNSAT``: no logical lighter than the claim; ``SAT``: one exists, with
  its ``witness``; ``TIMEOUT``: nothing) and ``d_exact``.

Boundary: this module lives under ``machine/experiments/`` (not
``CONSUMER_MODULES``). Any heuristic estimate or witness it returns is
never trusted as a lower bound by ``discovery_step``; only witnesses
validated by ``validate_witness`` move an upper endpoint.
"""

from __future__ import annotations

import importlib
from typing import Any, Callable, Mapping, Optional

from machine.state import CodeState


def state_to_challenge_doc(state: CodeState, claimed: Optional[int] = None) -> dict:
    """Convert ``state`` into a minimal ``qldpc-challenge`` document.

    With ``claimed``, the document carries ``distance.d``, which both board
    verifiers read as the claim they test.
    """
    qs = list(state.Q)
    relabel = {q: idx for idx, q in enumerate(qs)}
    doc = {
        "n": state.n(),
        "k": state.k(),
        "checks": state.to_challenge_checks(relabel=relabel),
    }
    if claimed is not None:
        doc["distance"] = {"d": int(claimed)}
    return doc


def _load_optional(module_name: str):
    try:
        return importlib.import_module(module_name)
    except ImportError:
        return None


def _is_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _side_witnesses(report: Any, qs: list) -> dict:
    """``{side: [labels]}`` from a board report's ``sides[side]["witness"]``."""
    out: dict = {}
    if not isinstance(report, Mapping):
        return out
    sides = report.get("sides") or {}
    for side in ("X", "Z"):
        block = sides.get(side)
        if isinstance(block, Mapping) and block.get("witness") is not None:
            out[side] = [qs[i] for i in block["witness"]]
    return out


def make_challenge_verifier(
    *,
    target: Optional[int] = None,
    use_sat_certify: bool = False,
    heuristic_module: Any = None,
    sat_module: Any = None,
    heuristic_kwargs: Optional[Mapping[str, Any]] = None,
    sat_kwargs: Optional[Mapping[str, Any]] = None,
) -> Callable[[CodeState], dict]:
    """Return a ``discovery_step``-compatible verifier for larger ``n``.

    Uses ``heuristic_distance.estimate(doc, ...)`` when available and
    optionally ``sat_certify.certify(doc, ...)`` when ``use_sat_certify=True``
    and both ``sat_certify`` and ``pycryptosat`` are importable. When neither
    is installed, returns an uninformative ``passes=None, distance=None``
    record so callers can pre-screen without crashing.

    ``distance`` is the weight of the lightest logical found, an upper bound,
    unless SAT certified that no lighter logical exists. ``passes`` answers
    "is the distance at least ``target``": ``False`` when a logical lighter
    than ``target`` was found, ``True`` only when SAT proved there is none,
    ``None`` otherwise (and always ``None`` without a target).
    """
    h_mod = heuristic_module if heuristic_module is not None else _load_optional("heuristic_distance")
    s_mod = sat_module
    if s_mod is None and use_sat_certify:
        # The board's certifier needs both SAT packages (pycryptosat for the
        # XOR encoding, python-sat's `pysat.card` for the cardinality one).
        if (_load_optional("pycryptosat") is not None
                and _load_optional("pysat.card") is not None):
            s_mod = _load_optional("sat_certify")

    h_kw = dict(heuristic_kwargs or {})
    s_kw = dict(sat_kwargs or {})

    def _verifier(state: CodeState) -> dict:
        qs = list(state.Q)
        witnesses: dict[str, list] = {}
        distance: Optional[int] = None
        passes: Optional[bool] = None
        sources: list[str] = []

        def _record(found: Mapping[str, list]) -> None:
            nonlocal distance
            for side, labels in found.items():
                current = witnesses.get(side)
                if current is None or len(labels) < len(current):
                    witnesses[side] = labels
                if distance is None or len(labels) < distance:
                    distance = len(labels)

        if h_mod is not None and hasattr(h_mod, "estimate"):
            claim = target if target is not None else state.n()
            try:
                est = h_mod.estimate(state_to_challenge_doc(state, claim), **h_kw)
            except Exception as exc:  # noqa: BLE001 - an untrusted tool
                # The verifier is "graceful": one failing candidate must not
                # take a whole discovery step down. Record it, decide nothing.
                est = None
                sources.append("heuristic_distance.estimate:error:%s"
                               % type(exc).__name__)
            else:
                sources.append("heuristic_distance.estimate")
            _record(_side_witnesses(est, qs))
            if isinstance(est, Mapping) and _is_int(est.get("d_heuristic")):
                if distance is None or est["d_heuristic"] < distance:
                    # The accelerator can report a weight with no witness;
                    # it still bounds the distance from above.
                    distance = est["d_heuristic"]

        refuted = (target is not None and distance is not None
                   and distance < target)
        if s_mod is not None and hasattr(s_mod, "certify") and not refuted:
            # Once a logical lighter than the target is found, the verdict is
            # already False; SAT at the target could only spend its budget.
            claim = target if target is not None else distance
            if claim is not None and claim >= 1:
                try:
                    cert = s_mod.certify(state_to_challenge_doc(state, claim),
                                         **s_kw)
                except Exception as exc:  # noqa: BLE001 - as above; e.g. a
                    # pairing set that does not span the logical classes
                    # (ValueError) or a missing SAT package (ImportError).
                    sources.append("sat_certify.certify:error:%s"
                                   % type(exc).__name__)
                    cert = None
                else:
                    sources.append("sat_certify.certify")
                _record(_side_witnesses(cert, qs))
                statuses = [block.get("status") for block in
                            ((cert or {}).get("sides") or {}).values()
                            if isinstance(block, Mapping)]
                if "SAT" in statuses:
                    if target is not None:
                        passes = False
                elif isinstance(cert, Mapping) and cert.get("d_exact") is True:
                    if target is not None:
                        passes = True
                    if distance is not None and distance == claim:
                        # A logical of weight `claim` was found and none
                        # lighter exists: the distance is exact.
                        sources.append("exact")

        if passes is None and target is not None and distance is not None and distance < target:
            passes = False

        return {
            "passes": passes,
            "distance": distance,
            "witnesses": witnesses or None,
            "source": "+".join(sources) if sources else "challenge-verifier-unavailable",
        }

    return _verifier
