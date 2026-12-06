"""Frontier search: several candidate sources, a kept set of states, and a
budget that follows observed yield.

`run_campaign` descends greedily from one parent through unary moves. The
default moves mostly remove a qubit or a check, so from a code that is
already good each one trades distance for qubits or logicals: once the
board's entries are local optima under those moves, the campaign finds
nothing. This search differs in three ways:

1. Candidates come from several sources (`machine.discovery_sources`):
   unary moves, binary constructors on a factor library, and sampled
   two-block codes.
2. It keeps the best ``beam`` states seen, not one, and the unary source
   works on them, so a sampled code can be refined by unary moves.
3. Each round picks a source by UCB1, the upper-confidence-bound rule of
   Auer, Cesa-Bianchi and Fischer (2002), applied to each source's yield:
   the share of its evaluated candidates that were promising. A source
   that yields nothing for ``patience`` rounds in a row, proposes no
   candidate in a round, or reports itself exhausted is stopped; the
   report names which (``stop_reason``) and, for a source with a
   ``diagnostics()`` method, why its parents yielded what they did.
   With ``allocation=`` (`machine.yield_allocation.YieldAllocation`), the
   round's source and the order of the beam parents it is fed follow a
   bandit over ``(source, move, parent family)`` arms rewarded by measured
   gate passes that strictly advance the board snapshot; it never changes
   an evaluated candidate.

Every candidate is screened (the board's size and weight limits, board
connectivity, duplicates) and searched
for witnesses (`planner.tighten_ledger_with_search` with the information-set
stage), so ``d_upper`` is an upper bound, never a lower one.  A candidate
that looks promising is searched again, much harder (``confirm``), before it
counts and before any verifier sees it. A candidate is
**promising** when its point ``(n, k, d_upper, w)`` is not dominated on the
board and its ``(n, k, d_upper)`` is not already there. That is a
prediction used to order and keep candidates: the true distance may be
lower. A candidate that one of the search's own earlier finds dominates
is ``superseded``. When a later find dominates an earlier one, the earlier
one is removed, so the report lists only the frontier of what was found. ``min_distance`` (default 2)
leaves out the distance-1 codes that crowd the board. With a ``verifier`` (as in `run_campaign`) a promising candidate is
checked, and one whose verified distance falls back below the board is
recorded as ``refuted``; `machine.challenge_gate.challenge_gate_verifier`
runs the challenge's own verifier, and a candidate it rejects for another
reason is ``rejected``. Search control only: no ledger lower endpoint is
raised and no obligation is discharged.
"""

import hashlib
import json
import math
import random
import time

from machine.board import point_dominated
from machine.connectivity import board_connected
from machine.intervals import NoDerivation
from machine.state import Malformed

# The board's blocklength contract (``admissible`` in the qldpc-challenge
# verifier, verify/qldpc_verify.py): any code up to BASE_MAX_N qubits, and up
# to MAX_N only with checks of weight at most EXT_MAX_CHECK_WEIGHT and a
# distance of at most EXT_MAX_D; no check heavier than MAX_CHECK_WEIGHT.
BOARD_LIMITS = {"BASE_MAX_N": 700, "MAX_N": 1000, "EXT_MAX_CHECK_WEIGHT": 8,
                "EXT_MAX_D": 40, "MAX_CHECK_WEIGHT": 32}


def board_admissible(n, w, d=None, limits=BOARD_LIMITS):
    """Whether the board could accept a code with these parameters.

    ``d`` may be ``None`` before a distance is known; then only ``n`` and
    ``w`` are checked.  `FrontierSearch` screens with ``d = None``, so the
    ``d <= EXT_MAX_D`` rule above ``BASE_MAX_N`` qubits is left to the
    challenge's verifier when one is given.
    """
    if w > limits["MAX_CHECK_WEIGHT"]:
        return False
    if n <= limits["BASE_MAX_N"]:
        return True
    return (n <= limits["MAX_N"] and w <= limits["EXT_MAX_CHECK_WEIGHT"]
            and (d is None or d <= limits["EXT_MAX_D"]))


DEFAULT_SEARCH = {"budget": 256, "max_weight": 2, "information_set_trials": 32}
"""Witness search per candidate: a short enumeration, then information-set
sampling (`planner.bounded_support_search`)."""

DEFAULT_CONFIRM = {"budget": 1, "max_weight": 1, "information_set_trials": 2000,
                   "information_set_seed": 1}
"""A second, heavier witness search for a candidate that looks promising.

The first search uses 32 trials, which can miss the lightest logicals of a
code of a few hundred qubits: on a sampled [[396, 4, 30]] two-block code
the first search and the challenge verifier's own randomized search both
stopped at 30, and 2,000 trials found weight 26, which the board dominates."""


def state_fingerprint(state):
    """A digest of the rows up to row order (not up to qubit relabeling)."""
    rows = sorted((row.sector, tuple(sorted(row.support))) for row in state.rows)
    blob = json.dumps([sorted(state.Q), rows]).encode()
    return hashlib.sha256(blob).hexdigest()


def merit(point):
    """``k d^2 / n``, the usual figure of merit; 0 when ``d`` is unknown."""
    n, k, d, _ = point
    return 0.0 if not d or not n else k * d * d / n


def _new_stats():
    return {"rounds": 0, "proposed": 0, "disconnected": 0, "duplicate": 0,
            "refused": 0, "inadmissible": 0,
            "evaluated": 0, "unmeasured": 0, "below_min_distance": 0, "dominated": 0,
            "occupied": 0, "superseded": 0, "lowered_on_confirm": 0,
            "refuted_on_confirm": 0, "rejected": 0, "promising": 0,
            "verified": 0, "refuted": 0, "seconds": 0.0, "stopped": False,
            "stop_reason": None, "dry_rounds": 0}


class FrontierSearch:
    """A frontier search over ``sources`` against a board snapshot.

    ``board_entries`` is a list of ``(n, k, d, w)`` points; ``parents`` seed
    the kept states (each a dict with ``state`` and ``ledger``).  `run` does
    ``rounds`` rounds and returns `report`; the counters, kept states and
    finds stay on the object between calls.
    """

    def __init__(self, board_entries, sources, *, parents=(), beam=8,
                 search=None, confirm=None, verifier=None, patience=4,
                 exploration=1.0, min_distance=2, board_limits=None, seed=0,
                 allocation=None):
        if not board_entries:
            raise Malformed("frontier search needs a board snapshot")
        if not sources:
            raise Malformed("frontier search needs at least one source")
        names = [source.name for source in sources]
        if len(set(names)) != len(names):
            raise Malformed("source names must be distinct")
        self.board = list(board_entries)
        self.occupied = {entry[:3] for entry in self.board}
        self.sources = {source.name: source for source in sources}
        self.beam_size = beam
        self.search = dict(DEFAULT_SEARCH if search is None else search)
        self.confirm = None if confirm is False else dict(
            DEFAULT_CONFIRM if confirm is None else confirm)
        self.verifier = verifier
        self.patience = patience
        self.min_distance = min_distance
        self.board_limits = dict(BOARD_LIMITS if board_limits is None else board_limits)
        self.exploration = exploration
        self.rng = random.Random(seed)
        # Search control only: orders sources and beam parents, never edits
        # a candidate. ``None`` keeps the per-source UCB1 rule below.
        self.allocation = allocation
        self.stats = {name: _new_stats() for name in self.sources}
        self.seen = set()
        self.found = []
        self.beam = []
        for index, parent in enumerate(parents):
            entry = dict(parent)
            entry.setdefault("label", "parent-%d" % index)
            entry.setdefault("point", self._point(entry["state"], entry["ledger"]))
            self.beam.append(entry)
            self.seen.add(state_fingerprint(entry["state"]))

    # -- evaluation ---------------------------------------------------------

    @staticmethod
    def _point(state, ledger):
        return (state.n(), state.k(), ledger.full.upper, state.w())

    def evaluate(self, candidate):
        """Screen and search one candidate; returns its status."""
        from machine.planner import tighten_ledger_with_search
        stats = self.stats[candidate["source"]]
        state = candidate["state"]
        if not board_admissible(state.n(), state.w(), limits=self.board_limits):
            stats["inadmissible"] += 1
            return "inadmissible"
        if not board_connected(state):
            stats["disconnected"] += 1
            return "disconnected"
        digest = state_fingerprint(state)
        if digest in self.seen:
            stats["duplicate"] += 1
            return "duplicate"
        self.seen.add(digest)
        try:
            ledger, record = tighten_ledger_with_search(state, candidate["ledger"],
                                                        **self.search)
        except (NoDerivation, Malformed):
            stats["refused"] += 1
            return "refused"
        stats["evaluated"] += 1
        point = self._point(state, ledger)
        candidate.update({"ledger": ledger, "point": point,
                          "d_upper": ledger.full.upper,
                          "d_status": "upper bound", "digest": digest})
        if point[2] is None:
            # No witness: nothing to place on the board yet.  Counted apart,
            # since it says whether the witness search is large enough.
            stats["unmeasured"] += 1
            return "unmeasured"
        if point[2] < self.min_distance:
            stats["below_min_distance"] += 1
            return "below min distance"
        if point_dominated(point, self.board):
            stats["dominated"] += 1
            return "dominated"
        if point[:3] in self.occupied:
            stats["occupied"] += 1
            return "occupied"
        found_points = [c["point"] for c in self.found]
        if point_dominated(point, found_points) or point in found_points:
            stats["superseded"] += 1
            return "superseded"
        if self.confirm is not None:
            try:
                ledger, _ = tighten_ledger_with_search(state, ledger, **self.confirm)
            except (NoDerivation, Malformed):
                pass
            confirmed = self._point(state, ledger)
            candidate.update({"ledger": ledger, "point": confirmed,
                              "d_upper": ledger.full.upper})
            if confirmed[2] < point[2]:
                stats["lowered_on_confirm"] += 1
                point = confirmed
                if (point[2] < self.min_distance or point_dominated(point, self.board)
                        or point[:3] in self.occupied
                        or point_dominated(point, found_points) or point in found_points):
                    stats["refuted_on_confirm"] += 1
                    return "refuted on confirmation"
        if self.verifier is not None:
            stats["verified"] += 1
            if getattr(self.verifier, "takes_ledger", False):
                verified = self.verifier(state, ledger)
            else:
                verified = self.verifier(state)
            candidate["verifier"] = verified
            gate = isinstance(verified, dict) and "passes" in verified
            d = verified.get("d") if isinstance(verified, dict) else verified
            candidate["verified_distance"] = d
            if gate and not verified["passes"]:
                # A failed gate never yields a promising candidate: the
                # verifier either found a lighter logical (refuted) or failed
                # another check (rejected).  Its lighter logical is not in the
                # candidate's ledger, so nothing here could back a lowered d.
                if isinstance(d, int) and d < point[2]:
                    candidate["d_status"] = "refuted by gate"
                    stats["refuted"] += 1
                    return "refuted"
                stats["rejected"] += 1
                return "rejected"
            if isinstance(d, int) and not isinstance(d, bool):
                if d > point[2]:
                    # A validated witness of weight point[2] exists, so an
                    # answer above it contradicts the witness; keep the bound.
                    candidate["d_status"] = "verifier disagrees with witness"
                else:
                    vpoint = point[:2] + (d, point[3])
                    if (vpoint[2] < self.min_distance
                            or point_dominated(vpoint, self.board)
                            or vpoint[:3] in self.occupied
                            or point_dominated(vpoint, found_points)
                            or vpoint in found_points):
                        stats["refuted"] += 1
                        return "refuted"
                    candidate["point"] = vpoint
                    candidate["d_status"] = (
                        "gate passed (%s)" % verified.get("tier") if gate else "verified")
        stats["promising"] += 1
        return "promising"

    # -- source choice ------------------------------------------------------

    def _active(self):
        return [name for name, stats in self.stats.items() if not stats["stopped"]]

    def choose_source(self):
        """UCB1 over active sources; an untried source goes first.

        With an ``allocation`` policy, the policy chooses instead."""
        if self.allocation is not None:
            return self.allocation.choose_source(self)
        active = self._active()
        if not active:
            return None
        untried = [name for name in active if self.stats[name]["rounds"] == 0]
        if untried:
            return untried[0]
        total = sum(self.stats[name]["rounds"] for name in active)

        def ucb(name):
            stats = self.stats[name]
            mean = stats["promising"] / max(1, stats["evaluated"])
            return mean + self.exploration * math.sqrt(2 * math.log(total) / stats["rounds"])
        return max(active, key=ucb)

    # -- loop -----------------------------------------------------------------

    def step(self, per_round):
        name = self.choose_source()
        if name is None:
            return None
        stats = self.stats[name]
        started = time.perf_counter()
        beam = self.beam if self.allocation is None else self.allocation.feed(self, name)
        candidates = self.sources[name].propose(per_round, beam=beam, rng=self.rng)
        stats["rounds"] += 1
        stats["proposed"] += len(candidates)
        promising = []
        for candidate in candidates:
            status = self.evaluate(candidate)
            candidate["status"] = status
            if self.allocation is not None:
                self.allocation.observe(self, candidate, status)
            if status == "promising":
                promising.append(candidate)
                self._record_find(candidate)
            if candidate.get("point") is not None and status in ("promising", "dominated",
                                                                 "occupied"):
                self._offer_to_beam(candidate, promising=status == "promising")
        stats["dry_rounds"] = 0 if promising else stats["dry_rounds"] + 1
        exhausted = getattr(self.sources[name], "exhausted", lambda: False)()
        if not candidates:
            stats["stop_reason"] = "proposed nothing"
        elif exhausted:
            stats["stop_reason"] = "exhausted"
        elif stats["dry_rounds"] >= self.patience:
            stats["stop_reason"] = "patience"
        stats["stopped"] = stats["stop_reason"] is not None
        stats["seconds"] += time.perf_counter() - started
        return {"source": name, "proposed": len(candidates),
                "promising": len(promising)}

    def _record_find(self, candidate):
        """Add a find; drop earlier finds it dominates (keep the frontier)."""
        self.found = [c for c in self.found
                      if not point_dominated(c["point"], [candidate["point"]])]
        self.found.append(candidate)

    def _offer_to_beam(self, candidate, *, promising):
        """Keep the best ``beam`` states: promising finds first, then by merit.

        Seed parents enter as not promising, so once the beam is full the
        first promising finds evict them and `UnarySource` moves on from the
        seeds to the finds.  That is intended: the seeds are board entries,
        already local optima under the unary moves.
        """
        entry = {"state": candidate["state"], "ledger": candidate["ledger"],
                 "point": candidate["point"], "label": candidate.get("digest", "")[:12],
                 "promising": promising, "symmetry": candidate.get("symmetry"),
                 "provenance": candidate.get("provenance")}
        self.beam.append(entry)
        self.beam.sort(key=lambda e: (not e.get("promising", False), -merit(e["point"])))
        del self.beam[self.beam_size:]

    def run(self, *, rounds, per_round=16):
        log = []
        for _ in range(rounds):
            record = self.step(per_round)
            if record is None:
                break
            log.append(record)
        return self.report(log)

    def report(self, log=()):
        """Per-source yield and the promising candidates, JSON-serializable."""
        sources = {}
        for name, stats in self.stats.items():
            hours = stats["seconds"] / 3600.0
            sources[name] = dict(stats, seconds=round(stats["seconds"], 3),
                                 promising_per_hour=(None if hours == 0
                                                     else round(stats["promising"] / hours, 2)))
            diagnostics = getattr(self.sources[name], "diagnostics", None)
            if diagnostics is not None:
                # Why a source proposed what it did (parents considered and
                # skipped, by reason); search control only.
                sources[name]["diagnostics"] = _jsonable(diagnostics())
        out = {
            "sources": sources,
            "rounds": list(log),
            "promising": [{
                "source": c["source"], "n": c["point"][0], "k": c["point"][1],
                "d": c["point"][2], "w": c["point"][3], "d_status": c["d_status"],
                "provenance": _jsonable(c.get("provenance")),
                "verifier": _jsonable(c.get("verifier")),
            } for c in self.found],
            "note": ("d is an upper bound from witness search unless d_status "
                     "is 'verified'; a promising candidate is a prediction"),
        }
        if self.allocation is not None:
            out["allocation"] = self.allocation.report()
        return out


def _jsonable(value):
    try:
        json.dumps(value)
        return value
    except TypeError:
        return json.loads(json.dumps(value, default=str))


def run_frontier_search(board, sources, *, rounds=20, per_round=16, **kwargs):
    """Load a board snapshot (as `planner.load_board` reads one) and run."""
    from machine.board import board_entries
    entries = board_entries(board) if not (
        isinstance(board, list) and board and isinstance(board[0], tuple)) else board
    search = FrontierSearch(entries, sources, **kwargs)
    return search.run(rounds=rounds, per_round=per_round)
