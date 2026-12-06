"""One step of the candidate → verification → ledger-feedback loop.

The loop, for one parent ``(state, ledger)``:

1. ``plan`` proposes single-step moves with a verdict each (consumer output).
2. ``export_batch`` serialises the batch (``machine.discovery_export``).
3. ``DecisionRouter.decide`` picks which candidates to spend budget on. The
   policy orders candidates only; it cannot change a verdict.
4. For each selected candidate whose ledger verdict is ``re-measure`` (the
   bounds cannot decide it), the injected ``verifier`` is called on the child
   state. Candidates already decided by their bounds (``certify`` or
   ``prune``) are not re-measured.
5. Verifier witnesses are fed back through the consumer's own C-SKIP
   transport (``DistanceLedger.propagate``), so ``validate_witness`` checks
   each support against the child state. An invalid witness is reported and
   dropped, never trusted, and the ledger is left as it was.
6. The verifier's reported distance is checked against the child interval
   before and after feedback. A distance outside the interval is recorded as
   ``refuted``. The loop never repairs a ledger from it.
7. The verdict after feedback (``ledger_after.decide(target)``) is recorded
   beside the verdict before it.

Boundary (``AGENTS.md`` *Hard rules*; the decision-guided harness design
boundary):

- The verifier is authoritative. Its ``distance`` and ``passes`` fields are
  recorded per candidate; a heuristic or oracle result is never written as a
  lower bound. Only a witness, checked by ``validate_witness``, moves an upper
  endpoint.
- This module does not import the exact oracle. The endpoint check against
  exact distances lives in ``machine/oracle_endpoint_check.py``, and
  ``machine/experiments/stress_campaign.py`` enforces that this module stays
  free of it (``CONSUMER_MODULES``).
- The loop has no randomness of its own. The log's ``compute_seconds`` fields
  are measured wall-clock values and are not part of the determinism
  guarantee; every other field of the log is reproducible for fixed inputs.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Mapping, Optional

from machine.decision_router import Decision, DecisionRouter, attach_outcome
from machine.discovery_export import candidate_id, export_batch, ledger_summary, state_digest
from machine.planner import domination_prune, plan
from machine.priced_calculus import Malformed, NoDerivation
from machine.sequence import apply_operation
from machine.state import CodeState

VERIFIER_KEYS = ("passes", "distance", "witnesses", "source")
DISTANCE_CONSISTENT = "consistent"
DISTANCE_REFUTED = "refuted"
DISTANCE_NOT_REPORTED = "not-reported"


def _check_verifier_result(result: Mapping[str, Any], cid: str) -> dict:
    if not isinstance(result, Mapping) or set(result) != set(VERIFIER_KEYS):
        raise ValueError(f"verifier for {cid} must return exactly {VERIFIER_KEYS}")
    if not isinstance(result["passes"], bool) and result["passes"] is not None:
        raise ValueError(f"verifier for {cid}: passes must be true, false or null")
    distance = result["distance"]
    if distance is not None and (isinstance(distance, bool) or not isinstance(distance, int)
                                 or distance < 0):
        raise ValueError(f"verifier for {cid}: distance must be a nonnegative integer or null")
    if not isinstance(result["source"], str) or not result["source"]:
        raise ValueError(f"verifier for {cid}: source must be a nonempty string")
    witnesses = result["witnesses"]
    if witnesses is not None and (not isinstance(witnesses, Mapping)
                                  or not set(witnesses) <= {"X", "Z"}):
        raise ValueError(f"verifier for {cid}: witnesses must map X and/or Z to supports")
    return dict(result)


def _distance_status(distance: Optional[int], interval) -> str:
    """Whether a verifier's distance lies in a closed interval (``None`` = +inf)."""
    if distance is None:
        return DISTANCE_NOT_REPORTED
    if interval.lower is None or distance < interval.lower:
        return DISTANCE_REFUTED
    if interval.upper is not None and distance > interval.upper:
        return DISTANCE_REFUTED
    return DISTANCE_CONSISTENT


@dataclass
class CandidateStep:
    """What the loop did with one selected candidate."""

    id: str
    verdict: str
    action: str  # "verified" or "decided-by-bounds"
    verdict_after: str = ""
    compute_seconds: float = 0.0
    verifier: Optional[dict] = None
    feedback: List[dict] = field(default_factory=list)
    distance_check: Optional[dict] = None
    child_state: Any = None
    child_ledger: Any = None

    def summary(self) -> dict:
        return {
            "id": self.id,
            "verdict": self.verdict,
            "verdict_after": self.verdict_after,
            "action": self.action,
            "compute_seconds": self.compute_seconds,
            "verifier": self.verifier,
            "feedback": self.feedback,
            "distance_check": self.distance_check,
        }


@dataclass
class StepResult:
    decision: Decision
    candidates: List[CandidateStep]
    export: dict

    def log_record(self) -> dict:
        return self.decision.as_log_record()


NEGATIVE_RESULT_QUALIFICATION = (
    "Bounded elementary reachability is not complete; a negative or not-found "
    "result is budget-qualified and is never a proof of absence or a lower bound."
)


def _verify_candidate(cid: str, verdict: str, child_state, child_ledger, target: int,
                      verifier: Callable[[Any], Mapping[str, Any]]) -> CandidateStep:
    """Run ``verifier`` on one ``re-measure`` child and feed back witnesses."""
    started = time.perf_counter()
    raw = verifier(child_state)
    elapsed = time.perf_counter() - started
    checked = _check_verifier_result(raw, cid)

    # Witnesses enter through the consumer's own transport (C-SKIP
    # observations, as in tighten_ledger_with_search). Each one is checked
    # by validate_witness; a rejected one leaves the ledger as it was.
    ledger_after = child_ledger
    feedback = []
    for side, support in (checked["witnesses"] or {}).items():
        if support is None:
            continue
        try:
            ledger_after = ledger_after.propagate(
                {"op": "C-SKIP"}, child_state,
                observations={side: list(support)})
            feedback.append({"side": side, "status": "accepted"})
        except (Malformed, NoDerivation) as exc:
            feedback.append({"side": side, "status": "rejected", "reason": repr(exc)})

    distance_check = {
        "before": _distance_status(checked["distance"], child_ledger.full),
        "after": _distance_status(checked["distance"], ledger_after.full),
        "interval_before": child_ledger.full.as_json(),
        "interval_after": ledger_after.full.as_json(),
    }
    return CandidateStep(cid, verdict, "verified",
                         verdict_after=ledger_after.decide(target),
                         compute_seconds=elapsed, verifier=checked,
                         feedback=feedback, distance_check=distance_check,
                         child_state=child_state, child_ledger=ledger_after)


def discovery_step(state, ledger, router: DecisionRouter, *, target: int, budget: int,
                   verifier: Callable[[CodeState], Mapping[str, Any]],
                   backend: Optional[str] = None, step: Optional[int] = None,
                   run_label: Optional[str] = None) -> StepResult:
    """Run one loop step on ``(state, ledger)`` and return the logged result."""
    results = plan(state, ledger, target=target)
    export = export_batch(state, ledger, results, target=target, run_label=run_label)
    decision = router.decide(export, budget=budget, backend=backend, step=step)

    by_id = {candidate_id(i): result for i, result in enumerate(results)}
    steps: List[CandidateStep] = []
    for cid in decision.selected:
        result = by_id[cid]
        child_state = result["state"]
        child_ledger = result["ledger"]
        verdict = result["verdict"]
        if verdict != "re-measure":
            steps.append(CandidateStep(cid, verdict, "decided-by-bounds",
                                       verdict_after=verdict,
                                       child_state=child_state, child_ledger=child_ledger))
            continue
        steps.append(_verify_candidate(cid, verdict, child_state, child_ledger,
                                       target, verifier))

    attach_outcome(decision, {
        "candidates": [s.summary() for s in steps],
    })
    return StepResult(decision=decision, candidates=steps, export=export)


def _check_positive_int(value: int, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 1:
        raise ValueError(f"{name} must be a positive integer")
    return value


def _check_nonneg_int(value: int, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise ValueError(f"{name} must be a nonnegative integer")
    return value


def _normalize_parents(parents) -> List[tuple]:
    if isinstance(parents, Mapping):
        items = [(name, pair[0], pair[1]) for name, pair in parents.items()]
    else:
        items = list(parents)
    if not items:
        raise ValueError("parents must be a nonempty mapping or sequence")
    seen = set()
    normalized = []
    for entry in items:
        if len(entry) != 3:
            raise ValueError("each parent entry must be (name, state, ledger)")
        name, state, ledger = entry
        if not isinstance(name, str) or not name:
            raise ValueError("parent name must be a nonempty string")
        if name in seen:
            raise ValueError(f"duplicate parent name: {name!r}")
        seen.add(name)
        normalized.append((name, state, ledger))
    return normalized


@dataclass
class SearchNode:
    """One reachable state reached by a sequence of elementary moves."""

    parent: str
    depth: int
    sequence: List[dict]
    digest: str
    verdict: str
    verdict_after: str
    n: int
    k: int
    action: str  # "verified", "decided-by-bounds", or "unverified"
    compute_seconds: float = 0.0
    verifier: Optional[dict] = None
    feedback: List[dict] = field(default_factory=list)
    distance_check: Optional[dict] = None
    state: Any = None
    ledger: Any = None

    def summary(self) -> dict:
        return {
            "parent": self.parent,
            "depth": self.depth,
            "sequence": list(self.sequence),
            "state_digest": self.digest,
            "n": self.n,
            "k": self.k,
            "verdict": self.verdict,
            "verdict_after": self.verdict_after,
            "action": self.action,
            "ledger": ledger_summary(self.ledger),
            "compute_seconds": self.compute_seconds,
            "verifier": self.verifier,
            "feedback": self.feedback,
            "distance_check": self.distance_check,
        }


@dataclass
class SearchResult:
    """Result of a bounded multi-step search over elementary move sequences."""

    parents: List[str]
    target: int
    depth: int
    width: Optional[int]
    budget: int
    budget_used: int
    nodes: List[SearchNode]
    layers: List[dict]
    found: bool
    replay_failures: List[dict] = field(default_factory=list)

    def report(self) -> dict:
        budget_remaining = self.budget - self.budget_used
        return {
            "parents": list(self.parents),
            "target": self.target,
            "limits": {
                "depth": self.depth,
                "width": self.width,
                "budget": self.budget,
            },
            "budget": {
                "allocated": self.budget,
                "used": self.budget_used,
                "remaining": budget_remaining,
                "exhausted": budget_remaining == 0,
            },
            "status": "found" if self.found else "not-found-within-budget",
            "found": self.found,
            "negative_result_qualification": NEGATIVE_RESULT_QUALIFICATION,
            "reachable_count": len(self.nodes),
            "certified_count": sum(1 for n in self.nodes if n.verdict_after == "certify"),
            "verified_count": sum(1 for n in self.nodes if n.action == "verified"),
            "verifier_passed": sum(
                1 for n in self.nodes if n.verifier and n.verifier.get("passes") is True
            ),
            "replay_failures": list(self.replay_failures),
            "layers": list(self.layers),
            "nodes": [n.summary() for n in self.nodes],
        }


def bounded_search(parents, router: DecisionRouter, *, target: int,
                   depth: int = 2, width: Optional[int] = None, budget: int = 10,
                   verifier: Callable[[Any], Mapping[str, Any]],
                   backend: Optional[str] = None,
                   structural: bool = True,
                   reduce_by_domination: bool = True,
                   plan_kwargs: Optional[Mapping[str, Any]] = None,
                   run_label: Optional[str] = None) -> SearchResult:
    """Bounded BFS / beam search over sequences of elementary moves.

    Built on ``plan`` (as ``plan_chain`` is), ``machine.sequence.apply_operation``,
    and ``domination_prune``. Never writes a lower bound; uses ``validate_witness``
    (via ``C-SKIP`` transport) for every upper-bound update, and returns a
    budget-qualified report.
    """
    normalized_parents = _normalize_parents(parents)
    depth = _check_positive_int(depth, "depth")
    if width is not None:
        width = _check_positive_int(width, "width")
    budget = _check_nonneg_int(budget, "budget")
    extra_plan = dict(plan_kwargs or {})

    visited = {state_digest(st) for _, st, _ in normalized_parents}
    frontier = [
        {
            "parent": name,
            "parent_state": st,
            "state": st,
            "ledger": ld,
            "sequence": [],
        }
        for name, st, ld in normalized_parents
    ]

    all_nodes: List[SearchNode] = []
    layers: List[dict] = []
    replay_failures: List[dict] = []
    budget_used = 0
    found = False

    for current_depth in range(1, depth + 1):
        expanded_from = len(frontier)
        raw_candidates = []
        surviving = []
        for entry_idx, entry in enumerate(frontier):
            children = plan(
                entry["state"], entry["ledger"], target,
                structural=structural,
                reduce_by_domination=reduce_by_domination,
                **extra_plan,
            )
            entry_candidates = []
            for cand in children:
                if cand["verdict"] == "prune":
                    continue
                seq = entry["sequence"] + [cand["operation"]]
                planner_digest = state_digest(cand["state"])
                # Replay the move on the frontier state via machine.sequence
                # and verify it matches the planner's child state digest.
                try:
                    replayed = apply_operation(entry["state"], cand["operation"])
                    digest = state_digest(replayed)
                    if digest != planner_digest:
                        raise NoDerivation(
                            f"replay digest mismatch: {digest} != {planner_digest}"
                        )
                except (NoDerivation, Malformed) as exc:
                    replay_failures.append({
                        "depth": current_depth,
                        "parent": entry["parent"],
                        "sequence": seq,
                        "reason": repr(exc),
                    })
                    continue
                if digest in visited:
                    continue
                item = {
                    **cand,
                    "state": replayed,
                    "parent": entry["parent"],
                    "parent_state": entry["parent_state"],
                    "frontier_idx": entry_idx,
                    "sequence": seq,
                    "digest": digest,
                }
                raw_candidates.append(item)
                entry_candidates.append(item)

            if entry_candidates:
                if reduce_by_domination:
                    surviving.extend(domination_prune(entry_candidates))
                else:
                    surviving.extend(entry_candidates)

        if not raw_candidates:
            layers.append({
                "depth": current_depth,
                "expanded_from": len(frontier),
                "candidates": 0,
                "after_domination": 0,
                "kept": 0,
                "verified": 0,
            })
            break

        # Deduplicate reached states deterministically in candidate order.
        unique_candidates = []
        for cand in surviving:
            if cand["digest"] in visited:
                continue
            visited.add(cand["digest"])
            unique_candidates.append(cand)

        if not unique_candidates:
            layers.append({
                "depth": current_depth,
                "expanded_from": len(frontier),
                "candidates": len(raw_candidates),
                "after_domination": len(surviving),
                "kept": 0,
                "verified": 0,
            })
            break

        # Group surviving candidates by their frontier state so each export_batch
        # pairs children with the exact frontier state and ledger that produced them.
        grouped: Dict[int, List[dict]] = {}
        for cand in unique_candidates:
            grouped.setdefault(cand["frontier_idx"], []).append(cand)

        level_nodes: List[SearchNode] = []
        verified_this_layer = 0
        for frontier_idx, group_candidates in grouped.items():
            frontier_entry = frontier[frontier_idx]
            remaining_budget = budget - budget_used
            level_budget = min(remaining_budget, len(group_candidates))
            export = export_batch(
                frontier_entry["state"],
                frontier_entry["ledger"],
                group_candidates,
                target=target,
                run_label=run_label,
            )
            decision = router.decide(
                export, budget=level_budget, backend=backend, step=current_depth
            )
            selected_ids = set(decision.selected)

            for idx, cand in enumerate(group_candidates):
                cid = candidate_id(idx)
                verdict = cand["verdict"]
                child_state = cand["state"]
                child_ledger = cand["ledger"]
                if cid in selected_ids and verdict == "re-measure" and budget_used < budget:
                    step_res = _verify_candidate(
                        cid, verdict, child_state, child_ledger, target, verifier
                    )
                    budget_used += 1
                    verified_this_layer += 1
                    node = SearchNode(
                        parent=cand["parent"],
                        depth=current_depth,
                        sequence=cand["sequence"],
                        digest=cand["digest"],
                        verdict=verdict,
                        verdict_after=step_res.verdict_after,
                        n=cand["n"],
                        k=cand["k"],
                        action="verified",
                        compute_seconds=step_res.compute_seconds,
                        verifier=step_res.verifier,
                        feedback=step_res.feedback,
                        distance_check=step_res.distance_check,
                        state=step_res.child_state,
                        ledger=step_res.child_ledger,
                    )
                    if node.verdict_after == "certify":
                        found = True
                else:
                    action = "decided-by-bounds" if verdict != "re-measure" else "unverified"
                    node = SearchNode(
                        parent=cand["parent"],
                        depth=current_depth,
                        sequence=cand["sequence"],
                        digest=cand["digest"],
                        verdict=verdict,
                        verdict_after=verdict,
                        n=cand["n"],
                        k=cand["k"],
                        action=action,
                        state=child_state,
                        ledger=child_ledger,
                    )
                    if verdict == "certify":
                        found = True
                level_nodes.append(node)

        all_nodes.extend(level_nodes)

        # Keep non-pruned nodes for the next depth, bounded by beam width.
        next_candidates = [
            node for node in level_nodes if node.verdict_after != "prune"
        ]
        order = {"certify": 0, "re-measure": 1, "prune": 2}
        next_candidates.sort(
            key=lambda node: (
                order.get(node.verdict_after, 3),
                -node.k,
                node.n,
                node.parent,
                node.digest,
            )
        )
        if width is not None:
            next_candidates = next_candidates[:width]

        frontier = [
            {
                "parent": node.parent,
                "parent_state": next(
                    st for nm, st, _ in normalized_parents if nm == node.parent
                ),
                "state": node.state,
                "ledger": node.ledger,
                "sequence": node.sequence,
            }
            for node in next_candidates
        ]
        layers.append({
            "depth": current_depth,
            "expanded_from": expanded_from,
            "candidates": len(raw_candidates),
            "after_domination": len(surviving),
            "kept": len(frontier),
            "verified": verified_this_layer,
        })
        if not frontier:
            break

    return SearchResult(
        parents=[name for name, _, _ in normalized_parents],
        target=target,
        depth=depth,
        width=width,
        budget=budget,
        budget_used=budget_used,
        nodes=all_nodes,
        layers=layers,
        found=found,
        replay_failures=replay_failures,
    )
