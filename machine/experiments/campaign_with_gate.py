"""End-to-end campaign through the maintained path.

A downstream campaign that loops over ``plan`` by hand re-implements
``run_campaign``: the choice of the top survivor, the move, the per-step
record, the stop reason, and the staged screen. Hand-rolled copies drift from
it -- records that differ between campaigns, a summary on stdout that is not
the one in the log file. This script is the shape to copy instead:

1. ``run_campaign(..., staged=True, log_path=...)`` runs the campaign. Every
   step is one JSON line in the log, carrying the step's applicability
   record, its staged screen (``staged_distance_check``), whether a verifier
   ran, and the stop reason.
2. Each step's state and ledger (in the returned history with
   ``return_states=True``, never in the log) is exported with
   ``export_challenge_entry``.
3. The exported entries are staged:

   * with ``--qldpc-challenge PATH``, through the board's own coordination
     kit (``research/kit/coordination.py``): ``staging_dir()`` for the
     per-run shelf, ``unique_path`` for a collision-free name, and
     ``gate_and_record`` to run the gate and keep its verdict beside the
     candidate. With ``--staging`` as well, the shelf and the gate's verdict
     cache live under that directory instead of inside the checkout;
   * otherwise through ``machine.staging.stage_candidates`` into
     ``--staging``, which names variants and never overwrites, and nothing
     is gated.

4. With ``--verify-command``, ``command_verifier`` wraps that command as the
   campaign's ``verifier``, so children whose witnessed distance differs
   from its answer are dropped during the search, not after it.

The summary printed at the end is built from the same records the log holds,
so the two cannot disagree. Nothing here is a verdict of the calculus: the
gate is the board's, the verifier is the caller's, and the campaign is
search control (``machine/planner.py``).

Run it on the pinned ``[[10,2,3]]`` fixture with nothing but this
repository::

    python3 machine/experiments/campaign_with_gate.py \\
        --target 2 --steps 2 --staging /tmp/cc-stage

and against a qldpc-challenge checkout, gated, keeping the shelf and the
verdict cache out of the checkout::

    python3 machine/experiments/campaign_with_gate.py \\
        --target 2 --steps 2 --staging /tmp/cc-stage \\
        --qldpc-challenge ../qldpc-challenge

The target defaults to the parent's own distance, which is right for a
campaign that must keep ``d`` and stages nothing when no move keeps it: on
the fixture every single move lowers ``d`` to 2, hence ``--target 2`` above.
"""

import argparse
import datetime
import json
import os
import shlex
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from machine.planner import command_verifier, run_campaign  # noqa: E402
from machine.priced_calculus import (  # noqa: E402
    CodeState,
    DistanceLedger,
    export_challenge_entry,
)
from machine.staging import stage_candidates  # noqa: E402

DEFAULT_PARENT = os.path.join(ROOT, "machine", "fixtures",
                              "qldpc_10_2_3_b.json")


def load_coordination(checkout):
    """The board's coordination kit from a qldpc-challenge checkout."""
    for part in ("verify", os.path.join("research", "kit")):
        path = os.path.join(checkout, part)
        if path not in sys.path:
            sys.path.insert(0, path)
    import coordination  # noqa: E402  (qldpc-challenge research/kit)
    return coordination


def run(parent_path, *, target=None, steps=3, budget=64, max_weight=3,
        staged_depths=(2000, 20000), staging=None, log_path=None,
        qldpc_challenge=None, verify_command=None, date=None, out=sys.stdout):
    """Run, export, and stage one campaign; return the summary."""
    with open(parent_path) as handle:
        parent = json.load(handle)
    state = CodeState.from_challenge(parent)
    ledger = DistanceLedger.from_challenge(state, parent)
    target = parent["distance"]["d"] if target is None else target
    date = date or datetime.date.today().isoformat()
    coordination = (load_coordination(qldpc_challenge)
                    if qldpc_challenge else None)
    cache = None
    if coordination is not None:
        if staging is None:
            # The board's own shelf: research/candidates/<run_id>/.
            staging = coordination.staging_dir()
        else:
            # A shelf and a verdict cache under --staging, so the run
            # writes nothing inside the qldpc-challenge checkout.
            cache = coordination.VerdictCache(
                root=os.path.join(staging, ".verdicts"))
            staging = coordination.staging_dir(root=staging)
    if staging is None:
        raise SystemExit("give --staging DIR or --qldpc-challenge PATH")
    os.makedirs(staging, exist_ok=True)
    log_path = log_path or os.path.join(staging, "campaign.jsonl")
    verifier = (command_verifier(shlex.split(verify_command))
                if verify_command else None)

    history = run_campaign(
        state, ledger, target, steps=steps,
        support_search={"budget": budget, "max_weight": max_weight},
        staged=True, staged_depths=staged_depths, log_path=log_path,
        verifier=verifier, return_states=True)

    stem = os.path.splitext(os.path.basename(parent_path))[0]
    summary = {"parent": stem, "target": target, "log": log_path,
               "staging": staging, "gated": coordination is not None,
               "steps": []}
    candidates = []
    for record in history:
        step = {key: record.get(key) for key in (
            "step", "slug", "verdict", "full", "stop_reason", "verifier",
            "verified_distance")}
        staged_check = record.get("staged") or {}
        step["staged_refuted"] = staged_check.get("refuted")
        step["staged_settled_depth"] = staged_check.get("settled_depth")
        summary["steps"].append(step)
        if "state" not in record:
            continue
        if staged_check.get("refuted"):
            # The staged screen found a lighter logical than the ledger's
            # upper endpoint: the claim would be inflated, so do not stage.
            step["exported"] = False
            continue
        document = export_challenge_entry(
            parent, record["state"], record["ledger"],
            "%s campaign step %d" % (stem, record["step"]),
            "run_campaign step %d from %s (target %d)"
            % (record["step"], stem, target), date)
        step["exported"] = True
        candidates.append((step, record, document))

    if coordination is None:
        report = stage_candidates(
            [{"state": r["state"], "ledger": r["ledger"], "document": doc}
             for _, r, doc in candidates], staging)
        for (step, _, _), staged in zip(candidates, report["candidates"]):
            step["staging"] = {key: staged.get(key) for key in (
                "outcome", "slug", "reason", "duplicate_of", "written")}
    else:
        for step, record, document in candidates:
            name = "%d-%d-%d.json" % (record["state"].n(), record["state"].k(),
                                      document["distance"]["d"])
            path = coordination.unique_path(os.path.join(staging, name),
                                            document)
            with open(path, "w") as handle:
                json.dump(document, handle, indent=2)
                handle.write("\n")
            try:
                verdict, verdict_path = coordination.gate_and_record(
                    path, cache=cache)
            except coordination.PreflightFailure as exc:
                step["gate"] = {"path": path, "preflight": "refused",
                                "detail": str(exc)}
                continue
            step["gate"] = {"path": path, "passed": bool(verdict.get("passed")),
                            "verdict": verdict_path}

    if history and history[0].get("stop_reason") == "no-survivor":
        sys.stderr.write(
            "no move from %s reaches target d = %d; nothing to stage. A "
            "lower --target accepts children that lose distance.\n"
            % (stem, target))
    json.dump(summary, out, indent=2, default=str)
    out.write("\n")
    return summary


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("parent", nargs="?", default=DEFAULT_PARENT,
                        help="qldpc-challenge entry to start from "
                             "(default: the pinned [[10,2,3]] fixture)")
    parser.add_argument("--target", type=int,
                        help="target distance (default: the parent's d)")
    parser.add_argument("--steps", type=int, default=3)
    parser.add_argument("--budget", type=int, default=64,
                        help="bounded support search budget per child")
    parser.add_argument("--max-weight", type=int, default=3)
    parser.add_argument("--staged-depths", default="2000,20000",
                        help="comma-separated staged screening depths")
    parser.add_argument("--staging", help="staging directory when not gating")
    parser.add_argument("--log", help="JSONL log (default: <staging>/"
                                      "campaign.jsonl)")
    parser.add_argument("--qldpc-challenge",
                        help="qldpc-challenge checkout; stage and gate "
                             "through its coordination kit")
    parser.add_argument("--verify-command",
                        help="external command used as the verifier; the "
                             "state's JSON path is appended and stdout must "
                             "be JSON with a 'd' key")
    parser.add_argument("--date", help="provenance date (default: today)")
    args = parser.parse_args(argv)
    depths = tuple(int(part) for part in args.staged_depths.split(",") if part)
    run(args.parent, target=args.target, steps=args.steps, budget=args.budget,
        max_weight=args.max_weight, staged_depths=depths,
        staging=args.staging, log_path=args.log,
        qldpc_challenge=args.qldpc_challenge,
        verify_command=args.verify_command, date=args.date)
    return 0


if __name__ == "__main__":
    sys.exit(main())
