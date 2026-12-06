"""Run the frontier search against a qldpc-challenge board.

The board is a directory of qldpc-challenge entry files (``codes/`` in a
checkout of that repository):

    python3 machine/experiments/frontier_search_run.py --board PATH/TO/codes --rounds 20

Sources (``--sources``): constructor samplers at ``--sizes``
(`machine.constructor_samplers`); ``factor``, `A-PRODUCT` and `A-CONCAT` on
the CSS board entries with at most ``--factor-max-n`` qubits; ``unary``,
unary moves on ``--parents`` (board slugs) and on whatever the search
keeps.  ``--gate`` names a qldpc-challenge checkout whose verifier checks
every promising candidate. The report
lists per-source yield and the promising candidates, whose ``d`` is a witness
upper bound unless a verifier answered: a promising candidate is a
prediction, to be staged through `machine/staging.py` and checked by the
challenge's own verifier before any submission.
"""

import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))

from machine.board import board_entries  # noqa: E402
from machine.challenge_gate import (  # noqa: E402
    board_limits_from_checkout,
    challenge_gate_verifier,
)
from machine.composite_sources import (  # noqa: E402
    CliffordImageSource,
    GlueSource,
    PullbackSource,
    PushoutSource,
    QuotientSource,
)
from machine.constructor_samplers import SAMPLERS, ConstructorSource  # noqa: E402
from machine.designed_samplers import (  # noqa: E402
    DESIGNED,
    TwoBlockLiftSource,
    designed_source,
)
from machine.discovery_sources import FactorSource, UnarySource  # noqa: E402
from machine.frontier_search import FrontierSearch  # noqa: E402
from machine.intervals import DistanceLedger  # noqa: E402
from machine.neighbourhood_source import NEIGHBOURHOOD, neighbourhood_source  # noqa: E402
from machine.state import CodeState, Malformed  # noqa: E402
from machine.yield_allocation import ALLOCATIONS, make_allocation  # noqa: E402


def _load_css(directory, slug):
    with open(os.path.join(directory, slug + ".json")) as fh:
        doc = json.load(fh)
    state = CodeState.from_challenge(doc)
    return {"state": state, "ledger": DistanceLedger.from_challenge(state, doc),
            "label": slug}


def _small_factors(directory, max_n, limit):
    out = []
    for name in sorted(os.listdir(directory)):
        if not name.endswith(".json"):
            continue
        slug = name[:-5]
        try:
            if int(slug.split("-")[0]) > max_n:
                continue
            out.append(_load_css(directory, slug))
        except (ValueError, Malformed, OSError, KeyError):
            continue
        if len(out) >= limit:
            break
    return out


COMPOSITE = ("A-QUOTIENT", "L-CLIFFORD-IMAGE", "A-PULLBACK", "A-PUSHOUT", "E-GLUE")

# The default sources: those that kept candidates, or that are standard qLDPC
# families, on the board as of 2026-12-04. The others (A-PULLBACK,
# L-MAPPING-CONE, PP-SCALE, L-MONOMIAL, L-NESTED-CSS, L-BOOTSTRAP, L-SHEAF,
# L-BRUHAT, L-CLIFFORD-IMAGE) produced no admissible code worth keeping; they
# run by name, or with --sources all.
RECOMMENDED = ("factor", "unary", "A-QUOTIENT", "L-GROUP-ALGEBRA",
               "L-PAIR-PARTITION", "A-PUSHOUT", "L-HGP", "L-LIFTED", "L-BALANCED",
               "L-TANNER", "L-TILE", "E-GLUE")


def _stabilizer_entries(directory):
    out = []
    for name in sorted(os.listdir(directory)):
        if not name.endswith(".json"):
            continue
        try:
            with open(os.path.join(directory, name)) as fh:
                doc = json.load(fh)
        except (OSError, ValueError):
            continue
        if doc.get("code_type") == "stabilizer":
            out.append(doc)
    return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--board", required=True, help="directory of board entries")
    parser.add_argument("--rounds", type=int, default=20)
    parser.add_argument("--per-round", type=int, default=12)
    parser.add_argument("--sizes", default="40:200:2",
                        help="two-block lengths as start:stop:step")
    parser.add_argument("--factor-max-n", type=int, default=12)
    parser.add_argument("--factor-limit", type=int, default=30)
    parser.add_argument("--product-max-n", type=int, default=300)
    parser.add_argument("--parents", default="", help="comma-separated board slugs")
    parser.add_argument("--unary-max-n", type=int, default=150)
    parser.add_argument("--beam", type=int, default=8)
    parser.add_argument("--patience", type=int, default=4)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--gate", default=None,
                        help="a qldpc-challenge checkout: run its verify/qldpc_verify.py "
                             "on every promising candidate")
    parser.add_argument("--sources", default=",".join(RECOMMENDED),
                        help="comma-separated sources: factor, unary, %s, all, "
                             "constructor IDs with a sampler (%s), designed samplers (%s), "
                             "%s, or board neighbourhoods (%s)"
                             % (", ".join(COMPOSITE), ", ".join(SAMPLERS),
                                ", ".join(DESIGNED), TwoBlockLiftSource.name,
                                ", ".join(NEIGHBOURHOOD)))
    parser.add_argument("--allocation", choices=ALLOCATIONS, default="source-ucb",
                        help="source-ucb: UCB1 per source on screen yield (default); "
                             "yield: bandit over (source, move, parent family) arms "
                             "rewarded by gate passes that advance the board")
    parser.add_argument("--output", default="-")
    args = parser.parse_args(argv)

    board = board_entries(args.board)
    start, stop, step = (int(x) for x in args.sizes.split(":"))
    sizes = range(start, stop, step)
    names = [part.strip() for part in args.sources.split(",") if part.strip()]
    if names == ["all"]:
        names = ["factor", "unary", *COMPOSITE, *SAMPLERS, *DESIGNED, TwoBlockLiftSource.name]
    factors = _small_factors(args.board, args.factor_max_n, args.factor_limit)
    sources = []
    for name in names:
        if name == "factor":
            sources.append(FactorSource(factors, board, max_n=args.product_max_n))
        elif name == "unary":
            sources.append(UnarySource(max_n=args.unary_max_n))
        elif name == "A-QUOTIENT":
            sources.append(QuotientSource())
        elif name == "L-CLIFFORD-IMAGE":
            sources.append(CliffordImageSource(_stabilizer_entries(args.board)))
        elif name == "A-PULLBACK":
            sources.append(PullbackSource(factors, max_n=args.product_max_n))
        elif name == "A-PUSHOUT":
            sources.append(PushoutSource(factors, max_n=args.product_max_n))
        elif name == "E-GLUE":
            sources.append(GlueSource(factors, max_n=args.product_max_n))
        elif name in DESIGNED:
            sources.append(designed_source(name, sizes, board))
        elif name == TwoBlockLiftSource.name:
            sources.append(TwoBlockLiftSource())
        elif name in NEIGHBOURHOOD:
            sources.append(neighbourhood_source(name, args.board, board))
        else:
            sources.append(ConstructorSource(name, sizes, board))
    verifier = challenge_gate_verifier(args.gate) if args.gate else None
    limits = board_limits_from_checkout(args.gate) if args.gate else None
    parents = [_load_css(args.board, slug) for slug in args.parents.split(",") if slug]
    search = FrontierSearch(board, sources, parents=parents, beam=args.beam,
                            patience=args.patience, seed=args.seed, verifier=verifier,
                            board_limits=limits,
                            allocation=make_allocation(args.allocation))
    started = time.perf_counter()
    report = search.run(rounds=args.rounds, per_round=args.per_round)
    report["elapsed_seconds"] = round(time.perf_counter() - started, 2)
    report["board_entries"] = len(board)
    text = json.dumps(report, indent=1, default=str)
    if args.output == "-":
        print(text)
    else:
        with open(args.output, "w") as fh:
            fh.write(text + "\n")
    for name, stats in report["sources"].items():
        print("%-16s rounds=%d evaluated=%d promising=%d rejected=%d refuted=%d stopped=%s"
              % (name, stats["rounds"], stats["evaluated"], stats["promising"],
                 stats["rejected"], stats["refuted"], stats["stopped"]), file=sys.stderr)
        if stats["evaluated"] == 0:
            print("%-16s %s" % ("", _why_empty(stats)), file=sys.stderr)
    return 0


def _why_empty(stats):
    """One line saying why a source evaluated no candidate."""
    parts = ["stop_reason=%s" % stats.get("stop_reason")]
    diagnostics = stats.get("diagnostics") or {}
    parts += ["%s=%s" % (key, value) for key, value in diagnostics.items() if value]
    if diagnostics.get("beam_empty") and not diagnostics.get("parents_considered"):
        parts.append("(no parents: seed with --parents or run with a source that "
                     "keeps states)")
    if diagnostics.get("checked") and diagnostics.get("checked") == diagnostics.get(
            "no_lc_image"):
        parts.append("(no checked entry is CSS after single-qubit Cliffords; the board "
                     "files such codes as CSS)")
    if stats.get("proposed") and not stats.get("evaluated"):
        screened = ("inadmissible", "disconnected", "duplicate", "refused")
        parts += ["%s=%d" % (key, stats[key]) for key in screened if stats.get(key)]
    return " ".join(parts)


if __name__ == "__main__":
    sys.exit(main())
