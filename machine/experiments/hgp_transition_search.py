"""Bounded search for elementary paths inside the HGP family.

`spec/TAXONOMY.md`, *Family-internal transition completeness*, leaves open
whether every two members of the HGP family ($F_{\\text{L-HGP}}$) are joined
by a path of the elementary fragment (skip, delete-check, add-check,
puncture, extend by one free qubit) that passes only through members. This
script explores that question on small codes. It is evidence and nothing
more: a bounded search cannot prove completeness, and a member it fails to
connect is not a refutation unless the search was exhaustive for the
question asked.

Membership is code-level (`TAXONOMY.md`, *Family-closure matrix*): a state
on $n$ qubits is a member when some input $H_1 \\in \\mathbb{F}_2^{m_1\\times
n_1}$, $H_2 \\in \\mathbb{F}_2^{m_2\\times n_2}$ with $m_i, n_i \\ge 1$ and
$n_1 n_2 + m_1 m_2 = n$ gives, under some qubit bijection, the same $X$ and
$Z$ row spaces. For each $n$ the script enumerates every such input, so the
membership test is exact for the sizes it covers. Two codes are compared up
to a qubit bijection by the exact canonical form
(`planner._exact_canonical_form`) of the full list of nonzero vectors of
each row space, which is an exact invariant of the pair of row spaces.

The search is over presented states: a qubit set and an independent display
per sector (display order and identifiers do not affect which moves apply or
what they produce, so a display is read as a set of rows). Moves follow the
cards of `spec/OPERATIONAL_SEMANTICS.md`: delete any displayed row (§2,
`C-DELETE-CHECK`, display rows are independent by I2); add any nonzero row
outside its sector's span that commutes with the opposite sector
(`C-ADD-CHECK`); puncture a qubit, removing every displayed row through it
(§4.29); extend by one free qubit (§4.30 with no added row). Only members
are entered.

The observation it is built to test: the check-free code on $n \\ge 2$
qubits is a member (all-zero $H_1$, $H_2$), and check-free codes of any two
sizes are joined inside the family by extending and puncturing free qubits.
If every member reaches a check-free state inside the family, every two
members are joined, up to the labels of the namespace, since each move used
on the way down has an inverse of the same kind at the code level (an added
row undoes a deletion, an extension undoes the puncture of a free qubit, and
a puncture through checked qubits is undone by an extension followed by
additions). That last step is the hand argument the result would need; this
script only reports whether the downward paths exist for the sizes it
covers.

What it found (2026-11-29): the smallest member, the value of
``hgp([1], [1])``, has no member neighbour at all, which refutes the
statement for the family as a whole (`spec/OPERATIONAL_SEMANTICS.md` §4.59,
Proposition 6, where the cases are also argued by hand). By deletions and
punctures alone, 50 of the 235 member codes on at most six qubits reach a
check-free state inside the family.

    python3 machine/experiments/hgp_transition_search.py --n-max 6

The default searches with deletions and punctures only, which takes seconds.
``--full`` searches with every elementary move and grows quickly: it did not
finish ``--n-max 4`` in ten minutes.
"""

import argparse
import itertools
import json
import os
import sys
from collections import deque
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from machine.planner import _exact_canonical_form  # noqa: E402


# --- GF(2) helpers over bit masks --------------------------------------------

def reduce_basis(vectors):
    """An echelon basis (dict pivot -> vector) of the span of ``vectors``."""
    basis = {}
    for v in vectors:
        while v:
            pivot = v.bit_length() - 1
            if pivot in basis:
                v ^= basis[pivot]
            else:
                basis[pivot] = v
                break
    return basis


def in_span(v, basis):
    while v:
        pivot = v.bit_length() - 1
        if pivot not in basis:
            return False
        v ^= basis[pivot]
    return True


def span_vectors(rows):
    basis = list(reduce_basis(rows).values())
    out = set()
    for bits in range(1, 1 << len(basis)):
        v = 0
        for i, b in enumerate(basis):
            if bits >> i & 1:
                v ^= b
        out.add(v)
    return out


def commutes(v, rows):
    return all(bin(v & r).count("1") % 2 == 0 for r in rows)


# --- canonical key of a code up to qubit bijection ---------------------------

def code_key(qubits, xrows, zrows):
    """Exact invariant of (n, X row space, Z row space) up to a bijection."""
    return _code_key(tuple(sorted(qubits)),
                     frozenset(span_vectors(xrows)),
                     frozenset(span_vectors(zrows)))


@lru_cache(maxsize=None)
def _code_key(order, xspan, zspan):
    index = {q: i for i, q in enumerate(order)}

    def supports(vectors):
        return [tuple(sorted(index[q] for q in order if v >> q & 1))
                for v in sorted(vectors)]

    form = _exact_canonical_form(len(order), supports(xspan), supports(zspan))
    return (len(order), form)


# --- the HGP family for a given n --------------------------------------------

def hgp_natural_rows(h1, h2, n1, n2, m1, m2):
    """Natural X and Z rows of hgp(H1, H2) as masks over qubits 0..n-1."""
    def left(i, j):
        return i * n2 + j

    def right(a, b):
        return n1 * n2 + a * m2 + b

    xs, zs = [], []
    for a in range(m1):
        for j in range(n2):
            v = 0
            for i in range(n1):
                if h1[a][i]:
                    v |= 1 << left(i, j)
            for b in range(m2):
                if h2[b][j]:
                    v |= 1 << right(a, b)
            xs.append(v)
    for i in range(n1):
        for b in range(m2):
            v = 0
            for j in range(n2):
                if h2[b][j]:
                    v |= 1 << left(i, j)
            for a in range(m1):
                if h1[a][i]:
                    v |= 1 << right(a, b)
            zs.append(v)
    return xs, zs


def retained(rows):
    """The retained display: keep a row when outside the span kept so far."""
    kept, basis = [], {}
    for v in rows:
        if v and not in_span(v, basis):
            kept.append(v)
            basis = reduce_basis(kept)
    return kept


def matrices(m, n):
    for bits in range(1 << (m * n)):
        yield [[bits >> (r * n + c) & 1 for c in range(n)] for r in range(m)]


def hgp_family(n):
    """``(keys, presentations)``: every member key on n qubits, and one
    constructor presentation (retained natural display) per key."""
    keys, presentations = set(), {}
    for left in range(1, n):
        right = n - left
        for n1 in range(1, left + 1):
            if left % n1:
                continue
            n2 = left // n1
            for m1 in range(1, right + 1):
                if right % m1:
                    continue
                m2 = right // m1
                for h1 in matrices(m1, n1):
                    for h2 in matrices(m2, n2):
                        xs, zs = hgp_natural_rows(h1, h2, n1, n2, m1, m2)
                        xs, zs = retained(xs), retained(zs)
                        key = code_key(range(n), xs, zs)
                        if key not in keys:
                            keys.add(key)
                            presentations[key] = (tuple(range(n)),
                                                  frozenset(xs), frozenset(zs))
    return keys, presentations


# --- search ------------------------------------------------------------------

def moves(state):
    qubits, xs, zs = state
    for r in xs:
        yield "delete X", (qubits, xs - {r}, zs)
    for r in zs:
        yield "delete Z", (qubits, xs, zs - {r})
    full = sum(1 << q for q in qubits)
    xb, zb = reduce_basis(xs), reduce_basis(zs)
    sub = full
    while sub:
        if not in_span(sub, xb) and commutes(sub, zs):
            yield "add X", (qubits, xs | {sub}, zs)
        if not in_span(sub, zb) and commutes(sub, xs):
            yield "add Z", (qubits, xs, zs | {sub})
        sub = (sub - 1) & full
    for q in qubits:
        if len(qubits) > 1:
            bit = 1 << q
            yield "puncture", (tuple(p for p in qubits if p != q),
                               frozenset(r for r in xs if not r & bit),
                               frozenset(r for r in zs if not r & bit))
    yield "extend", (qubits + (max(qubits) + 1,), xs, zs)


def down_moves(state):
    """Deletions and punctures only: both shrink the state."""
    qubits, xs, zs = state
    for r in xs:
        yield "delete X", (qubits, xs - {r}, zs)
    for r in zs:
        yield "delete Z", (qubits, xs, zs - {r})
    if len(qubits) > 2:
        for q in qubits:
            bit = 1 << q
            yield "puncture", (tuple(p for p in qubits if p != q),
                               frozenset(r for r in xs if not r & bit),
                               frozenset(r for r in zs if not r & bit))


def down_path(state, family, memo):
    """A downward path inside the family to a check-free state, or None.

    Depth-first over `down_moves`, memoized on states, so each state is
    decided once across every start.
    """
    if state in memo:
        return memo[state]
    if not state[1] and not state[2]:
        memo[state] = []
        return []
    memo[state] = None  # cycle guard; down moves cannot cycle anyway
    for label, child in down_moves(state):
        n = len(child[0])
        if code_key(*child) not in family.get(n, set()):
            continue
        rest = down_path(child, family, memo)
        if rest is not None:
            memo[state] = [label] + rest
            return memo[state]
    return None


def run_down(n_max, out=sys.stdout):
    family, presentations = {}, {}
    for n in range(2, n_max + 1):
        family[n], pres = hgp_family(n)
        presentations.update(pres)
    memo = {}
    results = []
    for key, start in sorted(presentations.items(), key=lambda kv: kv[0][0]):
        path = down_path(start, family, memo)
        results.append({"n": key[0], "X_rank": len(start[1]),
                        "Z_rank": len(start[2]), "reached": path is not None,
                        "path": path})
    summary = {
        "mode": "down (delete and puncture only)", "n_max": n_max,
        "members_per_n": {n: len(family[n]) for n in sorted(family)},
        "members_tested": len(results),
        "reached_check_free": sum(r["reached"] for r in results),
        "not_reached": [r for r in results if not r["reached"]],
        "longest_path": max((len(r["path"]) for r in results if r["reached"]),
                            default=0),
        "states_decided": len(memo),
    }
    json.dump(summary, out, indent=2, default=str)
    out.write("\n")
    return summary


def search_from(start, family, n_cap):
    """BFS inside the family from ``start``; stop at a check-free state."""
    seen = {start: None}
    queue = deque([start])
    while queue:
        state = queue.popleft()
        if not state[1] and not state[2]:
            path = []
            while seen[state] is not None:
                state, label = seen[state]
                path.append(label)
            return {"reached": True, "path": list(reversed(path)),
                    "explored": len(seen)}
        for label, child in moves(state):
            if child in seen or len(child[0]) > n_cap:
                continue
            n = len(child[0])
            if n < 2 or code_key(*child) not in family.get(n, set()):
                continue
            seen[child] = (state, label)
            queue.append(child)
    return {"reached": False, "path": None, "explored": len(seen)}


def run(n_max, n_slack=1, out=sys.stdout):
    family = {}
    presentations = {}
    for n in range(2, n_max + n_slack + 1):
        family[n], pres = hgp_family(n)
        if n <= n_max:
            presentations.update(pres)
    results = []
    for key, start in sorted(presentations.items(), key=lambda kv: kv[0][0]):
        found = search_from(start, family, n_max + n_slack)
        results.append({"n": key[0], "X_rank": len(start[1]),
                        "Z_rank": len(start[2]), **found})
    summary = {
        "n_max": n_max, "n_cap": n_max + n_slack,
        "members_per_n": {n: len(family[n]) for n in sorted(family)},
        "members_tested": len(results),
        "reached_check_free": sum(r["reached"] for r in results),
        "not_reached": [r for r in results if not r["reached"]],
        "longest_path": max((len(r["path"]) for r in results if r["reached"]),
                            default=0),
    }
    json.dump(summary, out, indent=2, default=str)
    out.write("\n")
    return summary


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--n-max", type=int, default=5,
                        help="largest member size to start from")
    parser.add_argument("--n-slack", type=int, default=1,
                        help="how many qubits above n-max a path may use")
    parser.add_argument("--full", action="store_true",
                        help="search with every elementary move (slow) "
                             "instead of deletions and punctures only")
    args = parser.parse_args(argv)
    if args.full:
        run(args.n_max, args.n_slack)
    else:
        run_down(args.n_max)
    return 0


if __name__ == "__main__":
    sys.exit(main())
