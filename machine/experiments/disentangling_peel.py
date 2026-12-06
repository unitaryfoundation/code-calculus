"""Checks for the disentangling peel (spec/OPERATIONAL_SEMANTICS.md §4.61).

The move of a development note on the [[944,105,4]] challenge entry picks a row-space element
S of one sector with support T and a qubit a in T, rebases so that a is touched
only by S, applies the CNOT fan-out from a to T minus a, and deletes a. For
|S| = 1 the fan-out is empty and the move is `P-REBASE` followed by `E-PEEL`.
§4.61 derives that the peel then preserves k, both sector distances, and the
full distance exactly, under the premise that e_a lies in the span of the
displayed rows of the selected sector.

This script is evidence, not proof. It replays three things on small random
CSS codes with the exhaustive oracle of `machine/oracle.py`:

1. the |S| = 1 composite: exact preservation of k, d_X, d_Z and d, no
   surviving row gaining weight, and `E-GRAFT` refusing every such instance
   (its opposite-sector guard needs a row of the other sector through a);
2. the converse direction: a peel without the premise that changes a sector
   distance, so the premise is not decoration;
3. the |S| = 2 composite at the matrix level: k is preserved and no surviving
   row gains weight, while the distance can change in either direction.

Usage: ``python3 machine/experiments/disentangling_peel.py [--trials N]``.
"""

import argparse
import itertools
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from machine.oracle import exact_distances  # noqa: E402
from machine.priced_calculus import (  # noqa: E402
    CodeState,
    NoDerivation,
    Row,
    identifier_rank,
    in_span,
    peel_unit_in_span,
    rank,
    support_mask,
)


def unit_combination(state, qubit, sector):
    """Coefficients c over the displayed ``sector`` rows (identifier order)
    with sum_j c_j R_j = e_qubit, or None when e_qubit is not in their span."""
    rows = sorted(state.sector_rows(sector), key=lambda row: identifier_rank(row.id))
    target = support_mask((qubit,))
    # Elimination that tracks which displayed rows make up each pivot.
    pivots = {}
    for j, row in enumerate(rows):
        vec, combo = row.mask, 1 << j
        while vec:
            top = vec.bit_length() - 1
            if top not in pivots:
                pivots[top] = (vec, combo)
                break
            pv, pc = pivots[top]
            vec ^= pv
            combo ^= pc
    vec, combo = target, 0
    while vec:
        top = vec.bit_length() - 1
        if top not in pivots:
            return None
        pv, pc = pivots[top]
        vec ^= pv
        combo ^= pc
    return [(combo >> j) & 1 for j in range(len(rows))]


def disentangle_rebase_matrix(state, qubit, sector):
    """The `P-REBASE` matrix of the |S| = 1 move, or None without the premise.

    Row j0 of the result is the combination c giving e_qubit, where j0 is a
    displayed row through the qubit with c_j0 = 1; every other row through the
    qubit becomes R_i + e_qubit (its support with the qubit removed); the rows
    avoiding the qubit are kept. The matrix is invertible: replacing row j0 by
    c is invertible because c_j0 = 1, and R_i -> R_i + e_qubit adds the new
    row j0 to row i.
    """
    c = unit_combination(state, qubit, sector)
    if c is None:
        return None
    rows = sorted(state.sector_rows(sector), key=lambda row: identifier_rank(row.id))
    touching = [j for j, row in enumerate(rows) if qubit in row.support]
    j0 = next(j for j in touching if c[j])
    matrix = []
    for i in range(len(rows)):
        if i == j0:
            matrix.append(list(c))
        elif i in touching:
            matrix.append([(1 if j == i else 0) ^ c[j] for j in range(len(rows))])
        else:
            matrix.append([1 if j == i else 0 for j in range(len(rows))])
    return matrix


def disentangling_peel(state, qubit, sector):
    """Apply the |S| = 1 move: `P-REBASE` then `E-PEEL` of the row e_qubit.

    Returns ``(rebased, child, operations)``.
    """
    matrix = disentangle_rebase_matrix(state, qubit, sector)
    if matrix is None:
        raise NoDerivation("e_q is not in the span of the displayed %s-rows" % sector)
    rebased = state.rebase(sector, matrix)
    unit = [row for row in rebased.sector_rows(sector) if row.support == (qubit,)]
    child = rebased.peel(qubit, sector, unit[0].id)
    operations = [
        {"op": "P-REBASE", "sector": sector, "matrix": matrix},
        {"op": "E-PEEL", "qubit": qubit, "sector": sector, "row_id": unit[0].id},
    ]
    return rebased, child, operations


def _independent(vectors):
    return rank(vectors) == len(vectors)


def random_css(rng, n, mx, mz, unit_qubit=None):
    """A random well-formed CSS state on Q = {0..n-1}, or None on failure.

    With ``unit_qubit`` set, e_unit_qubit is placed in the X span: the first
    X row is e_unit_qubit plus a random combination of the others.
    """
    full = (1 << n) - 1
    for _ in range(200):
        xs = [rng.randrange(1, full + 1) for _ in range(mx)]
        if unit_qubit is not None and mx >= 1:
            base = 1 << unit_qubit
            for v in xs[1:]:
                if rng.random() < 0.5:
                    base ^= v
            xs[0] = base
        if not _independent(xs) or any(v == 0 for v in xs):
            continue
        orth = [v for v in range(1, full + 1)
                if all(bin(v & x).count("1") % 2 == 0 for x in xs)
                and not in_span(v, xs)]
        if len(orth) < mz:
            continue
        zs = rng.sample(orth, mz)
        if not _independent(zs):
            continue
        if n - mx - mz < 1:
            continue
        rows = []
        for i, v in enumerate(xs):
            rows.append(Row("a%d" % (i + 1), "X",
                            tuple(q for q in range(n) if (v >> q) & 1)))
        for i, v in enumerate(zs):
            rows.append(Row("b%d" % (i + 1), "Z",
                            tuple(q for q in range(n) if (v >> q) & 1)))
        state = CodeState(tuple(range(n)), tuple(rows),
                          frozenset(row.id for row in rows))
        state.validate()
        return state
    return None


def weight_profile(state):
    return {row.sector: sorted(len(r.support) for r in state.sector_rows(row.sector))
            for row in state.rows}


def check_unit_regime(rng, trials):
    """Item 1: the |S| = 1 move preserves k and every distance exactly."""
    checked = graft_refused = 0
    for _ in range(trials):
        n = rng.randint(4, 8)
        mx = rng.randint(1, n - 2)
        mz = rng.randint(0, n - mx - 1)
        q = rng.randrange(n)
        state = random_css(rng, n, mx, mz, unit_qubit=q)
        if state is None or not peel_unit_in_span(state, q, "X"):
            continue
        rebased, child, _ = disentangling_peel(state, q, "X")
        before, after = exact_distances(state), exact_distances(child)
        assert child.k() == state.k(), (state, q)
        for key in ("X", "Z", "d"):
            assert before[key] == after[key], (state, q, key, before, after)
        # No surviving row gains weight: every rebased X row through q lost
        # exactly q, rows avoiding q are kept, and the Z rows avoid q.
        parent_x = {row.id: row for row in state.sector_rows("X")}
        assert all(q not in row.support for row in state.sector_rows("Z"))
        for row in child.sector_rows("X"):
            sources = [r for r in parent_x.values()
                       if set(r.support) - {q} == set(row.support)]
            assert sources, (state, q, row)
        touching = [row.id for row in state.sector_rows("X") if q in row.support]
        try:
            state.graft(q, "X", touching)
        except NoDerivation:
            graft_refused += 1
        else:
            raise AssertionError("E-GRAFT applied under the premise: %r" % (state,))
        checked += 1
    return {"instances": checked, "graft_refused": graft_refused}


def premise_is_needed():
    """Item 2: §4.28's witness, whose peel changes both sector distances."""
    state = CodeState((0, 1, 2), (Row("a1", "X", (0, 1)), Row("b1", "Z", (0, 1, 2))),
                      frozenset(("a1", "b1")))
    child = state.peel(2, "Z", "b1")
    before, after = exact_distances(state), exact_distances(child)
    return {"premise": peel_unit_in_span(state, 2, "Z"),
            "parent": [before["X"], before["Z"]], "child": [after["X"], after["Z"]]}


def two_step_composite(xs, zs, a, b):
    """The |S| = 2 move at the matrix level, with S = {a, b} in the X span.

    ``xs`` and ``zs`` are lists of qubit sets. Returns the child X and Z rows
    on Q minus a (as sets) and, for each surviving row, the parent row it came
    from, or None when S is not in the X span.
    """
    masks = [sum(1 << q for q in r) for r in xs]
    s_mask = (1 << a) | (1 << b)
    if not in_span(s_mask, masks):
        return None
    # Step 1: replace one generator of the subset summing to S by S. The
    # subset is found by elimination; any member works.
    pivots = {}
    for j, v in enumerate(masks):
        combo = 1 << j
        while v:
            top = v.bit_length() - 1
            if top not in pivots:
                pivots[top] = (v, combo)
                break
            pv, pc = pivots[top]
            v ^= pv
            combo ^= pc
    v, combo = s_mask, 0
    while v:
        pv, pc = pivots[v.bit_length() - 1]
        v ^= pv
        combo ^= pc
    j0 = (combo & -combo).bit_length() - 1
    S = {a, b}
    rows = [set(r) for r in xs]
    sources = list(range(len(xs)))
    rows[j0] = set(S)
    # Step 2: add S into every other X row meeting a.
    for i, r in enumerate(rows):
        if i != j0 and a in r:
            rows[i] = r ^ S
    # Step 3: fan-out a -> b. Only S meets a, and it becomes {a}; the Z rows
    # containing b toggle a, which removes it (commutation with S).
    rows[j0] = {a}
    zrows = [set(z) ^ {a} if b in z else set(z) for z in zs]
    assert all(a not in z for z in zrows)
    child_x = [(rows[i], sources[i]) for i in range(len(rows)) if i != j0]
    child_z = [(z, i) for i, z in enumerate(zrows)]
    return child_x, child_z


def _distances_from_sets(n_labels, xs, zs):
    rows = ([Row("a%d" % (i + 1), "X", tuple(sorted(r))) for i, r in enumerate(xs)]
            + [Row("b%d" % (i + 1), "Z", tuple(sorted(r))) for i, r in enumerate(zs)])
    state = CodeState(tuple(n_labels), tuple(rows), frozenset(r.id for r in rows))
    state.validate()
    return state, exact_distances(state)


def check_pair_regime(rng, trials):
    """Item 3: |S| = 2 keeps k and never raises a surviving row's weight."""
    checked = 0
    rose = fell = 0
    examples = {}
    for _ in range(trials):
        n = rng.randint(4, 8)
        mx = rng.randint(1, n - 2)
        mz = rng.randint(0, n - mx - 1)
        state = random_css(rng, n, mx, mz)
        if state is None:
            continue
        xs = [set(r.support) for r in state.sector_rows("X")]
        zs = [set(r.support) for r in state.sector_rows("Z")]
        masks = [sum(1 << q for q in r) for r in xs]
        for a, b in itertools.permutations(range(n), 2):
            if not in_span((1 << a) | (1 << b), masks):
                continue
            if in_span(1 << a, masks):
                continue  # the unit regime, item 1
            result = two_step_composite(xs, zs, a, b)
            child_x, child_z = result
            for row, source in child_x:
                assert len(row) <= len(xs[source]), (xs, zs, a, b)
                assert a not in row
            for row, source in child_z:
                assert len(row) <= len(zs[source])
            labels = [q for q in range(n) if q != a]
            child, after = _distances_from_sets(labels, [r for r, _ in child_x],
                                                [r for r, _ in child_z])
            before = exact_distances(state)
            assert child.k() == state.k()
            if after["d"] is not None and before["d"] is not None:
                if after["d"] > before["d"]:
                    rose += 1
                    examples.setdefault("rose", {"X": [sorted(r) for r in xs],
                                                 "Z": [sorted(r) for r in zs],
                                                 "a": a, "b": b,
                                                 "d": [before["d"], after["d"]]})
                elif after["d"] < before["d"]:
                    fell += 1
                    examples.setdefault("fell", {"X": [sorted(r) for r in xs],
                                                 "Z": [sorted(r) for r in zs],
                                                 "a": a, "b": b,
                                                 "d": [before["d"], after["d"]]})
            checked += 1
    return {"instances": checked, "distance_rose": rose, "distance_fell": fell,
            "examples": examples}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--trials", type=int, default=400)
    parser.add_argument("--seed", type=int, default=797)
    args = parser.parse_args(argv)
    rng = random.Random(args.seed)
    report = {
        "unit_regime": check_unit_regime(rng, args.trials),
        "premise_is_needed": premise_is_needed(),
        "pair_regime": check_pair_regime(rng, args.trials // 4),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
