"""Finite checks for the seamless gluing regime.

`spec/TAXONOMY.md` §2.10 records how union-layout fusion (shared data qubits,
no added seam checks) relates to the admitted `E-GLUE` transition. This
script checks the four statements that record rests on, with the consumer's
own transitions and constructors.

1. `E-GLUE` with an empty seam list is `C-DIRECT-SUM`: the same qubits, rows
   in order, and `used`. Then k is additive and each distance is the minimum
   of the factor distances.
2. Union-layout fusion of two planar patches of width a, stacked along a
   shared smooth row of a data qubits, is the planar patch of the union
   region. Two k = 1 patches give k = 1, not 2, and the X-distance grows
   with the height, so for a = 3 and unit heights the full distance is 3,
   above the factor minimum 2. The issue's reading of the zero-seam regime as
   logical-preserving (k = k_A + k_B, d = min(d_A, d_B)) therefore fails for
   union-layout fusion.
3. Identifying the shared qubits and keeping every factor row (`A-PUSHOUT`
   along the free code on the shared row) is refused: a factor's star at a
   seam vertex anticommutes with the other factor's face at that vertex.
   Union-layout fusion replaces those stars by joint stars, so it is a
   deformation of the factor displays, not a qubit identification alone.
4. The union patch is reached from the direct sum by an elementary word:
   puncture the second factor's copy of the shared row, delete the first
   factor's seam stars, re-add the punctured faces on the surviving copy, and
   add the joint stars. `E-SPLIT` with R empty is inapplicable to the union
   patch at the cut of the first factor's qubits, because the seam faces and
   joint stars cross it, and no split restores n_A + n_B qubits.

A finite check can falsify a statement and never proves one.

    python3 machine/experiments/seamless_glue_checks.py
"""

import itertools
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from machine.constructors import free_code, pushout_code  # noqa: E402
from machine.gf2 import in_span  # noqa: E402
from machine.priced_calculus import (  # noqa: E402
    CodeState, NoDerivation, Row)


def sector_distance(state, sector):
    """Least weight of a sector logical, by enumeration; None when k = 0."""
    opposite = "Z" if sector == "X" else "X"
    same = [row.mask for row in state.sector_rows(sector)]
    other = [row.mask for row in state.sector_rows(opposite)]
    labels = list(state.Q)
    for weight in range(1, len(labels) + 1):
        for support in itertools.combinations(labels, weight):
            mask = 0
            for q in support:
                mask |= 1 << q
            if any(bin(mask & o).count("1") % 2 for o in other):
                continue
            if not in_span(mask, same):
                return weight
    return None


def distances(state):
    dx = sector_distance(state, "X")
    dz = sector_distance(state, "Z")
    full = None if dx is None else min(dx, dz)
    return {"X": dx, "Z": dz, "full": full}


class Patch:
    """Planar patch on a width-a, height-b grid of faces.

    Qubits are the horizontal edges h(i, j), 0 <= i < a, 0 <= j <= b, and the
    vertical edges v(i, j) with 0 < i < a, 0 <= j < b (left and right sides
    rough). Z-rows are the faces, X-rows the stars of the vertices (i, j) with
    0 < i < a. Rows j0 and j0 + b are the smooth bottom and top sides.
    """

    def __init__(self, a, b, j0=0, labels=None):
        self.a, self.b, self.j0 = a, b, j0
        edges = ([("h", i, j) for j in range(j0, j0 + b + 1) for i in range(a)]
                 + [("v", i, j) for j in range(j0, j0 + b)
                    for i in range(1, a)])
        self.labels = dict(labels or {})
        nxt = max(self.labels.values(), default=-1) + 1
        for edge in edges:
            if edge not in self.labels:
                self.labels[edge] = nxt
                nxt += 1
        self.edges = edges

    def face(self, i, j):
        support = [("h", i, j), ("h", i, j + 1)]
        if i > 0:
            support.append(("v", i, j))
        if i + 1 < self.a:
            support.append(("v", i + 1, j))
        return support

    def star(self, i, j):
        support = [("h", i - 1, j), ("h", i, j)]
        if j > self.j0:
            support.append(("v", i, j - 1))
        if j < self.j0 + self.b:
            support.append(("v", i, j))
        return support

    def faces(self):
        return [(i, j) for j in range(self.j0, self.j0 + self.b)
                for i in range(self.a)]

    def vertices(self):
        return [(i, j) for j in range(self.j0, self.j0 + self.b + 1)
                for i in range(1, self.a)]

    def support(self, edges):
        return tuple(sorted(self.labels[e] for e in edges))

    def state(self, prefix):
        """The patch's state; row identifiers ``prefix`` 1, 2, ... in the
        order faces then stars, recorded in ``self.row_id``."""
        keyed = ([(("z", i, j), "Z", self.face(i, j)) for i, j in self.faces()]
                 + [(("x", i, j), "X", self.star(i, j))
                    for i, j in self.vertices()])
        self.row_id = {key: "%s%d" % (prefix, pos + 1)
                       for pos, (key, _, _) in enumerate(keyed)}
        rows = [Row(self.row_id[key], sector, self.support(edges))
                for key, sector, edges in keyed]
        st = CodeState(tuple(sorted(self.labels[e] for e in self.edges)),
                       tuple(rows), frozenset(r.id for r in rows))
        st.validate()
        return st


def check_empty_glue_is_direct_sum(trials=60, seed=798):
    """Statement 1 on random small disjoint pairs."""
    rng = random.Random(seed)
    checked = 0
    for _ in range(trials):
        pair = []
        for side, offset in (("a", 0), ("b", 6)):
            n = rng.randint(1, 5)
            q = tuple(range(offset, offset + n))
            state = CodeState(q, (), frozenset())
            for _ in range(rng.randint(0, 4)):
                sector = rng.choice("XZ")
                support = tuple(sorted(rng.sample(q, rng.randint(1, n))))
                try:
                    state = state.add_check(sector, support)
                except NoDerivation:
                    pass
            # Rename identifiers into the a- and b-blocks of the fixed
            # enumeration so the two used sets are disjoint.
            rename = {r.id: "%s%d" % (side, pos + 1)
                      for pos, r in enumerate(state.rows)}
            state = CodeState(state.Q, tuple(Row(rename[r.id], r.sector, r.support)
                                             for r in state.rows),
                              frozenset(rename.values()))
            pair.append(state)
        left, right = pair
        glued = left.glue(right, [])
        summed = CodeState.direct_sum(left, right)
        if (glued.Q, glued.rows, glued.used) != (summed.Q, summed.rows, summed.used):
            return {"checked": checked, "mismatch": (left, right)}
        if glued.k() != left.k() + right.k():
            return {"checked": checked, "k_mismatch": (left, right)}
        dl, dr, dg = distances(left), distances(right), distances(glued)
        for key in ("X", "Z"):
            vals = [d for d in (dl[key], dr[key]) if d is not None]
            want = min(vals) if vals else None
            if dg[key] != want:
                return {"checked": checked, "d_mismatch": (left, right, key)}
        checked += 1
    return {"checked": checked}


def fusion_instance(a=3, b1=1, b2=1):
    """Statement 2: the union patch of two stacked patches."""
    lower = Patch(a, b1)
    upper = Patch(a, b2, j0=b1)  # its own labels: disjoint from ``lower``
    upper_shift = max(lower.labels.values()) + 1
    upper.labels = {e: q + upper_shift for e, q in upper.labels.items()}
    shared = [("h", i, b1) for i in range(a)]
    union_labels = dict(lower.labels)
    union_labels.update({e: q for e, q in upper.labels.items()
                         if e not in union_labels})
    union = Patch(a, b1 + b2, labels=union_labels)
    sa, sb, su = lower.state("a"), upper.state("b"), union.state("c")
    return {"lower": lower, "upper": upper, "union": union, "shared": shared,
            "states": (sa, sb, su)}


def parameters(state):
    d = distances(state)
    return {"n": state.n(), "k": state.k(), "dX": d["X"], "dZ": d["Z"],
            "d": d["full"]}


def naive_identification_refused(inst):
    """Statement 3: A-PUSHOUT along the shared row keeps both seam stars."""
    lower, upper, shared = inst["lower"], inst["upper"], inst["shared"]
    sa, sb, _ = inst["states"]
    sub = free_code(tuple(range(len(shared))))
    psi1 = {s: lower.labels[e] for s, e in enumerate(shared)}
    psi2 = {s: upper.labels[e] for s, e in enumerate(shared)}
    try:
        pushout_code(sa, sb, sub, psi1, psi2)
    except NoDerivation as exc:
        return str(exc)
    return None


def elementary_word(inst):
    """Statement 4: direct sum, then puncture, delete, and add."""
    lower, upper, union, shared = (inst["lower"], inst["upper"], inst["union"],
                                   inst["shared"])
    sa, sb, su = inst["states"]
    state = CodeState.direct_sum(sa, sb)
    word = ["direct_sum"]
    for e in shared:
        state = state.puncture(upper.labels[e])
        word.append("puncture(%d)" % upper.labels[e])
    b1 = lower.b
    for i in range(1, lower.a):
        rid = lower.row_id[("x", i, b1)]
        state = state.delete_check(rid)
        word.append("delete(%s)" % rid)
    for i in range(union.a):
        state = state.add_check("Z", union.support(union.face(i, b1)))
        word.append("add(Z, face(%d, %d))" % (i, b1))
    for i in range(1, union.a):
        state = state.add_check("X", union.support(union.star(i, b1)))
        word.append("add(X, star(%d, %d))" % (i, b1))

    # Both displays are independent, so equal counts and one inclusion give
    # equal row spaces in each sector.
    same_rows = all(
        len(state.sector_rows(s)) == len(su.sector_rows(s))
        and all(in_span(r.mask, [x.mask for x in su.sector_rows(s)])
                for r in state.sector_rows(s))
        for s in "XZ")
    return {"word": word[1:], "same_qubits": set(state.Q) == set(su.Q),
            "same_row_spaces": same_rows, "state": state}


def split_with_empty_r(inst):
    """Statement 4, second half: E-SPLIT with R empty on the union patch."""
    lower = inst["lower"]
    su = inst["states"][2]
    lower_q = sorted(lower.labels.values())
    try:
        su.split(lower_q, [])
        refused = False
    except NoDerivation:
        refused = True
    return {"refused": refused, "crossing": len(su.crossing_rows(lower_q))}


def run(out=sys.stdout):
    report = {"empty_glue_is_direct_sum": check_empty_glue_is_direct_sum()}
    inst = fusion_instance()
    sa, sb, su = inst["states"]
    report["fusion"] = {"lower": parameters(sa), "upper": parameters(sb),
                        "union": parameters(su), "shared": len(inst["shared"])}
    report["pushout_refusal"] = naive_identification_refused(inst)
    word = elementary_word(inst)
    report["elementary_word"] = {k: v for k, v in word.items() if k != "state"}
    report["split_empty_r"] = split_with_empty_r(inst)
    json.dump(report, out, indent=2, default=str)
    out.write("\n")
    return report


if __name__ == "__main__":
    run()
