"""Finite checks for the family statements.

`spec/OPERATIONAL_SEMANTICS.md` §4.59 settles family-internal transition
completeness for the elementary fragment as follows.

* Lemma 3: a member of the HGP family, or of the lifted family, displays an
  X-row exactly when it displays a Z-row. Proposition 7 concludes that a
  check-free member is joined, inside the family, to check-free members only,
  which refutes the statement for HGP on members with k >= 1 or above any
  size, and for the lifted family.
* The balanced family has no such lemma: the balanced product over Z_2 of
  `[[1], [1]]` (rows exchanged) with `[[1, 1]]` (columns exchanged) has the
  single X-row {0, 1} and no Z-row. Its statement stays open.
* Proposition 8: `concat(O, free({0}))` is `O`, and `product(A, free({0}))`
  is `A`, so those two families are CSS_{>= 1} and CSS_{>= 0}. A double has an
  even number of qubits, so the doubled family is not transition complete.

This script checks those statements on small inputs with the consumer's own
constructors. A finite check can falsify a statement and never proves one:
the derivations are the hand arguments of §4.59, and the family-independent
half of Proposition 7 is `lean/CodeCalculus/FamilyTransitions.lean`.

    python3 machine/experiments/family_transition_checks.py
"""

import itertools
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for path in (ROOT, HERE):
    if path not in sys.path:
        sys.path.insert(0, path)

from machine import constructors  # noqa: E402
from machine.priced_calculus import (  # noqa: E402
    CodeState, Malformed, NoDerivation, Row)

import hgp_transition_search as hgp_search  # noqa: E402


def matrices(m, n):
    for bits in itertools.product((0, 1), repeat=m * n):
        yield [list(bits[i * n:(i + 1) * n]) for i in range(m)]


def sector_counts(state):
    return (len(state.sector_rows("X")), len(state.sector_rows("Z")))


def sectors_together(state):
    """An X-row is displayed exactly when a Z-row is."""
    x_rows, z_rows = sector_counts(state)
    return (x_rows == 0) == (z_rows == 0)


def code_key(state):
    """The state's (n, X row space, Z row space) up to a qubit bijection."""
    position = {q: i for i, q in enumerate(state.Q)}

    def mask(row):
        return sum(1 << position[q] for q in row.support)

    return hgp_search.code_key(
        tuple(range(len(state.Q))),
        frozenset(mask(r) for r in state.sector_rows("X")),
        frozenset(mask(r) for r in state.sector_rows("Z")))


def row_spaces(state):
    def span(masks):
        vectors = {0}
        for m in masks:
            vectors |= {v ^ m for v in vectors}
        return frozenset(vectors)

    return (tuple(state.Q), span(r.mask for r in state.sector_rows("X")),
            span(r.mask for r in state.sector_rows("Z")))


# --- Lemma 3 on small inputs -------------------------------------------------

def hgp_members(n_max):
    """Every `L-HGP` output with at most ``n_max`` qubits."""
    for n1, n2, m1, m2 in itertools.product(range(1, n_max + 1), repeat=4):
        if n1 * n2 + m1 * m2 > n_max:
            continue
        for h1 in matrices(m1, n1):
            for h2 in matrices(m2, n2):
                yield constructors.hypergraph_product(h1, h2)[0]


def algebra_entries(order):
    """Every element of F_2[Z_order], as a list of group elements."""
    elements = [(g,) for g in range(order)]
    for size in range(order + 1):
        for terms in itertools.combinations(elements, size):
            yield list(terms)


def lifted_members(order, n_blocks_max, subgroup=None):
    """Every `L-LIFTED` output over Z_order with at most ``n_blocks_max``
    blocks of qubits, regular or (with ``subgroup``) on cosets."""
    entries = list(algebra_entries(order))
    for n_a, n_b, m_a, m_b in itertools.product((1, 2), repeat=4):
        if n_a * n_b + m_a * m_b > n_blocks_max:
            continue
        for a_flat in itertools.product(entries, repeat=m_a * n_a):
            a = [list(a_flat[i * n_a:(i + 1) * n_a]) for i in range(m_a)]
            for b_flat in itertools.product(entries, repeat=m_b * n_b):
                b = [list(b_flat[i * n_b:(i + 1) * n_b]) for i in range(m_b)]
                yield constructors.lifted_product([order], a, b, subgroup)[0]


def check_sectors_together(members):
    """(members seen, members that break Lemma 3, members with checks and
    k >= 1)."""
    seen = broken = with_checks_and_logicals = 0
    for state in members:
        seen += 1
        if not sectors_together(state):
            broken += 1
        elif state.rows and state.k() >= 1:
            with_checks_and_logicals += 1
    return seen, broken, with_checks_and_logicals


# --- the balanced family -----------------------------------------------------

def involutions(n):
    for perm in itertools.permutations(range(n)):
        if all(perm[perm[i]] == i for i in range(n)):
            yield list(perm)


def equivariant(matrix, rows, cols):
    return all(matrix[rows[a]][cols[i]] == matrix[a][i]
               for a in range(len(matrix)) for i in range(len(matrix[0])))


def balanced_members_z2(side_max=2):
    """Every `L-BALANCED` output over Z_2 with both matrices at most
    ``side_max`` by ``side_max``."""
    sides = range(1, side_max + 1)
    for m1, n1, m2, n2 in itertools.product(sides, repeat=4):
        for r1, c1, r2, c2 in itertools.product(
                list(involutions(m1)), list(involutions(n1)),
                list(involutions(m2)), list(involutions(n2))):
            for h1 in matrices(m1, n1):
                if not equivariant(h1, r1, c1):
                    continue
                for h2 in matrices(m2, n2):
                    if not equivariant(h2, r2, c2):
                        continue
                    yield constructors.balanced_product(
                        (2,), h1, {"rows": [r1], "cols": [c1]},
                        h2, {"rows": [r2], "cols": [c2]})[0]


def css_code_count(n):
    """The number of CSS codes on ``n`` qubits up to a qubit bijection: pairs
    of orthogonal subspaces of F_2^n."""
    vectors = range(1, 1 << n)
    spans = set()
    for size in range(n + 1):
        for basis in itertools.combinations(vectors, size):
            span = {0}
            for b in basis:
                span |= {v ^ b for v in span}
            if len(span) == 1 << size:
                spans.add(frozenset(span))
    keys = set()
    for x_space in spans:
        for z_space in spans:
            if all(bin(x & z).count("1") % 2 == 0
                   for x in x_space for z in z_space):
                keys.add(hgp_search.code_key(
                    tuple(range(n)),
                    frozenset(v for v in x_space if v),
                    frozenset(v for v in z_space if v)))
    return len(keys)


def balanced_one_sector_instance():
    """The balanced member with one X-row and no Z-row."""
    swap = [1, 0]
    keep = [0]
    return constructors.balanced_product(
        (2,), [[1], [1]], {"rows": [swap], "cols": [keep]},
        [[1, 1]], {"rows": [keep], "cols": [swap]})[0]


# --- the expression constructors --------------------------------------------

def random_css(rng, n):
    state = CodeState(tuple(range(n)), (), frozenset())
    for _ in range(3 * n):
        support = tuple(q for q in range(n) if rng.random() < 0.5)
        if not support:
            continue
        try:
            state = state.add_check(rng.choice("XZ"), support)
        except NoDerivation:
            continue
    return state


def check_concat_and_product(trials=80, seed=757):
    """How often `concat(O, free({0}))` and `product(A, free({0}))` have the
    row spaces of their first argument, on its own labels."""
    rng = random.Random(seed)
    free_one = constructors.free_code([0])
    concat_ok = product_ok = 0
    for _ in range(trials):
        state = random_css(rng, rng.randint(1, 5))
        concat = constructors.concatenate(
            state, free_one, [(q,) for q in state.Q])[0]
        product = constructors.css_tensor_product(state, free_one)[0]
        concat_ok += row_spaces(concat) == row_spaces(state)
        product_ok += row_spaces(product) == row_spaces(state)
    return trials, concat_ok, product_ok


def one_qubit_states():
    yield CodeState((0,), (), frozenset())
    for sector, identifier in (("X", "a1"), ("Z", "b1")):
        yield CodeState((0,), (Row(identifier, sector, (0,)),),
                        frozenset((identifier,)))


def doubles_of_one_qubit_states():
    """The codes on two qubits that `A-DOUBLE` gives from a one-qubit state,
    as keys up to a qubit bijection."""
    keys = set()
    for base in one_qubit_states():
        wirings = [{}] + [{row.id: [0]} for row in base.rows]
        for wiring in wirings:
            for conjugate in (False, True):
                try:
                    child = constructors.double_cover(base, wiring,
                                                      conjugate=conjugate)[0]
                except (Malformed, NoDerivation):
                    continue
                keys.add(code_key(child))
    return keys


def run(out=sys.stdout):
    report = {}
    seen, broken, rich = check_sectors_together(hgp_members(6))
    report["hgp"] = {"n_max": 6, "outputs": seen, "break_lemma_3": broken,
                     "with_checks_and_k_at_least_1": rich}
    report["lifted"] = []
    for order, subgroup in ((2, None), (3, None), (2, [(1,)])):
        seen, broken, rich = check_sectors_together(
            lifted_members(order, 2, subgroup))
        report["lifted"].append({
            "group": "Z_%d" % order,
            "cosets_of": None if subgroup is None else "the whole group",
            "outputs": seen, "break_lemma_3": broken,
            "with_checks_and_k_at_least_1": rich})
    balanced = {}
    for state in balanced_members_z2(2):
        balanced.setdefault(len(state.Q), {})[code_key(state)] = \
            sector_counts(state)
    instance = balanced_one_sector_instance()
    report["balanced"] = {
        "group": "Z_2", "side_max": 2,
        "codes_by_n": {n: len(codes) for n, codes in sorted(balanced.items())},
        "css_codes_on_two_qubits": css_code_count(2),
        "codes_with_exactly_one_sector": {
            n: sum(1 for x, z in codes.values() if (x == 0) != (z == 0))
            for n, codes in sorted(balanced.items())},
        "one_sector_instance": {
            "Q": list(instance.Q),
            "rows": [[r.sector, list(r.support)] for r in instance.rows]},
        "status": "open: this enumeration is evidence about the family, "
                  "not a proof or a refutation",
    }
    trials, concat_ok, product_ok = check_concat_and_product()
    report["concat_with_free_one"] = {"trials": trials, "agree": concat_ok}
    report["product_with_free_one"] = {"trials": trials, "agree": product_ok}
    report["doubles_of_one_qubit_states"] = len(doubles_of_one_qubit_states())
    json.dump(report, out, indent=2)
    out.write("\n")
    return report


if __name__ == "__main__":
    run()
