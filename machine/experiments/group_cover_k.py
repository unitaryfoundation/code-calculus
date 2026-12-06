"""Finite checks of the cover dimension laws.

`spec/OPERATIONAL_SEMANTICS.md` §4.60 derives two statements about the
two-block code `twoblock_G(a, b)` of `L-GROUP-ALGEBRA` on a finite abelian
group, read through a surjection of groups `G' -> G`.

* Proposition 1 (free Z_2 cover). For `G = Z_l x Z_m`, `G' = Z_2l x Z_m`, and
  elements `a', b'` of `F_2[G']` with the same exponent supports as `a, b`,
  `k' = k + 2 dim(((a', b') + (1 + x^l)) / (a', b'))`. So `k' >= k`, with
  equality exactly when `1 + x^l` lies in the ideal `(a', b')` of `F_2[G']`.
* Proposition 2 (odd covers of an odd grid). For `l`, `m`, `s` odd and
  `G' = Z_sl x Z_sm`, `k = 2|T|` and `k' = 2|T'|`, where `T` and `T'` are the
  common zeros of the check polynomials on the root grids
  `mu_l x mu_m` and `mu_sl x mu_sm` over the algebraic closure of `F_2`.
  `T` is contained in `T'`, and `Delta Z = T' \\ T` gives
  `k' = k + 2|Delta Z|`.

This script compares both statements with the logical dimension of the
consumer's own constructor (`machine.constructors.two_block_code`, matrix
rank), on fixed instances from the challenge fieldnotes and on random
weight-3 supports. Agreement is evidence about the implementation and the
derivation, never a proof; a disagreement would refute one of them.

    python3 machine/experiments/group_cover_k.py
"""

import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from machine.constructors import two_block_code  # noqa: E402
from machine.gf2 import basis, rank  # noqa: E402


def code_k(orders, a, b):
    """k of `twoblock_G(a, b)` by matrix rank, through the constructor."""
    state, _dropped = two_block_code(list(orders), [list(t) for t in a],
                                     [list(t) for t in b])
    return state.k()


# ---------------------------------------------------------------------------
# Ideals of F_2[Z_N x Z_M], an element encoded as a bitmask over i * M + j.

def _mask(terms, N, M):
    value = 0
    for i, j in terms:
        value ^= 1 << ((i % N) * M + (j % M))
    return value


def _shift(terms, di, dj):
    return [(i + di, j + dj) for i, j in terms]


def ideal_spanning_set(N, M, generators):
    """The F_2-spanning set {g h : g in G, h a generator} of the ideal."""
    return [_mask(_shift(h, di, dj), N, M)
            for h in generators for di in range(N) for dj in range(M)]


def ideal_dim(N, M, generators):
    return rank(ideal_spanning_set(N, M, generators))


def in_ideal(N, M, generators, terms):
    span = basis(ideal_spanning_set(N, M, generators))
    value = _mask(terms, N, M)
    for pivot in sorted(span, reverse=True):
        if (value >> pivot) & 1:
            value ^= span[pivot]
    return value == 0


def free_z2_cover_check(l, m, a, b):
    """Compare Proposition 1 with matrix rank on one base."""
    k = code_k((l, m), a, b)
    k_cover = code_k((2 * l, m), a, b)
    kernel = [(0, 0), (l, 0)]  # 1 + x^l
    base_dim = ideal_dim(2 * l, m, [a, b])
    excess = ideal_dim(2 * l, m, [a, b, kernel]) - base_dim
    member = in_ideal(2 * l, m, [a, b], kernel)
    return {
        "l": l, "m": m, "a": a, "b": b, "k": k, "k_cover": k_cover,
        "one_plus_x_l_in_ideal": member, "excess": excess,
        "law_holds": k_cover == k + 2 * excess,
        "iff_holds": (k_cover == k) == member,
        # the abelian k formula of the card, on the cover
        "card_k_holds": k_cover == 2 * (2 * l * m - base_dim),
    }


# ---------------------------------------------------------------------------
# GF(2^e) and the root grid.

# Primitive polynomials over F_2 (bit i is the coefficient of t^i);
# primitivity is checked at use by the multiplicative order of t.
_PRIMITIVE = {1: 0b11, 2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101,
              6: 0b1000011, 7: 0b10000011, 8: 0b100011101, 9: 0b1000010001,
              10: 0b10000001001, 11: 0b100000000101, 12: 0b1000001010011}


class GF2e:
    def __init__(self, e):
        self.e = e
        self.poly = _PRIMITIVE[e]
        self.order = (1 << e) - 1
        self.exp = [0] * (2 * self.order)
        x = 1
        for i in range(self.order):
            self.exp[i] = x
            x <<= 1
            if x >> e:
                x ^= self.poly
            if x == 1 and i < self.order - 1:
                raise ValueError("t is not primitive for e = %d" % e)
        for i in range(self.order, 2 * self.order):
            self.exp[i] = self.exp[i - self.order]

    def power_of_root(self, N, i):
        """zeta_N^i, with zeta_N = alpha^((2^e - 1) / N)."""
        return self.exp[((self.order // N) * i) % self.order]


def _mult_order_of_two(N):
    if N == 1:
        return 1
    e, x = 1, 2 % N
    while x != 1:
        x = (2 * x) % N
        e += 1
    return e


def common_zeros(N, M, a, b):
    """Points (i, j) of Z_N x Z_M with a(zeta_N^i, zeta_M^j) = b(...) = 0."""
    if N % 2 == 0 or M % 2 == 0:
        raise ValueError("the root grid is used only for odd N and M")
    L = N * M  # zeta_N and zeta_M both live in F_{2^e}, e = ord_{lcm}(2)
    e = _mult_order_of_two(L // _gcd(N, M))
    field = GF2e(e)

    def value(terms, i, j):
        total = 0
        for p, q in terms:
            u = field.power_of_root(N, (p * i) % N)
            v = field.power_of_root(M, (q * j) % M)
            if u == 0 or v == 0:
                raise AssertionError("roots of unity are nonzero")
            total ^= _gf_mul(field, u, v)
        return total

    return {(i, j) for i in range(N) for j in range(M)
            if value(a, i, j) == 0 and value(b, i, j) == 0}


def _gcd(x, y):
    while y:
        x, y = y, x % y
    return x


def _gf_mul(field, u, v):
    # log tables from exp
    if not hasattr(field, "log"):
        field.log = {field.exp[i]: i for i in range(field.order)}
    return field.exp[field.log[u] + field.log[v]]


def odd_cover_check(l, m, a, b, s):
    """Compare Proposition 2 with matrix rank on one odd base and odd s."""
    T = common_zeros(l, m, a, b)
    T_cover = common_zeros(s * l, s * m, a, b)
    # mu_l x mu_m sits in the cover grid at the multiples of s; the base zeros
    # are read there, in the cover's field, so that no choice of primitive
    # root separates the two grids
    embedded = {(i, j) for i, j in T_cover if i % s == 0 and j % s == 0}
    delta = T_cover - embedded
    k = code_k((l, m), a, b)
    k_cover = code_k((s * l, s * m), a, b)
    return {
        "l": l, "m": m, "s": s, "a": a, "b": b, "k": k, "k_cover": k_cover,
        "T": len(T), "T_cover": len(T_cover), "delta_Z": len(delta),
        "base_in_cover": len(embedded) == len(T),
        "spectral_k_holds": k == 2 * len(T) and k_cover == 2 * len(T_cover),
        "law_holds": k_cover == k + 2 * len(delta),
    }


# ---------------------------------------------------------------------------
# Instances.

# Bravyi et al. bases quoted in the challenge fieldnote
# 2026-09-24-bb-doubling-screen.md, with A = x^3 + y + y^2, B = y^3 + x + x^2.
GROSS_A = [(3, 0), (0, 1), (0, 2)]
GROSS_B = [(0, 3), (1, 0), (2, 0)]
NAMED_FREE_Z2 = [
    ("[[72,12,6]] on Z6xZ6 -> [[144,12]]", 6, 6, GROSS_A, GROSS_B),
    ("[[108,8,10]] on Z9xZ6 -> [[216,12]]", 9, 6, GROSS_A, GROSS_B),
]
# [[90,8,10]] of Bravyi et al.: Z15 x Z3, A = x^9 + y + y^2, B = 1 + x^2 + x^7.
NAMED_ODD = [("[[90,8,10]] on Z15xZ3", 15, 3,
              [(9, 0), (0, 1), (0, 2)], [(0, 0), (2, 0), (7, 0)])]


def random_support(rng, l, m, w=3):
    terms = {(0, 0)}
    while len(terms) < w:
        terms.add((rng.randrange(l), rng.randrange(m)))
    return sorted(terms)


def run(samples=200, seed=799, odd_samples=60, named_odd_s=(3,)):
    rng = random.Random(seed)
    named = [dict(free_z2_cover_check(l, m, a, b), name=name)
             for name, l, m, a, b in NAMED_FREE_Z2]
    rows = []
    while len(rows) < samples:
        l, m = rng.randrange(2, 9), rng.randrange(2, 9)
        row = free_z2_cover_check(l, m, random_support(rng, l, m),
                                  random_support(rng, l, m))
        if row["k"] > 0:  # k = 0 bases say little about preservation
            rows.append(row)
    odd_named = [dict(odd_cover_check(l, m, a, b, s), name=name)
                 for name, l, m, a, b in NAMED_ODD for s in named_odd_s]
    odd_rows = []
    while len(odd_rows) < odd_samples:
        l, m = rng.choice((1, 3, 5)), rng.choice((3, 5))
        s = 3  # keeps ord_{lcm}(2) inside the table of primitive polynomials
        row = odd_cover_check(l, m, random_support(rng, l, m),
                              random_support(rng, l, m), s)
        if row["k_cover"] > 0:
            odd_rows.append(row)
    free = named + rows
    odd = odd_named + odd_rows
    return {
        "free_z2": {
            "cases": len(free),
            "k_preserved": sum(r["k"] == r["k_cover"] for r in free),
            "k_grows": sum(r["k"] < r["k_cover"] for r in free),
            "law_failures": [r for r in free if not r["law_holds"]],
            "iff_failures": [r for r in free if not r["iff_holds"]],
            "card_failures": [r for r in free if not r["card_k_holds"]],
            "named": named,
        },
        "odd_cover": {
            "cases": len(odd),
            "dimension_static": sum(r["delta_Z"] == 0 for r in odd),
            "k_grows": sum(r["delta_Z"] > 0 for r in odd),
            "law_failures": [r for r in odd if not r["law_holds"]
                             or not r["spectral_k_holds"]
                             or not r["base_in_cover"]],
            "named": odd_named,
        },
    }


if __name__ == "__main__":
    report = run()
    print(json.dumps(report, indent=2, default=str))
    bad = (report["free_z2"]["law_failures"] + report["free_z2"]["iff_failures"]
           + report["free_z2"]["card_failures"]
           + report["odd_cover"]["law_failures"])
    sys.exit(1 if bad else 0)
