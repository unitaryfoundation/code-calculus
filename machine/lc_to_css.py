"""LC-to-CSS normalization seeder (Wang-Krastanov adapter for ``L-CLIFFORD-IMAGE``).

Implements a complete decision and conversion procedure for single-qubit
(``b = 1``) local-Clifford equivalence to a CSS code (Wang & Krastanov,
arXiv:2610.28737; ``spec/TAXONOMY.md`` §4.4, and a development scan of potential
transformations dated 2026-11-09).

While Wang & Krastanov give a deterministic polynomial-time decision
algorithm, this adapter enforces the single-qubit symplectic constraint
``alpha_j * beta_j = 0`` via unit propagation plus backtracking search
(branching on ``alpha_j = 0`` or ``beta_j = 0`` at violated qubits), so it is
complete but has ``2^n`` worst-case linear solves.

Given a stabilizer code as Pauli strings (or a ``SymplecticCode`` from
``machine.symplectic_calculus``), the adapter:
1. Forms the F_2 linear system expressing that every stabilizer's P-projection
   lies in the stabilizer group (equivalently, ``x'_g . z'_h = 0`` for all
   ``g in S`` and ``h in S^perp``) in the 3n variables
   ``(alpha_j, beta_j, gamma_j)`` parameterizing ``Sp(2, F_2)`` on each qubit.
2. Enforces the single-qubit symplectic constraint ``alpha_j * beta_j = 0``
   by linear constraint propagation and backtracking search.
3. Emits an ``L-CLIFFORD-IMAGE`` constructor specification (``block_size=1``)
   when LC-CSS equivalent, or returns ``None`` cleanly for non-LC-CSS inputs.
"""

from __future__ import annotations

from typing import Any, Dict, List, Optional, Sequence, Tuple

from machine.constructors import clifford_image_code, construct
from machine.priced_calculus import Malformed, NoDerivation

_SINGLE_QUBIT_CLIFFORD: Dict[Tuple[int, int, int], List[List[int]]] = {
    (0, 0, 1): [[1, 0], [0, 1]],  # I
    (0, 0, 0): [[0, 1], [1, 0]],  # H
    (1, 0, 1): [[1, 0], [1, 1]],  # S
    (1, 0, 0): [[1, 1], [1, 0]],  # HS
    (0, 1, 0): [[0, 1], [1, 1]],  # SH
    (0, 1, 1): [[1, 1], [0, 1]],  # HSH
}


def _pauli_to_xz(label: str, n: int) -> Tuple[List[int], List[int]]:
    if not isinstance(label, str) or len(label) != n or any(c not in "IXYZ" for c in label):
        raise Malformed(f"stabilizer must be a Pauli string over IXYZ of length {n}")
    return (
        [1 if c in "XY" else 0 for c in label],
        [1 if c in "ZY" else 0 for c in label],
    )


def _symplectic_inner(u: Tuple[List[int], List[int]], v: Tuple[List[int], List[int]]) -> int:
    ux, uz = u
    vx, vz = v
    return sum((ux[j] & vz[j]) ^ (uz[j] & vx[j]) for j in range(len(ux))) & 1


def _rref_basis(vectors: Sequence[List[int]], width: int) -> List[List[int]]:
    """Return an independent basis (rows in RREF) of ``vectors`` over F_2."""
    pivots: Dict[int, List[int]] = {}
    for raw in vectors:
        row = [b & 1 for b in raw]
        for col in sorted(pivots):
            if row[col]:
                prow = pivots[col]
                row = [a ^ b for a, b in zip(row, prow)]
        first = next((c for c in range(width) if row[c]), None)
        if first is not None:
            pivots[first] = row
    return [pivots[c] for c in sorted(pivots)]


def _nullspace_basis(rows: Sequence[List[int]], width: int) -> List[List[int]]:
    """Return a basis of ``{v in F_2^width : rows @ v = 0}``."""
    pivots: Dict[int, List[int]] = {}
    for raw in rows:
        row = [b & 1 for b in raw]
        for col in sorted(pivots):
            if row[col]:
                prow = pivots[col]
                row = [a ^ b for a, b in zip(row, prow)]
        first = next((c for c in range(width) if row[c]), None)
        if first is not None:
            pivots[first] = row
    # Back-substitute to reduced row echelon form.
    cols = sorted(pivots, reverse=True)
    for col in cols:
        for other_col in pivots:
            if other_col < col and pivots[other_col][col]:
                pivots[other_col] = [
                    a ^ b for a, b in zip(pivots[other_col], pivots[col])
                ]
    free_cols = [c for c in range(width) if c not in pivots]
    basis: List[List[int]] = []
    for fc in free_cols:
        vec = [0] * width
        vec[fc] = 1
        for pcol, prow in pivots.items():
            if prow[fc]:
                vec[pcol] = 1
        basis.append(vec)
    return basis


def _solve_linear_f2(
    equations: Sequence[Tuple[int, int]],
    num_vars: int,
) -> Optional[Tuple[int, List[int]]]:
    """Solve ``A v = b`` over F_2 using bitmask rows ``(mask, rhs)``.

    Returns ``(particular_mask, nullspace_masks)`` or ``None`` if inconsistent.
    """
    pivots: Dict[int, Tuple[int, int]] = {}
    for mask, rhs in equations:
        m = mask
        r = rhs & 1
        while m:
            lsb = m & -m
            col = lsb.bit_length() - 1
            if col in pivots:
                pm, pr = pivots[col]
                m ^= pm
                r ^= pr
            else:
                pivots[col] = (m, r)
                break
        else:
            if r:
                return None

    # Back-substitute so each pivot column has 0 in all other pivot rows.
    for col in sorted(pivots, reverse=True):
        cm, cr = pivots[col]
        bit = 1 << col
        for other in list(pivots):
            if other != col:
                om, orhs = pivots[other]
                if om & bit:
                    pivots[other] = (om ^ cm, orhs ^ cr)

    particular = 0
    for col, (_, cr) in pivots.items():
        if cr:
            particular |= 1 << col

    free_cols = [c for c in range(num_vars) if c not in pivots]
    null_masks: List[int] = []
    for fc in free_cols:
        vec = 1 << fc
        fbit = 1 << fc
        for col, (cm, _) in pivots.items():
            if cm & fbit:
                vec |= 1 << col
        null_masks.append(vec)
    return particular, null_masks


def _valid_alpha_beta(mask: int, n: int) -> bool:
    for j in range(n):
        a = (mask >> (3 * j)) & 1
        b = (mask >> (3 * j + 1)) & 1
        if a and b:
            return False
    return True


def _solve_with_symplectic_constraint(
    equations: List[Tuple[int, int]],
    n: int,
) -> Optional[int]:
    """Find a solution mask to ``equations`` with ``alpha_j & beta_j == 0`` for all ``j``."""
    num_vars = 3 * n
    solved = _solve_linear_f2(equations, num_vars)
    if solved is None:
        return None
    particular, null_masks = solved
    if _valid_alpha_beta(particular, n):
        return particular

    # Find the first qubit j that currently violates alpha_j & beta_j == 0
    # and branch on setting alpha_j = 0 or beta_j = 0.
    for j in range(n):
        a_bit = 1 << (3 * j)
        b_bit = 1 << (3 * j + 1)
        if (particular & a_bit) and (particular & b_bit):
            # Only branch on variables that can actually change in the affine space.
            a_free = any(km & a_bit for km in null_masks)
            b_free = any(km & b_bit for km in null_masks)
            if not a_free and not b_free:
                return None
            if a_free:
                res = _solve_with_symplectic_constraint(equations + [(a_bit, 0)], n)
                if res is not None:
                    return res
            if b_free:
                res = _solve_with_symplectic_constraint(equations + [(b_bit, 0)], n)
                if res is not None:
                    return res
            return None
    return None


def stabilizers_from_symplectic(code: Any) -> Tuple[int, List[str]]:
    """Convert a ``SymplecticState`` (from ``machine.symplectic_calculus``) to ``(n, pauli_strings)``."""
    q_list = list(code.Q)
    n = len(q_list)
    pos = {q: i for i, q in enumerate(q_list)}
    strings: List[str] = []
    for row in code.rows:
        chars = ["I"] * n
        for q in row.x:
            chars[pos[q]] = "X"
        for q in row.z:
            idx = pos[q]
            chars[idx] = "Y" if chars[idx] == "X" else "Z"
        strings.append("".join(chars))
    return n, strings


def _extract_n_and_stabilizers(
    source: Any, n: Optional[int] = None
) -> Tuple[int, List[str]]:
    if hasattr(source, "Q") and hasattr(source, "rows"):
        return stabilizers_from_symplectic(source)
    if not isinstance(source, (list, tuple)):
        raise Malformed("stabilizers must be a list/tuple of Pauli strings or a SymplecticCode")
    stabs = list(source)
    if n is None:
        if not stabs:
            raise Malformed("n must be provided when stabilizers list is empty")
        n = len(stabs[0])
    if isinstance(n, bool) or not isinstance(n, int) or n < 1:
        raise Malformed("n must be a positive integer")
    return n, stabs


def synthesize_lc_cliffords(
    stabilizers: Any,
    *,
    n: Optional[int] = None,
) -> Optional[List[List[List[int]]]]:
    """Decide ``b = 1`` LC-to-CSS equivalence and return per-qubit 2x2 Cliffords, or ``None``.

    Raises ``Malformed`` on invalid Pauli inputs or non-commuting stabilizers.
    """
    n, stabs = _extract_n_and_stabilizers(stabilizers, n=n)
    parsed = [_pauli_to_xz(label, n) for label in stabs]
    for i in range(len(parsed)):
        for j in range(i + 1, len(parsed)):
            if _symplectic_inner(parsed[i], parsed[j]):
                raise Malformed("stabilizer generators do not commute")

    if not parsed:
        return [[[1, 0], [0, 1]] for _ in range(n)]

    # Build S basis in F_2^{2n} and S^perp basis.
    s_vecs = [x + z for x, z in parsed]
    s_basis = _rref_basis(s_vecs, 2 * n)
    symp_dual_rows = [vec[n:] + vec[:n] for vec in s_basis]
    n_basis = _nullspace_basis(symp_dual_rows, 2 * n)

    equations: List[Tuple[int, int]] = []
    for g in s_basis:
        gx, gz = g[:n], g[n:]
        for h in n_basis:
            hx, hz = h[:n], h[n:]
            mask = 0
            rhs = 0
            for j in range(n):
                if gx[j] & hx[j]:
                    mask |= 1 << (3 * j)
                if gz[j] & hz[j]:
                    mask |= 1 << (3 * j + 1)
                if (gx[j] & hz[j]) ^ (gz[j] & hx[j]):
                    mask |= 1 << (3 * j + 2)
                if gz[j] & hx[j]:
                    rhs ^= 1
            if mask or rhs:
                equations.append((mask, rhs))

    sol_mask = _solve_with_symplectic_constraint(equations, n)
    if sol_mask is None:
        return None

    cliffords: List[List[List[int]]] = []
    for j in range(n):
        a = (sol_mask >> (3 * j)) & 1
        b = (sol_mask >> (3 * j + 1)) & 1
        c = (sol_mask >> (3 * j + 2)) & 1
        cliffords.append([list(row) for row in _SINGLE_QUBIT_CLIFFORD[(a, b, c)]])

    # Soundness check through the consumer's own L-CLIFFORD-IMAGE evaluator.
    try:
        clifford_image_code(n, 1, stabs, cliffords)
    except NoDerivation:
        return None
    return cliffords


def is_lc_css(stabilizers: Any, *, n: Optional[int] = None) -> bool:
    """Return ``True`` iff ``stabilizers`` is single-qubit LC-equivalent to a CSS code."""
    return synthesize_lc_cliffords(stabilizers, n=n) is not None


def lc_to_css_spec(stabilizers: Any, *, n: Optional[int] = None) -> Optional[Dict[str, Any]]:
    """Return an ``L-CLIFFORD-IMAGE`` spec (``block_size=1``), or ``None`` if not LC-CSS."""
    n_val, stabs = _extract_n_and_stabilizers(stabilizers, n=n)
    cliffords = synthesize_lc_cliffords(stabs, n=n_val)
    if cliffords is None:
        return None
    return {
        "constructor": "L-CLIFFORD-IMAGE",
        "n": n_val,
        "block_size": 1,
        "stabilizers": stabs,
        "cliffords": cliffords,
    }


def lc_to_css_seed(
    stabilizers: Any,
    *,
    n: Optional[int] = None,
    lower_bounds: Optional[Dict[str, Any]] = None,
    witnesses: Optional[Dict[str, Any]] = None,
) -> Optional[Dict[str, Any]]:
    """Synthesize and construct a CSS ``CodeState`` seed via ``L-CLIFFORD-IMAGE``, or ``None``."""
    spec = lc_to_css_spec(stabilizers, n=n)
    if spec is None:
        return None
    if lower_bounds is not None:
        spec["lower_bounds"] = lower_bounds
    if witnesses is not None:
        spec["witnesses"] = witnesses
    return construct(spec)
