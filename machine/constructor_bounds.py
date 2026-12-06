"""Opt-in, source-tagged analytical ``constructor_cell`` and bound builders.

Wires sourced analytical distance bounds into ``constructor_specs`` as trusted
``constructor_cell``, ``lower_bounds``, or ``intervals`` inputs for
``DistanceLedger.for_constructed`` and ``machine.planner.plan``.

Boundary (``AGENTS.md`` *Hard rules*, ``spec/JUDGMENT_LAYER.md``):
- Supplied bounds remain trusted, source-tagged inputs checked for shape only.
- Conditions are recorded as ``conditional`` or ``input lower bound``, never
  promoted to ``proved``.
"""

from __future__ import annotations

import copy
from typing import Any, Dict, Iterable, List, Optional, Sequence

from machine.constructors import monomial_distance_formula
from machine.priced_calculus import Malformed

DEFAULT_HGP_SOURCE = (
    "HGP classical-factor distance formula (Tillich-Zemor; "
    "classical distances by exact GF(2) enumeration)"
)
DEFAULT_MONOMIAL_SOURCE = "L-MONOMIAL closed form (Wills, arXiv:2608.24000)"


def _gf2_nullspace(row_masks: Sequence[int], ncols: int) -> List[int]:
    """Basis of ``{v in F_2^ncols : H v = 0}`` as integer bitmasks."""
    pivots: Dict[int, int] = {}
    for raw in row_masks:
        m = raw
        while m:
            lsb = m & -m
            col = lsb.bit_length() - 1
            if col in pivots:
                m ^= pivots[col]
            else:
                pivots[col] = m
                break
    for col in sorted(pivots, reverse=True):
        cm = pivots[col]
        bit = 1 << col
        for other in list(pivots):
            if other != col and (pivots[other] & bit):
                pivots[other] ^= cm
    free_cols = [c for c in range(ncols) if c not in pivots]
    out: List[int] = []
    for fc in free_cols:
        vec = 1 << fc
        fbit = 1 << fc
        for col, cm in pivots.items():
            if cm & fbit:
                vec |= 1 << col
        out.append(vec)
    return out


def _classical_min_distance(matrix: Sequence[Sequence[int]], *, max_cols: int = 20) -> int | str:
    """Exact minimum Hamming weight of ``ker(H) \\ {0}`` over F_2, or ``'inf'``."""
    if not matrix:
        raise Malformed("parity-check matrix must be non-empty")
    ncols = len(matrix[0])
    if ncols == 0:
        return "inf"
    if ncols > max_cols:
        raise Malformed(
            f"matrix has {ncols} columns (> max_cols={max_cols}); supply distance explicitly"
        )
    row_masks = []
    for row in matrix:
        if len(row) != ncols:
            raise Malformed("ragged parity-check matrix")
        mask = 0
        for j, bit in enumerate(row):
            if bit & 1:
                mask |= 1 << j
        row_masks.append(mask)
    basis = _gf2_nullspace(row_masks, ncols)
    if not basis:
        return "inf"
    best = ncols + 1
    k = len(basis)
    for combo in range(1, 1 << k):
        vec = 0
        for i in range(k):
            if (combo >> i) & 1:
                vec ^= basis[i]
        w = vec.bit_count()
        if w < best:
            best = w
            if best == 1:
                break
    return best


def _transpose(matrix: Sequence[Sequence[int]]) -> List[List[int]]:
    if not matrix:
        return []
    ncols = len(matrix[0])
    return [[matrix[r][c] for r in range(len(matrix))] for c in range(ncols)]


def hgp_constructor_cell(
    H1: Sequence[Sequence[int]],
    H2: Sequence[Sequence[int]],
    *,
    d1: Optional[int | str] = None,
    d2: Optional[int | str] = None,
    d1_T: Optional[int | str] = None,
    d2_T: Optional[int | str] = None,
    max_classical_cols: int = 20,
    source: str = DEFAULT_HGP_SOURCE,
) -> Optional[Dict[str, Any]]:
    """Build a source-tagged ``L-HGP`` ``constructor_cell`` (``d_X = min(d2, d1^T)``, ``d_Z = min(d1, d2^T)``).

    Returns ``None`` when either sector has no finite bound (``k = 0`` there),
    since the consumer refuses ``L-HGP`` cells without at least one finite
    bound per sector.
    """
    if not isinstance(source, str) or not source.strip():
        raise Malformed("source must be a non-empty string")
    v_d1 = d1 if d1 is not None else _classical_min_distance(H1, max_cols=max_classical_cols)
    v_d2 = d2 if d2 is not None else _classical_min_distance(H2, max_cols=max_classical_cols)
    v_d1_T = d1_T if d1_T is not None else _classical_min_distance(_transpose(H1), max_cols=max_classical_cols)
    v_d2_T = d2_T if d2_T is not None else _classical_min_distance(_transpose(H2), max_cols=max_classical_cols)
    if (v_d2 == "inf" and v_d1_T == "inf") or (v_d1 == "inf" and v_d2_T == "inf"):
        return None
    return {
        "constructor": "L-HGP",
        "d1": v_d1,
        "d2": v_d2,
        "d1_T": v_d1_T,
        "d2_T": v_d2_T,
        "source": source,
    }


def monomial_lower_bounds(
    m: int,
    delta: Sequence[int],
    gamma: Sequence[int],
    *,
    source: str = DEFAULT_MONOMIAL_SOURCE,
) -> Dict[str, Any]:
    """Build sourced ``lower_bounds`` for ``L-MONOMIAL`` from ``monomial_distance_formula``."""
    if not isinstance(source, str) or not source.strip():
        raise Malformed("source must be a non-empty string")
    val = monomial_distance_formula(m, delta, gamma)
    return {
        "Z": {"value": val, "source": source},
        "d": {"value": val, "source": source},
    }


def pp_scale_intervals(
    *,
    d_lo: int = 0,
    d_hi: Optional[int] = None,
    d_X: Optional[tuple[int, Optional[int]]] = None,
    d_Z: Optional[tuple[int, Optional[int]]] = None,
    source: Optional[str] = None,
) -> Dict[str, Any]:
    """Build a source-tagged ``intervals`` dict for ``PP-SCALE`` (``source`` required)."""
    if not isinstance(source, str) or not source.strip():
        raise Malformed("PP-SCALE intervals require a non-empty caller source")
    out: Dict[str, Any] = {
        "d": {"lower": d_lo, "upper": d_hi, "source": source},
    }
    if d_X is not None:
        out["X"] = {"lower": d_X[0], "upper": d_X[1], "source": source}
    if d_Z is not None:
        out["Z"] = {"lower": d_Z[0], "upper": d_Z[1], "source": source}
    return out


def lifted_product_lower_bounds(
    *,
    d_X: Optional[int] = None,
    d_Z: Optional[int] = None,
    d: Optional[int] = None,
    source: Optional[str] = None,
) -> Dict[str, Any]:
    """Build sourced ``lower_bounds`` for ``L-LIFTED`` (``source`` required)."""
    if not isinstance(source, str) or not source.strip():
        raise Malformed("L-LIFTED lower_bounds require a non-empty caller source")
    out: Dict[str, Any] = {}
    if d_X is not None:
        out["X"] = {"value": d_X, "source": source}
    if d_Z is not None:
        out["Z"] = {"value": d_Z, "source": source}
    if d is not None:
        out["d"] = {"value": d, "source": source}
    elif d_X is not None and d_Z is not None:
        out["d"] = {"value": min(d_X, d_Z), "source": source}
    return out


def enrich_constructor_spec(
    spec: Dict[str, Any],
    *,
    source: Optional[str] = None,
    lift_witnesses: bool = False,
    max_classical_cols: int = 20,
    hgp_distances: Optional[Dict[str, int | str]] = None,
    pp_scale_bounds: Optional[Dict[str, Any]] = None,
    lifted_bounds: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Return a copy of ``spec`` enriched with opt-in sourced analytical bounds.

    Never overwrites existing ``constructor_cell``, ``lower_bounds``, or
    ``intervals`` already present on ``spec``.
    """
    enriched = copy.deepcopy(spec)
    name = enriched.get("constructor")

    if name == "L-HGP" and "constructor_cell" not in enriched:
        hgp_kw = dict(hgp_distances or {})
        cell = hgp_constructor_cell(
            enriched["H1"],
            enriched["H2"],
            max_classical_cols=max_classical_cols,
            source=source or DEFAULT_HGP_SOURCE,
            **hgp_kw,
        )
        if cell is not None:
            enriched["constructor_cell"] = cell
    elif name == "L-MONOMIAL" and "lower_bounds" not in enriched:
        enriched["lower_bounds"] = monomial_lower_bounds(
            enriched["m"],
            enriched["delta"],
            enriched["gamma"],
            source=source or DEFAULT_MONOMIAL_SOURCE,
        )
    elif name == "PP-SCALE" and "intervals" not in enriched and pp_scale_bounds:
        pp_kw = dict(pp_scale_bounds)
        if source is not None and "source" not in pp_kw:
            pp_kw["source"] = source
        enriched["intervals"] = pp_scale_intervals(**pp_kw)
    elif name == "L-LIFTED" and "lower_bounds" not in enriched and lifted_bounds:
        lifted_kw = dict(lifted_bounds)
        if source is not None and "source" not in lifted_kw:
            lifted_kw["source"] = source
        enriched["lower_bounds"] = lifted_product_lower_bounds(**lifted_kw)

    if lift_witnesses and "lift_witnesses" not in enriched:
        enriched["lift_witnesses"] = True
    return enriched


def enrich_constructor_specs(
    specs: Iterable[Dict[str, Any]],
    **kwargs: Any,
) -> List[Dict[str, Any]]:
    """Batch-enrich a sequence of ``constructor_specs``."""
    return [enrich_constructor_spec(spec, **kwargs) for spec in specs]
