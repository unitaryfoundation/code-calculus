"""Parent pool management and board-gap prefiltering for multi-parent moves.

Supports pool-level ``E-GLUE`` and pool-driven ``A-CONCAT`` and
``A-PRODUCT`` candidate generation while respecting Tanner
connectivity, check-weight caps, disjoint ``Q``/``used`` relabeling, and
ledger honesty (never raising uncertified lower endpoints).
"""

from __future__ import annotations

from dataclasses import dataclass, field
import json
import os
from typing import Any, Optional

from machine.board import board_entries, point_dominated
from machine.connectivity import is_tanner_connected, tanner_components
from machine.constructors import (
    _state_logical_supports,
    tower_level_data,
)
from machine.intervals import DistanceLedger, Interval, validate_witness
from machine.state import CodeState, IDENTIFIERS, Malformed, NoDerivation, Row


def max_check_weight(state: CodeState) -> int:
    """Maximum stabilizer check weight in ``state`` (0 if no rows)."""
    if not state.rows:
        return 0
    return max(len(r.support) for r in state.rows)


@dataclass
class ParentEntry:
    """A parent ``(state, ledger)`` entry in a :class:`ParentPool`."""

    state: CodeState
    ledger: DistanceLedger
    name: Optional[str] = None
    metadata: dict[str, Any] = field(default_factory=dict)

    def __post_init__(self):
        if not isinstance(self.state, CodeState):
            raise Malformed("ParentEntry.state must be a CodeState")
        self.state.validate()
        if not isinstance(self.ledger, DistanceLedger):
            raise Malformed("ParentEntry.ledger must be a DistanceLedger")


class ParentPool:
    """Collection of parent ``(CodeState, DistanceLedger)`` entries."""

    def __init__(self, entries=None):
        self._entries: list[ParentEntry] = []
        if entries is not None:
            for item in entries:
                self._add_item(item)

    def _add_item(self, item) -> ParentEntry:
        if isinstance(item, ParentEntry):
            self._entries.append(item)
            return item
        if isinstance(item, dict):
            state = item.get("state")
            ledger = item.get("ledger")
            return self.add(
                state,
                ledger,
                name=item.get("name"),
                metadata=dict(item.get("metadata") or {}),
            )
        if isinstance(item, (tuple, list)) and len(item) == 2:
            return self.add(item[0], item[1])
        raise Malformed("pool entry must be a ParentEntry, dict, or (state, ledger) pair")

    def add(
        self,
        state: CodeState,
        ledger: Optional[DistanceLedger] = None,
        *,
        name: Optional[str] = None,
        metadata: Optional[dict[str, Any]] = None,
    ) -> ParentEntry:
        if not isinstance(state, CodeState):
            raise Malformed("pool parent state must be a CodeState")
        state.validate()
        if ledger is None:
            ledger = DistanceLedger(
                Interval(0, None),
                {"X": Interval(0, None), "Z": Interval(0, None)},
            )
        entry = ParentEntry(
            state=state,
            ledger=ledger,
            name=name,
            metadata=dict(metadata or {}),
        )
        self._entries.append(entry)
        return entry

    @property
    def entries(self) -> list[ParentEntry]:
        return list(self._entries)

    def __len__(self) -> int:
        return len(self._entries)

    def __iter__(self):
        return iter(self._entries)

    def connected_entries(self) -> list[ParentEntry]:
        return [e for e in self._entries if is_tanner_connected(e.state)]

    @classmethod
    def from_items(cls, pool_or_items) -> "ParentPool":
        if isinstance(pool_or_items, cls):
            return pool_or_items
        return cls(pool_or_items)


def relabel_disjoint(
    left_state: CodeState,
    right_state: CodeState,
    right_ledger: Optional[DistanceLedger] = None,
):
    """Relabel ``right_state`` so its ``Q`` and ``used`` sets are disjoint
    from ``left_state`` (suitable for ``E-GLUE`` / ``C-DIRECT-SUM``).

    Returns ``(relabeled_state, relabeled_ledger, sigma)``.
    """
    if not isinstance(left_state, CodeState) or not isinstance(right_state, CodeState):
        raise Malformed("relabel_disjoint requires two CodeState inputs")
    next_q = (max(left_state.Q) + 1) if left_state.Q else 0
    sigma = {q: next_q + i for i, q in enumerate(right_state.Q)}

    if set(left_state.used) & set(right_state.used):
        taken = set(left_state.used)
        new_rows = []
        new_used = set()
        id_iter = (ident for ident in IDENTIFIERS if ident not in taken)
        for row in right_state.rows:
            rid = next(id_iter)
            new_used.add(rid)
            new_rows.append(
                Row(rid, row.sector, tuple(sorted(sigma[q] for q in row.support)))
            )
        relabeled_state = CodeState(
            tuple(sorted(sigma[q] for q in right_state.Q)),
            tuple(new_rows),
            frozenset(new_used),
        )
        relabeled_state.validate()
    else:
        relabeled_state = right_state.relabel(sigma)

    relabeled_ledger = None
    if right_ledger is not None:
        if not isinstance(right_ledger, DistanceLedger):
            raise Malformed("right_ledger must be a DistanceLedger")
        relabeled_ledger = DistanceLedger(
            right_ledger.full,
            dict(right_ledger.sector),
            {"X": [], "Z": []},
            list(right_ledger.conditions),
        )
        for side in ("X", "Z"):
            for w in right_ledger.witnesses.get(side, ()):
                mapped = tuple(sorted(sigma[q] for q in w["support"]))
                try:
                    validate_witness(relabeled_state, side, mapped, len(mapped))
                except (NoDerivation, Malformed):
                    continue
                relabeled_ledger.record_witness(
                    relabeled_state,
                    side,
                    mapped,
                    source=w.get("source", "relabeled factor witness"),
                    confidence=w.get("confidence"),
                    trials=w.get("trials"),
                    depth=w.get("depth"),
                )
    return relabeled_state, relabeled_ledger, sigma


def load_board(board=None) -> list[tuple[int, int, int, int]]:
    """Normalize a board snapshot into a list of ``(n, k, d, w)`` tuples.

    Accepts what `machine.board.board_items` reads (``None``, a list of
    entry dicts, a dict with ``entries`` or ``codes`` or from slug to entry,
    a directory of ``*.json`` entries), or one JSON file holding such a
    snapshot.  Stabilizer entries are left out: they cannot dominate a CSS
    candidate.
    """
    if isinstance(board, (str, os.PathLike)) and os.path.isfile(board):
        try:
            with open(board) as fh:
                board = json.load(fh)
        except (OSError, ValueError):
            return []
    return board_entries(board)


def _extract_board_axes(candidate) -> tuple[Optional[int], Optional[int], Optional[int], Optional[int]]:
    if isinstance(candidate, tuple) and len(candidate) == 4:
        return candidate
    if not isinstance(candidate, dict):
        return (None, None, None, None)
    n = candidate.get("n")
    k = candidate.get("k")
    w = candidate.get("w")
    d = candidate.get("d_upper")
    ledger = candidate.get("ledger")
    if d is None and isinstance(ledger, DistanceLedger):
        d = ledger.full.upper if ledger.full.upper is not None else ledger.full.lower
    if d is None:
        d = candidate.get("d")
    return (n, k, d, w)


def _is_board_dominated(axes, board_entries: list[tuple[int, int, int, int]]) -> bool:
    return point_dominated(axes, board_entries)


def board_objective_improvement(candidate_or_params, board=None) -> bool:
    """Whether ``candidate_or_params`` is non-dominated on ``(n, k, d_upper, w)``
    against ``board`` (targets unoccupied or weakly-dominated board cells).

    Never raises uncertified lower endpoints: uses ``d_upper`` (or ``None`` for
    ``+inf``), so even ``d_child <= min(d_A, d_B)`` advances the board when
    ``(n', k', d_upper, w')`` is not dominated by any existing board entry.
    """
    entries = board if isinstance(board, list) and all(isinstance(x, tuple) for x in board) else load_board(board)
    axes = _extract_board_axes(candidate_or_params)
    n, k, _d, w = axes
    if n is None or k is None or w is None:
        return False
    return not _is_board_dominated(axes, entries)


def board_annotation(candidate: dict[str, Any], board=None) -> dict[str, Any]:
    """Annotate ``candidate`` with ``board_dominated``,
    ``board_objective_improvement``, and ``predicted_params`` without raising
    uncertified lower endpoints.
    """
    entries = board if isinstance(board, list) and all(isinstance(x, tuple) for x in board) else load_board(board)
    n, k, d_upper, w = _extract_board_axes(candidate)
    dominated = _is_board_dominated((n, k, d_upper, w), entries)
    annotated = dict(candidate)
    annotated["board_dominated"] = dominated
    annotated["board_objective_improvement"] = not dominated
    annotated["predicted_params"] = {
        "n": n,
        "k": k,
        "d_upper": d_upper,
        "w": w,
    }
    return annotated


def _min_opt(a: Optional[int], b: Optional[int]) -> Optional[int]:
    if a is None:
        return b
    if b is None:
        return a
    return min(a, b)



def predict_glue_params(
    left_state: CodeState,
    left_ledger: DistanceLedger,
    right_state: CodeState,
    right_ledger: DistanceLedger,
    seam_checks=(),
) -> tuple[int, int, Optional[int], int]:
    """Predict ``(n', k', d_upper, w')`` for ``E-GLUE(left, right; seam_checks)``."""
    n_pred = left_state.n() + right_state.n()
    k_pred = max(0, left_state.k() + right_state.k() - len(seam_checks))
    d_upper = _min_opt(left_ledger.full.upper, right_ledger.full.upper)
    seam_w = max((len(sup) for _sec, sup in seam_checks), default=0)
    w_pred = max(max_check_weight(left_state), max_check_weight(right_state), seam_w)
    return (n_pred, k_pred, d_upper, w_pred)


def _sector_product_upper(left_ledger, right_ledger):
    """An upper bound on an `A-PRODUCT`'s distance, or ``None``.

    ``x_A (x) x_B`` is a nontrivial X-logical of weight ``|x_A| |x_B|``, so
    ``d_X <= d_X(A) d_X(B)`` and likewise for Z. (`A-CONCAT` is bounded by
    `_concat_sector_upper`: with ``k_in > 1`` this product is not a bound.)  The child's distance is at
    most the smaller of the sectors that have both upper endpoints.  The
    product of the full distances is not such a bound: factors with
    sector distances (3, 1) and (1, 3) give a child of distance 3, not 1.
    With no sector endpoint on either side, nothing is predicted.
    """
    bounds = []
    for side in ("X", "Z"):
        left = left_ledger.sector[side].upper
        right = right_ledger.sector[side].upper
        if left is not None and right is not None:
            bounds.append(left * right)
    return min(bounds) if bounds else None


def _concat_sector_upper(outer_ledger, level):
    """An upper bound on ``A-CONCAT(outer, inner)``'s distance, or ``None``.

    An outer X-logical ``v`` of weight ``w`` touches at most ``w`` inner
    blocks. On each touched block the outer qubits select a nonzero inner
    logical class ``c`` (one bit per block position), and the least-weight
    vector of that class, ``level["X"][c]``, encodes it. Their union is a
    nontrivial X-logical of the concatenated code, so
    ``d_X <= w * max_{c != 0} level["X"][c]``, and likewise for Z. With
    ``k_in = 1`` the maximum is the inner sector distance. The inner ledger's
    sector distance is not such a factor when ``k_in > 1``: it is the least
    class weight, and the class an outer logical selects can be heavier
    (``A-CONCAT`` of two ``[[12,2,2]]`` ``L-BOOTSTRAP`` codes has ``d = 5``,
    above ``2 * 2``).
    """
    bounds = []
    for side in ("X", "Z"):
        outer = outer_ledger.sector[side].upper
        table = level.get(side) or []
        if outer is not None and len(table) > 1:
            bounds.append(outer * max(table[1:]))
    return min(bounds) if bounds else None


def _concat_witness_upper(outer_state, outer_ledger, level):
    """An upper bound on ``A-CONCAT(outer, inner)``'s distance read from the
    outer ledger's witnesses, or ``None`` if no witness validates.

    Assumes the consecutive grouping: block ``b`` is the outer qubits at
    positions ``b k_in .. (b + 1) k_in - 1`` of ``outer_state.Q``, and the
    ``a``-th qubit of a block encodes inner logical ``a`` (the grouping the
    planner and the compositional search pass to `A-CONCAT`), with the
    default representatives, the dual bases of `tower_level_data`.

    An outer X-witness ``v`` lifts to ``L(v)``, the sum over blocks ``b`` of
    the inner X-representatives ``xs[a]`` for the positions ``a`` of ``v``
    on block ``b``. ``L(v)`` commutes with every child Z-check (the inner
    checks because each ``xs[a]`` is an inner logical; a lifted outer Z-row
    ``L(u)`` because ``<xs[a], duals[a']> = [a == a']`` makes
    ``<L(v), L(u)> = <v, u> = 0``), and it is not an X-stabilizer: some outer
    Z-logical ``u`` has ``<v, u> = 1``, and ``L(u)`` commutes with every
    child X-check while ``<L(v), L(u)> = 1``. On block ``b`` the lift lies in
    the inner class ``c_b`` whose bits are the positions of ``v`` there
    (``_class_index`` tests X-vectors against ``duals``), and swapping it for
    the least-weight vector of that class changes it by an inner
    X-stabilizer, which is a child X-stabilizer. The result is a nontrivial
    X-logical of weight ``sum_b level["X"][c_b]``, so ``d_X`` is at most the
    least such sum over the validated X-witnesses, and likewise for Z (with
    ``duals`` as the representatives and ``xs`` as the class test).
    """
    k_in = level["k_in"]
    place = {label: divmod(i, k_in) for i, label in enumerate(outer_state.Q)}
    best = None
    for side in ("X", "Z"):
        table = level[side]
        for witness in outer_ledger.witnesses.get(side, ()):
            sup = tuple(sorted(witness["support"]))
            try:
                validate_witness(outer_state, side, sup, len(sup))
            except (NoDerivation, Malformed):
                continue
            pattern = {}
            for label in sup:
                block, position = place[label]
                pattern[block] = pattern.get(block, 0) | (1 << position)
            weight = sum(table[c] for c in pattern.values())
            if best is None or weight < best:
                best = weight
    return best


def predict_concat_params(
    outer_state: CodeState,
    outer_ledger: DistanceLedger,
    inner_state: CodeState,
    inner_ledger: DistanceLedger,
) -> Optional[tuple[int, int, Optional[int], int]]:
    """Predict ``(n', k', d_upper, w')`` for ``A-CONCAT(outer, inner)``,
    or ``None`` if ``inner`` has no valid tower level or ``k_in`` does not
    divide ``outer.n()``.

    No ``groups`` is passed: the prediction assumes the consecutive grouping
    ``outer_state.Q[i:i + k_in]`` and the default representatives. ``d_upper``
    is the smaller of the class-weight bound (`_concat_sector_upper`, which
    holds for every grouping) and the witness bound
    (`_concat_witness_upper`, which holds for the consecutive one).
    """
    level = tower_level_data(inner_state)
    if level.get("status") != "computed":
        return None
    k_in = level.get("k_in", 0)
    if k_in <= 0 or outer_state.n() % k_in != 0:
        return None
    blocks = outer_state.n() // k_in
    n_pred = blocks * inner_state.n()
    k_pred = outer_state.k()
    d_upper = _min_opt(_concat_sector_upper(outer_ledger, level),
                       _concat_witness_upper(outer_state, outer_ledger, level))
    rep_weights = [
        int(w).bit_count()
        for side in ("X", "Z")
        for w in level.get("logical_basis", {}).get(side, ())
    ]
    max_rep_w = max(rep_weights, default=inner_state.n())
    w_pred = max(max_check_weight(inner_state), max_check_weight(outer_state) * max_rep_w)
    return (n_pred, k_pred, d_upper, w_pred)


def predict_product_params(
    left_state: CodeState,
    left_ledger: DistanceLedger,
    right_state: CodeState,
    right_ledger: DistanceLedger,
) -> tuple[int, int, Optional[int], int]:
    """Predict ``(n', k', d_upper, w')`` for ``A-PRODUCT(left, right)``."""
    ax = len(left_state.sector_rows("X"))
    az = len(left_state.sector_rows("Z"))
    bx = len(right_state.sector_rows("X"))
    bz = len(right_state.sector_rows("Z"))
    n_pred = az * bx + left_state.n() * right_state.n() + ax * bz
    k_pred = left_state.k() * right_state.k()
    d_upper = _sector_product_upper(left_ledger, right_ledger)
    w_pred = max_check_weight(left_state) + max_check_weight(right_state)
    return (n_pred, k_pred, d_upper, w_pred)


def _factor_supports_for_seam(
    state: CodeState,
    side: str,
    ledger: Optional[DistanceLedger],
    max_enum_dim: int = 8,
) -> list[tuple[int, ...]]:
    sups: list[tuple[int, ...]] = []
    if ledger is not None:
        for w in ledger.witnesses.get(side, ()):
            sup = tuple(sorted(w["support"]))
            try:
                validate_witness(state, side, sup, len(sup))
                sups.append(sup)
            except (NoDerivation, Malformed):
                continue
    if not sups:
        sups = _state_logical_supports(state, side, None, max_enum_dim=max_enum_dim)
    sups.sort(key=lambda s: (len(s), s))
    return sups


def propose_seam_checks(
    left_state: CodeState,
    right_state: CodeState,
    *,
    max_seam_checks: int = 2,
    weight_cap: Optional[int] = None,
    left_ledger: Optional[DistanceLedger] = None,
    right_ledger: Optional[DistanceLedger] = None,
) -> list[list[tuple[str, tuple[int, ...]]]]:
    """Propose bounded-weight cross-cut seam check lists for ``E-GLUE``.

    Each proposed seam check combines a logical support of ``left_state`` with
    a logical support of ``right_state`` in the same sector, guaranteeing
    commutation with all existing checks, independence, and a cross-cut link
    between the two Tanner graphs.
    """
    candidates: list[list[tuple[str, tuple[int, ...]]]] = []
    single_checks: dict[str, list[tuple[int, ...]]] = {"X": [], "Z": []}
    for side in ("X", "Z"):
        l_sups = _factor_supports_for_seam(left_state, side, left_ledger)
        r_sups = _factor_supports_for_seam(right_state, side, right_ledger)
        for ls in l_sups[:2]:
            for rs in r_sups[:2]:
                combined = tuple(sorted(set(ls) | set(rs)))
                if weight_cap is not None and len(combined) > weight_cap:
                    continue
                single_checks[side].append(combined)
                candidates.append([(side, combined)])
                if max_seam_checks >= 2:
                    break
            if single_checks[side]:
                break

    if max_seam_checks >= 2 and single_checks["X"] and single_checks["Z"]:
        xc = single_checks["X"][0]
        zc = single_checks["Z"][0]
        # Pair an X and Z seam check only if they commute (even overlap).
        if len(set(xc) & set(zc)) % 2 == 0:
            candidates.insert(0, [("X", xc), ("Z", zc)])
    return candidates


__all__ = [
    "ParentEntry",
    "ParentPool",
    "max_check_weight",
    "relabel_disjoint",
    "load_board",
    "board_objective_improvement",
    "board_annotation",
    "predict_glue_params",
    "predict_concat_params",
    "predict_product_params",
    "propose_seam_checks",
]
