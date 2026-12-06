"""Consumer-side layout provider: synthesize an honest 2D layout.

**EXPERIMENTAL / NOT ADMITTED:** This module is experimental ledger-side
tooling with no default planner path. Nothing here is an admitted calculus
rule or obligation discharge; synthesized layouts are checked by
``machine.layout.layout_is_honest`` just like any hand-supplied layout.

The constructor cells of ``spec/JUDGMENT_LAYER.md`` §2d.5 (``L-HGP``,
``L-LIFTED``, ``L-BALANCED``, ``L-TANNER``, ``L-PAIR-PARTITION``, ...) carry the
interaction radius only under a *supplied* honest layout, and the binary cells
(``C-DIRECT-SUM``, ``E-GLUE``) need a supplied merged layout. This module
supplies one. It is **ledger-side tooling**: it reads a state's displayed rows
and returns a layout beside the state. It never builds, alters, or compares
states -- ``C = (Q, X, Z, pres, used)`` and ``≡`` are untouched -- and a
synthesized layout enters every cell exactly as a hand-supplied one would,
through the same exact honesty check (``machine.layout.layout_is_honest``).

The pipeline follows the three stages that He & Brun, *Constructively
Embedding Quantum Error-Correcting Codes* (arXiv:2611.33389v1), describe for
Tanner-graph embedding:

1. **Continuous embedding** of the displayed Tanner graph's qubits in the
   plane: spectral embedding (the two lowest non-trivial eigenvectors of the
   qubit graph's Laplacian), classical multidimensional scaling of the
   Tanner-graph shortest-path distances, a Fruchterman-Reingold spring
   layout (after Appendix D, on the qubit adjacency graph), or -- as the
   paper's graph-blind control -- the type-stratified ``blind`` seed, which
   carries no graph information.
2. **Grid assignment** onto integer sites of a rectilinear grid, at most
   ``layers`` qubits per site, by a rank-preserving column/row packing.
3. **Refinement** by deterministic first-improvement moves and swaps that
   lower ``(r^2, sum of squared row diameters)``.

Path routing (after the paper's third stage) is implemented for both the
rectilinear and octilinear lattices: each displayed row's ancilla is placed
after the fact, ignoring occupancy, at the row's coordinate-wise lower median
(L1-optimal star centre) for rectilinear routing, or at the row's Chebyshev
star centre for octilinear routing, and every qubit-ancilla pair is routed
along a canonical shortest path. From those paths the provider reports the
paper's proxy-metric formulas as auxiliary metadata: the total grid distance
``W`` (sum of endpoint distances), the communication lower bound ``LB``
(``2W`` minus two per edge; the paper's Eq. 8), the footprint ``F`` (distinct
sites occupied by placed qubits or routed paths), the congestion lower bound
``ParLB`` (``2*max(edge load, node load)``), and the SWAP upper bound
``UB = 2W``. Because this provider places data qubits only (with up to
``layers`` per site) and places checks at row medians rather than assigning
checks their own sites, these quantities are this repository's definitions
and are not claimed to coincide with the paper's Tanner-graph metrics.

The paper's congestion-aware A* baseline (Appendix G.3: per-step cost ``1 +
kappa * edge load + beta * 1_bend`` against the L1 heuristic, one pass in
a fixed endpoint order, no rerouting, box enlarged by five sites) is
implemented as the ``*_astar`` metric variants. It is an *ablation
comparison*, never a better layout: detouring trades congestion against
footprint and path length, which is the paper's own finding. Above
``ASTAR_MAX_N`` qubits the A* search is skipped and those proxies read
``None``, with ``provenance["astar_routed"] = False``. These are layout proxies in the
sense of He & Brun Appendix H: they are not validated hardware costs, and the
provider claims no optimality.

What is and is not claimed. The returned layout is a *witness*: its honesty,
planarity, radius and ``W`` are recomputed exactly from integer coordinates.
Nothing is claimed about optimality -- a smaller radius may exist for the same
code -- and the radius is a property of the pair (state, layout), never of the
state alone (``spec/VOCABULARY.md``, *interaction radius*). The procedure is
deterministic: the same display and parameters give the same layout.

Label invariance. ``provide_layout`` runs the pipeline on the state relabeled
into a canonical qubit order (``canonical_qubit_order``: color refinement on
the displayed Tanner graph with individualization, independent of qubit
labels, row identifiers and row order) and maps the coordinates back. So
relabeling the qubits (``P-RELABEL``) gives the same metrics, and the same
layout up to an automorphism of the displayed rows: the qubit ``sigma(q)``
sits where some image of ``q`` under such an automorphism sat. This is exact
whenever the canonical search finishes within ``CANONICAL_LEAF_BUDGET``
leaves (``provenance["canonical_order"] == "exact"``); otherwise it falls back
to a refinement order with label tie-breaks (``"refined"``), which is
deterministic but invariant only up to those ties. The A* pair order reads
endpoint sites, never labels, so the A* proxies of a fixed layout are
invariant too.
"""

import argparse
import copy
import heapq
import itertools
import json
import math
import random
from collections import Counter, deque
from fractions import Fraction

from machine.layout import (
    interaction_radius_squared,
    layout_is_honest,
    locality_class,
    radius_nearest_decimal,
)
from machine.state import IDENTIFIERS, CodeState, Row

PROVIDER_NAME = "machine.layout_provider"
PROVIDER_SOURCE = (
    "three-stage embedding after He & Brun, arXiv:2611.33389v1: "
    "continuous embedding, grid assignment, "
    "refinement, and path routing; reports the paper's proxy-metric formulas "
    "(W, LB, F, ParLB, UB, plus octilinear and A* ablation variants) applied to "
    "this provider's layout (checks placed at row medians, not assigned sites), "
    "and its graph-blind (type-stratified) control")
METHODS = ("spectral", "mds", "spring", "blind")

# Lanczos steps used for an embedding; the Ritz pairs of the smallest (or
# largest) eigenvalues converge first, so far fewer steps than ``n`` suffice
# for a layout seed. The value only affects the seed, never a verdict.
LANCZOS_STEPS = 80

# The congestion-aware A* baseline (He & Brun Appendix G.3) routes every
# (row, qubit) pair by its own search, so its cost grows with the number of
# pairs times the search box. Above this qubit count the provider reports the
# A* proxies as ``None`` and says so in provenance, rather than stalling; the
# shortest-path proxies are always computed and are the primary ones.
ASTAR_MAX_N = 600
# A* parameters of the paper's Fig. 8 baseline: congestion weight kappa = 1,
# bend penalty beta = 2, and the bounding box of the placed vertices enlarged
# by five sites on each side.
ASTAR_KAPPA = 1.0
ASTAR_BETA = 2.0
ASTAR_DETOUR = 5
# Leaves the canonical-order search (``canonical_qubit_order``) may visit
# before it falls back to the first leaf. Below the budget the provider's
# output is exactly invariant under qubit relabeling; above it, only up to
# the ties colour refinement leaves. Provenance records which held.
CANONICAL_LEAF_BUDGET = 2000


# ---------------------------------------------------------------------------
# The displayed Tanner graph
# ---------------------------------------------------------------------------

def _supports(state):
    return [tuple(row.support) for row in state.rows]


def qubit_graph(state):
    """The qubit adjacency of the displayed Tanner graph, with multiplicities.

    Two qubits are adjacent when some displayed row contains both; the weight
    counts those rows. Returns ``{q: {p: weight}}`` over ``state.Q``.
    """
    graph = {q: {} for q in state.Q}
    for support in _supports(state):
        for index, left in enumerate(support):
            for right in support[index + 1:]:
                graph[left][right] = graph[left].get(right, 0) + 1
                graph[right][left] = graph[right].get(left, 0) + 1
    return graph


def tanner_distances(state):
    """Shortest-path distances between qubits in the displayed Tanner graph.

    The Tanner graph is bipartite (qubits and displayed rows), so the distance
    between two qubits is twice the number of rows on a shortest path. Pairs
    in different components get one more than the largest finite distance,
    so that classical MDS sees a finite, separated metric.
    """
    qubits = list(state.Q)
    graph = qubit_graph(state)
    finite = {}
    largest = 0
    for source in qubits:
        seen = {source: 0}
        queue = deque([source])
        while queue:
            node = queue.popleft()
            for neighbour in graph[node]:
                if neighbour not in seen:
                    seen[neighbour] = seen[node] + 2
                    queue.append(neighbour)
        finite[source] = seen
        largest = max([largest] + list(seen.values()))
    gap = largest + 2
    return [[finite[a].get(b, gap) for b in qubits] for a in qubits]


# ---------------------------------------------------------------------------
# Canonical qubit order (label invariance)
# ---------------------------------------------------------------------------

class _CanonicalBudgetExceeded(Exception):
    pass


def _refine_colors(colors, rows, incident):
    """Split qubit color classes until each is stable under row signatures.

    The same color refinement as ``machine.planner._refine_qubit_colors``
    (duplicated here because the planner imports this module): colors are
    ranks of signatures built from colors and incidence only, never from
    qubit labels, and each signature leads with the old color, so refinement
    splits classes without reordering them. ``rows`` is a list of
    ``(sector, support)`` over qubit indices and ``incident[i]`` the row
    indices touching qubit ``i``.
    """
    while True:
        row_sigs = [(sector, tuple(sorted(colors[i] for i in support)))
                    for sector, support in rows]
        sigs = [(colors[i], tuple(sorted(row_sigs[r] for r in incident[i])))
                for i in range(len(colors))]
        rank_of = {sig: rank for rank, sig in enumerate(sorted(set(sigs)))}
        refined = [rank_of[sig] for sig in sigs]
        if len(rank_of) == len(set(colors)):
            return refined
        colors = refined


def canonical_qubit_order(state, *, leaf_budget=None):
    """A canonical order of ``state.Q`` that depends only on the code.

    Returns ``(order, exact)``: ``order`` lists ``state.Q`` so that the
    relabeling ``order[i] -> i`` sends the displayed rows to a form (sorted
    ``(sector, support)`` pairs) that depends only on the rows up to qubit
    relabeling, never on the labels or on row identifiers and row order.
    The search is individualization-refinement, as in
    ``machine.planner._exact_canonical_form``: qubits are partitioned by
    label-independent color refinement on the displayed Tanner graph, a
    non-trivial class is individualized member by member, and the least
    resulting form wins. Branches are pruned when two members are twins
    (identical incident rows, so swapping them fixes the rows) or lie in one
    orbit of the automorphisms found at equal leaves that fix the current
    prefix. Classes made only of mutual twins are ordered by label, which
    cannot change the form.

    Exactness has a cost bound: when the search would visit more than
    ``leaf_budget`` leaves (default ``CANONICAL_LEAF_BUDGET``), it stops and
    returns the first leaf -- refinement with the least-label member
    individualized at each level -- with ``exact = False``. That order is
    still deterministic but is label-independent only up to the ties the
    refinement could not split.
    """
    if leaf_budget is None:
        leaf_budget = CANONICAL_LEAF_BUDGET
    leaf_budget = max(1, leaf_budget)
    qubits = list(state.Q)
    n = len(qubits)
    index = {q: i for i, q in enumerate(qubits)}
    rows = [(row.sector, tuple(index[q] for q in row.support)) for row in state.rows]
    incident = [[] for _ in range(n)]
    for r, (_, support) in enumerate(rows):
        for i in support:
            incident[i].append(r)
    twin_class = {}
    twin = [twin_class.setdefault(tuple(incident[i]), len(twin_class))
            for i in range(n)]

    def cells_of(colors):
        cells = {}
        for i, color in enumerate(colors):
            cells.setdefault(color, []).append(i)
        return cells

    def open_cells(cells):
        return sorted(color for color, cell in cells.items()
                      if len(cell) > 1 and len({twin[i] for i in cell}) > 1)

    def leaf_labeling(colors):
        # Every remaining non-trivial cell is a twin class: order it by label.
        position = [0] * n
        cursor = 0
        cells = cells_of(colors)
        for color in sorted(cells):
            for i in cells[color]:
                position[i] = cursor
                cursor += 1
        return position

    def form_of(position):
        return tuple(sorted((sector, tuple(sorted(position[i] for i in support)))
                            for sector, support in rows))

    best = None  # (form, position)
    automorphisms = []
    leaves = 0
    first = None

    def orbit_root(parent, i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def search(colors, prefix):
        nonlocal best, leaves, first
        cells = cells_of(colors)
        targets = open_cells(cells)
        if not targets:
            if leaves >= leaf_budget:
                raise _CanonicalBudgetExceeded()
            leaves += 1
            position = leaf_labeling(colors)
            if first is None:
                first = position
            form = form_of(position)
            if best is None or form < best[0]:
                best = (form, position)
            elif form == best[0]:
                inverse = [0] * n
                for i, p in enumerate(best[1]):
                    inverse[p] = i
                automorphisms.append([inverse[position[i]] for i in range(n)])
            return
        tried = []
        for v in cells[targets[0]]:
            if any(twin[u] == twin[v] for u in tried):
                continue
            stabilizer = [g for g in automorphisms if all(g[p] == p for p in prefix)]
            if stabilizer and tried:
                parent = list(range(n))
                for g in stabilizer:
                    for i in range(n):
                        a, b = orbit_root(parent, i), orbit_root(parent, g[i])
                        if a != b:
                            parent[a] = b
                if any(orbit_root(parent, u) == orbit_root(parent, v) for u in tried):
                    continue
            tried.append(v)
            child = [2 * color + 1 for color in colors]
            child[v] -= 1
            search(_refine_colors(child, rows, incident), prefix + [v])

    exact = True
    try:
        search(_refine_colors([0] * n, rows, incident), [])
        position = best[1] if best is not None else []
    except _CanonicalBudgetExceeded:
        exact = False
        position = first
    order = [None] * n
    for i, p in enumerate(position):
        order[p] = qubits[i]
    return order, exact


def _canonical_state(state, order):
    """``state`` relabeled along ``order[i] -> i``, rows in canonical order.

    Rows are sorted by ``(sector, relabeled support)`` and renamed to the
    first identifiers of the fixed enumeration, so neither row identifiers
    nor row order survive. The result is a working copy for the provider;
    it is never returned or compared as a state.
    """
    position = {q: i for i, q in enumerate(order)}
    keyed = sorted((row.sector, tuple(sorted(position[q] for q in row.support)))
                   for row in state.rows)
    rows = tuple(Row(IDENTIFIERS[i], sector, support)
                 for i, (sector, support) in enumerate(keyed))
    return CodeState(tuple(range(len(order))), rows,
                     frozenset(row.id for row in rows))


# ---------------------------------------------------------------------------
# Stage 1: continuous embedding (pure Python, deterministic)
# ---------------------------------------------------------------------------

def _dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def _jacobi_eigen(matrix):
    """Eigenpairs of a small symmetric matrix by cyclic Jacobi rotations."""
    size = len(matrix)
    a = [list(row) for row in matrix]
    v = [[1.0 if i == j else 0.0 for j in range(size)] for i in range(size)]
    for _ in range(100):
        off = sum(a[i][j] ** 2 for i in range(size) for j in range(size) if i != j)
        if off < 1e-22:
            break
        for p in range(size):
            for q in range(p + 1, size):
                if abs(a[p][q]) < 1e-300:
                    continue
                theta = (a[q][q] - a[p][p]) / (2 * a[p][q])
                t = math.copysign(1.0, theta) / (abs(theta) + math.sqrt(theta * theta + 1))
                c = 1 / math.sqrt(t * t + 1)
                s = t * c
                for k in range(size):
                    akp, akq = a[k][p], a[k][q]
                    a[k][p] = c * akp - s * akq
                    a[k][q] = s * akp + c * akq
                for k in range(size):
                    apk, aqk = a[p][k], a[q][k]
                    a[p][k] = c * apk - s * aqk
                    a[q][k] = s * apk + c * aqk
                for k in range(size):
                    vkp, vkq = v[k][p], v[k][q]
                    v[k][p] = c * vkp - s * vkq
                    v[k][q] = s * vkp + c * vkq
    values = [a[i][i] for i in range(size)]
    vectors = [[v[k][i] for k in range(size)] for i in range(size)]
    return values, vectors


def _lanczos_extreme(matvec, size, count, *, largest, deflate_constant):
    """``count`` extreme eigenvectors of a symmetric operator, by Lanczos.

    Full reorthogonalization keeps the basis orthonormal. With
    ``deflate_constant`` the all-ones direction is projected out throughout
    (the Laplacian's trivial eigenvector, or MDS's double-centring kernel).
    Fewer than ``count`` vectors are returned when the reachable subspace is
    smaller. The start vector comes from a fixed seed, so the result is
    deterministic.
    """
    if size == 0:
        return []
    constant = [1 / math.sqrt(size)] * size if deflate_constant else None

    def orthogonalize(vector, basis):
        for _ in range(2):
            if constant is not None:
                shift = _dot(vector, constant)
                vector = [x - shift * c for x, c in zip(vector, constant)]
            for b in basis:
                shift = _dot(vector, b)
                vector = [x - shift * y for x, y in zip(vector, b)]
        return vector

    generator = random.Random(666)
    start = orthogonalize([generator.uniform(-1, 1) for _ in range(size)], [])
    norm = math.sqrt(_dot(start, start))
    if norm < 1e-12:
        return []
    basis = [[x / norm for x in start]]
    alphas, betas = [], []
    steps = min(LANCZOS_STEPS, size)
    while True:
        current = basis[-1]
        image = matvec(current)
        alphas.append(_dot(image, current))
        image = orthogonalize(image, basis)
        beta = math.sqrt(_dot(image, image))
        if len(basis) >= steps or beta < 1e-10:
            break
        betas.append(beta)
        basis.append([x / beta for x in image])
    m = len(basis)
    tridiagonal = [[0.0] * m for _ in range(m)]
    for i in range(m):
        tridiagonal[i][i] = alphas[i]
        if i + 1 < m:
            tridiagonal[i][i + 1] = tridiagonal[i + 1][i] = betas[i]
    values, vectors = _jacobi_eigen(tridiagonal)
    order = sorted(range(m), key=lambda i: (-values[i] if largest else values[i], i))
    result = []
    for index in order[:count]:
        coefficients = vectors[index]
        ritz = [sum(coefficients[j] * basis[j][i] for j in range(m)) for i in range(size)]
        result.append((values[index], ritz))
    return result


def spectral_embedding(state):
    """Planar seed from the qubit graph's two lowest non-trivial Laplacian modes.

    Returns ``{q: (x, y)}`` floats. A missing mode (tiny or edgeless graphs)
    is read as a zero coordinate; the grid assignment breaks every tie by
    label, so the seed only orders qubits.
    """
    qubits = list(state.Q)
    index = {q: i for i, q in enumerate(qubits)}
    graph = qubit_graph(state)
    neighbours = [[(index[p], w) for p, w in sorted(graph[q].items())] for q in qubits]
    degree = [sum(w for _, w in row) for row in neighbours]

    def laplacian(vector):
        return [degree[i] * vector[i] - sum(w * vector[j] for j, w in neighbours[i])
                for i in range(len(qubits))]

    modes = _lanczos_extreme(laplacian, len(qubits), 2, largest=False,
                             deflate_constant=True)
    return _seed_from_modes(qubits, modes)


def mds_embedding(state):
    """Planar seed by classical MDS of the Tanner-graph qubit distances.

    Classical (Torgerson) scaling: the two leading eigenvectors of
    ``B = -1/2 J D^2 J``, each scaled by the square root of its eigenvalue.
    Dense, so ``O(n^2)`` per Lanczos step; prefer ``spectral`` for large codes.
    """
    qubits = list(state.Q)
    size = len(qubits)
    distances = tanner_distances(state)
    squared = [[float(d * d) for d in row] for row in distances]
    row_mean = [sum(row) / size for row in squared] if size else []
    total_mean = sum(row_mean) / size if size else 0.0
    gram = [[-0.5 * (squared[i][j] - row_mean[i] - row_mean[j] + total_mean)
             for j in range(size)] for i in range(size)]

    def apply(vector):
        return [_dot(row, vector) for row in gram]

    modes = _lanczos_extreme(apply, size, 2, largest=True, deflate_constant=True)
    scaled = [(value, [x * math.sqrt(max(value, 0.0)) for x in vector])
              for value, vector in modes]
    return _seed_from_modes(qubits, scaled)


def spring_embedding(state):
    """Planar seed by Fruchterman-Reingold spring layout (after He & Brun Appendix D).

    Runs Fruchterman-Reingold on the qubit adjacency graph of the displayed
    Tanner graph (``k = 1/sqrt(n)``, ``n`` the number of qubits) rather than on
    the full Tanner graph (where the paper uses ``k = 1/sqrt(|V_T|)``). Uses
    a standalone deterministic implementation (``random.Random(42)``, initial
    positions in ``[-1, 1]^2``, 50 iterations, linear temperature schedule)
    rather than the paper's library routine, so coordinates differ from the
    paper's at the same seed. Returns ``{q: (x, y)}`` floats, centered and
    rescaled so the largest coordinate magnitude is 1.
    """
    qubits = list(state.Q)
    n = len(qubits)
    if n == 0:
        return {}
    index = {q: i for i, q in enumerate(qubits)}
    graph = qubit_graph(state)
    # unique undirected edges
    edges = []
    seen = set()
    for q in qubits:
        for p in graph[q]:
            key = tuple(sorted((q, p)))
            if key not in seen:
                seen.add(key)
                edges.append(key)
    # initial positions
    rng = random.Random(42)
    pos = [[rng.uniform(-1.0, 1.0), rng.uniform(-1.0, 1.0)] for _ in range(n)]
    if n == 1:
        pos = [[0.0, 0.0]]
    k = 1.0 / math.sqrt(n) if n > 0 else 1.0
    iterations = 50
    temp = 1.0
    temp_min = 0.01
    for it in range(iterations):
        # forces
        force = [[0.0, 0.0] for _ in range(n)]
        # repulsion between all pairs
        for i in range(n):
            for j in range(i + 1, n):
                dx = pos[i][0] - pos[j][0]
                dy = pos[i][1] - pos[j][1]
                dist = math.hypot(dx, dy) + 1e-9
                # repulsive magnitude k^2 / dist, direction away
                mag = (k * k) / dist
                fx = (dx / dist) * mag
                fy = (dy / dist) * mag
                force[i][0] += fx
                force[i][1] += fy
                force[j][0] -= fx
                force[j][1] -= fy
        # attraction along edges
        for (u, v) in edges:
            i, j = index[u], index[v]
            dx = pos[j][0] - pos[i][0]
            dy = pos[j][1] - pos[i][1]
            dist = math.hypot(dx, dy) + 1e-9
            mag = (dist * dist) / k
            fx = (dx / dist) * mag
            fy = (dy / dist) * mag
            force[i][0] += fx
            force[i][1] += fy
            force[j][0] -= fx
            force[j][1] -= fy
        # move with temperature cap
        t = temp - (temp - temp_min) * (it / max(1, iterations - 1))
        for i in range(n):
            fx, fy = force[i]
            disp = math.hypot(fx, fy)
            if disp > 0:
                scale = min(disp, t) / disp
                pos[i][0] += fx * scale
                pos[i][1] += fy * scale
    # center and rescale
    mx = sum(p[0] for p in pos) / n
    my = sum(p[1] for p in pos) / n
    for p in pos:
        p[0] -= mx
        p[1] -= my
    maxcoord = max(max(abs(p[0]), abs(p[1])) for p in pos) or 1.0
    if maxcoord < 1e-12:
        maxcoord = 1.0
    for p in pos:
        p[0] /= maxcoord
        p[1] /= maxcoord
    return {q: (pos[i][0], pos[i][1]) for i, q in enumerate(qubits)}


def _seed_from_modes(qubits, modes):
    columns = [vector for _, vector in modes]
    while len(columns) < 2:
        columns.append([0.0] * len(qubits))
    # Fix each mode's sign so that the result does not depend on the sign the
    # eigensolver happened to return: the first non-negligible entry is positive.
    fixed = []
    for column in columns:
        lead = next((x for x in column if abs(x) > 1e-9), 1.0)
        fixed.append([x if lead > 0 else -x for x in column])
    return {q: (fixed[0][i], fixed[1][i]) for i, q in enumerate(qubits)}


def blind_embedding(state):
    """Graph-blind control seed: He & Brun's type-stratified baseline (App. G.1).

    Positions depend only on the qubit labels, never on the Tanner graph, so it
    tests whether graph awareness matters. The paper stratifies by vertex type
    (data vertices on ``y = 0``, XX-checks on ``y = 1``, ZZ-checks on ``y =
    -1``), each row label-ordered at unit spacing, then centers and rescales so
    the larger coordinate range equals one. This provider's seed covers qubits
    only -- the ancilla site is read off each support later, from the qubits --
    so the stratification has a single stratum and degenerates to label order:
    sorted qubit ``i`` sits at the centered position of ``x = i`` with the same
    centering and rescaling. Same grid assignment and refinement as every other
    method, so the comparison isolates the seed, as the paper's does.
    """
    qubits = sorted(state.Q)
    if not qubits:
        return {}
    span = max(len(qubits) - 1, 1)
    half = (len(qubits) - 1) / 2.0
    return {q: ((i - half) / span, 0.0) for i, q in enumerate(qubits)}


# ---------------------------------------------------------------------------
# Stage 2: grid assignment
# ---------------------------------------------------------------------------

def grid_side(n, layers, slack=1):
    """Side of the square grid: the least side whose capacity holds ``n``, plus slack."""
    if n == 0:
        return 0
    sites = -(-n // layers)
    return math.isqrt(sites - 1) + 1 + slack


def grid_assignment(seed, layers, side):
    """Pack a continuous seed onto a ``side x side`` grid, at most ``layers`` per site.

    Rank-preserving: qubits are sorted by ``x`` (ties by ``y``, then label)
    into ``side`` columns of near-equal size, and each column is sorted by
    ``y`` and spread over the ``side`` rows. A column holds at most
    ``ceil(n / side) <= side * layers`` qubits, and a row of a column at most
    ``ceil(k / side) <= layers``, so the packing respects the occupancy cap
    by construction. Returns ``{q: (column, row)}`` integer sites.
    """
    qubits = sorted(seed, key=lambda q: (seed[q][0], seed[q][1], q))
    n = len(qubits)
    if n == 0:
        return {}
    if n > side * side * layers:
        raise ValueError("grid of side %d cannot hold %d qubits at %d per site"
                         % (side, n, layers))
    sites = {}
    for column in range(side):
        chunk = qubits[column * n // side:(column + 1) * n // side]
        chunk.sort(key=lambda q: (seed[q][1], seed[q][0], q))
        k = len(chunk)
        for t, q in enumerate(chunk):
            sites[q] = (column, t * side // k)
    return sites


# ---------------------------------------------------------------------------
# Stage 3: refinement
# ---------------------------------------------------------------------------

def _diameter_squared_int(sites, support):
    widest = 0
    points = [sites[q] for q in support]
    for i, (x1, y1) in enumerate(points):
        for x2, y2 in points[i + 1:]:
            span = (x1 - x2) ** 2 + (y1 - y2) ** 2
            if span > widest:
                widest = span
    return widest


def refine(state, sites, layers, side, *, passes=4, window=2):
    """Deterministic first-improvement refinement of a grid assignment.

    The objective is the pair ``(r^2, sum of squared row diameters)``,
    compared lexicographically and computed exactly on integer sites. A
    qubit is offered every site within Chebyshev distance ``window`` of the
    rounded centroid of its row-neighbours; it moves there when the site has
    room, or swaps with an occupant otherwise, whenever the objective strictly
    drops. Occupancy never exceeds ``layers``. Stops after ``passes`` passes
    or at the first pass with no improvement. Returns the new sites.
    """
    sites = dict(sites)
    supports = _supports(state)
    rows_of = {q: [] for q in state.Q}
    for index, support in enumerate(supports):
        for q in support:
            rows_of[q].append(index)
    graph = qubit_graph(state)
    diameters = [_diameter_squared_int(sites, s) for s in supports]
    histogram = Counter(diameters)
    total = sum(diameters)
    occupants = {}
    for q, site in sites.items():
        occupants.setdefault(site, []).append(q)

    def objective(hist, tot):
        return (max(hist) if hist else 0, tot)

    def trial(moved):
        """Objective after applying ``moved`` ({q: new site}), and the changes."""
        affected = sorted({r for q in moved for r in rows_of[q]})
        old = {q: sites[q] for q in moved}
        sites.update(moved)
        fresh = {r: _diameter_squared_int(sites, supports[r]) for r in affected}
        sites.update(old)
        hist = histogram.copy()
        tot = total
        for r, value in fresh.items():
            hist[diameters[r]] -= 1
            if hist[diameters[r]] == 0:
                del hist[diameters[r]]
            hist[value] += 1
            tot += value - diameters[r]
        return objective(hist, tot), fresh, hist, tot

    for _ in range(passes):
        improved = False
        for q in sorted(state.Q):
            if not graph[q]:
                continue
            here = objective(histogram, total)
            cx = round(sum(sites[p][0] for p in graph[q]) / len(graph[q]))
            cy = round(sum(sites[p][1] for p in graph[q]) / len(graph[q]))
            candidates = sorted(
                (x, y)
                for x in range(max(0, cx - window), min(side, cx + window + 1))
                for y in range(max(0, cy - window), min(side, cy + window + 1))
                if (x, y) != sites[q])
            for target in candidates:
                residents = occupants.get(target, [])
                options = []
                if len(residents) < layers:
                    options.append({q: target})
                options.extend({q: target, other: sites[q]} for other in sorted(residents))
                accepted = None
                for moved in options:
                    score, fresh, hist, tot = trial(moved)
                    if score < here:
                        accepted = (moved, fresh, hist, tot)
                        break
                if accepted is None:
                    continue
                moved, fresh, hist, tot = accepted
                for p, site in moved.items():
                    occupants[sites[p]].remove(p)
                    if not occupants[sites[p]]:
                        del occupants[sites[p]]
                for p, site in moved.items():
                    sites[p] = site
                    occupants.setdefault(site, []).append(p)
                for r, value in fresh.items():
                    diameters[r] = value
                histogram, total = hist, tot
                improved = True
                break
        if not improved:
            break
    return sites


# ---------------------------------------------------------------------------
# Metrics and the provider entry point
# ---------------------------------------------------------------------------

def total_grid_distance(state, sites):
    """Rectilinear total grid distance ``W`` of a layout (this module's definition).

    For each displayed row, the L1 distance from every support qubit to the
    row's coordinate-wise lower median, summed over rows. The lower median of
    integers is an integer site and minimizes the L1 star length, so ``W`` is
    the least total rectilinear wire length with one ancilla per row placed on
    the grid, ignoring ancilla site occupancy. Exact for integer sites.
    """
    total = 0
    for support in _supports(state):
        if not support:
            continue
        xs = sorted(sites[q][0] for q in support)
        ys = sorted(sites[q][1] for q in support)
        mx, my = xs[(len(xs) - 1) // 2], ys[(len(ys) - 1) // 2]
        total += sum(abs(sites[q][0] - mx) + abs(sites[q][1] - my) for q in support)
    return total


def _canonical_manhattan_path(source, target):
    """Canonical shortest path from ``source`` to ``target`` on the rectilinear lattice.

    Axes are corrected in fixed order (x, then y), matching He & Brun Appendix F.3.
    Returns a list of sites including both endpoints; a single site when the
    endpoints coincide.
    """
    path = [source]
    current = source
    sx, sy = source
    tx, ty = target
    step = 1 if tx > sx else -1
    while current[0] != tx:
        current = (current[0] + step, current[1])
        path.append(current)
    step = 1 if ty > sy else -1
    while current[1] != ty:
        current = (current[0], current[1] + step)
        path.append(current)
    return path


def _row_ancilla_site(support, sites):
    """Lower-median site for a displayed row's ancilla (L1-optimal star centre)."""
    xs = sorted(sites[q][0] for q in support)
    ys = sorted(sites[q][1] for q in support)
    return (xs[(len(xs) - 1) // 2], ys[(len(ys) - 1) // 2])


def _row_ancilla_site_octilinear(support, sites):
    """Integer Chebyshev star centre for a displayed row's ancilla.

    Minimizes sum of L_inf distances over integer sites (mx, my) by taking
    medians in rotated coordinates u = x + y, v = x - y, and checking the four
    parity-compatible neighbours when u_med and v_med have opposite parity.
    """
    us = sorted(sites[q][0] + sites[q][1] for q in support)
    vs = sorted(sites[q][0] - sites[q][1] for q in support)
    u_med = us[(len(us) - 1) // 2]
    v_med = vs[(len(vs) - 1) // 2]
    if (u_med + v_med) % 2 == 0:
        return ((u_med + v_med) // 2, (u_med - v_med) // 2)
    candidates = sorted(
        ((u + v) // 2, (u - v) // 2)
        for u, v in ((u_med - 1, v_med), (u_med + 1, v_med),
                     (u_med, v_med - 1), (u_med, v_med + 1))
    )
    return min(
        candidates,
        key=lambda c: sum(max(abs(sites[q][0] - c[0]), abs(sites[q][1] - c[1]))
                          for q in support),
    )


def _routed_paths(state, sites, ancilla_fn, path_fn):
    """Routed qubit-ancilla paths for the displayed rows under given ancilla/path rules."""
    paths = []
    for support in _supports(state):
        if not support:
            continue
        ancilla = ancilla_fn(support, sites)
        for q in support:
            paths.append(path_fn(sites[q], ancilla))
    return paths


def _footprint_of_paths(state, sites, paths):
    """Distinct sites used by placed qubits or routed paths."""
    occupied = {tuple(sites[q]) for q in state.Q}
    for path in paths:
        for site in path:
            occupied.add(tuple(site))
    return len(occupied)


def _congestion_parlb_of_paths(paths):
    """Congestion proxy ``ParLB = 2*max(edge load, node load)`` from routed paths."""
    edge_load = Counter()
    node_load = Counter()
    for path in paths:
        for site in path:
            node_load[tuple(site)] += 1
        for index in range(len(path) - 1):
            edge = tuple(sorted((tuple(path[index]), tuple(path[index + 1]))))
            edge_load[edge] += 1
    edge_lb = max(edge_load.values()) if edge_load else 0
    node_lb = max(node_load.values()) if node_load else 0
    return 2 * max(edge_lb, node_lb)


def routed_paths(state, sites):
    """Routed qubit-ancilla paths for the displayed rows (rectilinear).

    Returns a list of paths, one per (row, qubit) pair, each a list of sites.
    """
    return _routed_paths(state, sites, _row_ancilla_site, _canonical_manhattan_path)


def footprint(state, sites):
    """Footprint ``F`` (paper's formula applied to this provider's rectilinear layout)."""
    return _footprint_of_paths(state, sites, routed_paths(state, sites))


def congestion_parlb(state, sites):
    """Congestion proxy ``ParLB = 2*max(edge load, node load)`` (rectilinear, paper's formula applied to this provider's layout)."""
    return _congestion_parlb_of_paths(routed_paths(state, sites))


# ---------------------------------------------------------------------------
# Stage 3, baseline router: congestion-aware A* (He & Brun Appendix G.3)
# ---------------------------------------------------------------------------

def _astar_congestion(source, target, box, edge_load, kappa, beta):
    """One A* search on the rectilinear ``box``, with the paper's edge cost.

    Per-step cost is ``1 + kappa * edge load + beta * 1_bend`` against the L1
    heuristic, so every step costs at least one and the heuristic is
    admissible. One state per site rather than per site and incoming direction,
    so with ``beta > 0`` the result is a heuristic, not an exact minimum -- the
    paper's own caveat. ``edge_load`` is the current load of each routed edge,
    mutated by the caller as paths are committed. Returns the path as a list of
    sites including both endpoints, or ``None`` when either endpoint lies
    outside the box.
    """
    lo, hi = box
    if not (lo[0] <= source[0] <= hi[0] and lo[1] <= source[1] <= hi[1]):
        return None
    if not (lo[0] <= target[0] <= hi[0] and lo[1] <= target[1] <= hi[1]):
        return None
    if source == target:
        return [source]

    def h(site):
        return abs(site[0] - target[0]) + abs(site[1] - target[1])

    counter = itertools.count()
    best_g = {source: 0}
    came = {source: None}
    heap = [(h(source), 0, next(counter), source, None)]
    while heap:
        f, g, _, site, prev = heapq.heappop(heap)
        if g != best_g.get(site, g):
            continue  # superseded by a better path found since this entry
        if site == target:
            path = []
            cursor = site
            while cursor is not None:
                path.append(cursor)
                cursor = came[cursor]
            path.reverse()
            return path
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nxt = (site[0] + dx, site[1] + dy)
            if not (lo[0] <= nxt[0] <= hi[0] and lo[1] <= nxt[1] <= hi[1]):
                continue
            edge = tuple(sorted((site, nxt)))
            bend = 0
            if prev is not None and (dx, dy) != (site[0] - prev[0], site[1] - prev[1]):
                bend = 1
            ng = g + 1 + kappa * edge_load.get(edge, 0) + beta * bend
            if ng < best_g.get(nxt, math.inf):
                best_g[nxt] = ng
                came[nxt] = site
                heapq.heappush(heap, (ng + h(nxt), ng, next(counter), nxt, site))
    return None


def _pair_order(state, sites):
    """The (row, qubit) pairs in a fixed order read off the layout, not the labels.

    The paper routes the edges one at a time in a fixed lexicographic order of
    their endpoints. Here the endpoints of a displayed row's edge are the
    row's ancilla site and the qubit's site, so pairs are ordered by
    ``(ancilla site, qubit site)``, compared as integer coordinates. Qubit
    labels and row identifiers never enter the order, so relabeling the
    qubits together with their sites leaves every A* proxy unchanged. Pairs
    with equal keys have the same source and target and so are routed
    identically whichever comes first; the stable sort keeps them in display
    order.
    """
    pairs = []
    for row in state.rows:
        support = tuple(row.support)
        if not support:
            continue
        ancilla = _row_ancilla_site(support, sites)
        for q in support:
            pairs.append(((tuple(ancilla), tuple(sites[q])), q, ancilla))
    pairs.sort(key=lambda item: item[0])
    return pairs


def routed_paths_astar(state, sites, *, kappa=ASTAR_KAPPA, beta=ASTAR_BETA,
                       detour=ASTAR_DETOUR):
    """Congestion-aware A* routing of the displayed rows (rectilinear).

    Edges are routed one at a time in a single pass, in lexicographic order of
    their endpoint sites ``(ancilla site, qubit site)`` (``_pair_order``),
    without rerouting earlier paths; each search is
    restricted to the bounding box of the placed qubit sites enlarged by
    ``detour`` sites on each side. Every earlier edge keeps its load, so a
    later pair detours around it when the penalty beats the extra length: the
    paper's trade of congestion (``ParLB``) against footprint and path length.
    Returns a list of paths, one per (row, qubit) pair, each a list of sites
    including both endpoints.
    """
    placed = [tuple(sites[q]) for q in state.Q]
    if not placed:
        return []
    xs = [site[0] for site in placed]
    ys = [site[1] for site in placed]
    box = ((min(xs) - detour, min(ys) - detour), (max(xs) + detour, max(ys) + detour))
    edge_load = {}
    paths = []
    for _, q, ancilla in _pair_order(state, sites):
        source = tuple(sites[q])
        path = _astar_congestion(source, tuple(ancilla), box, edge_load, kappa, beta)
        if path is None:
            path = _canonical_manhattan_path(source, tuple(ancilla))
        for index in range(len(path) - 1):
            edge = tuple(sorted((path[index], path[index + 1])))
            edge_load[edge] = edge_load.get(edge, 0) + 1
        paths.append(path)
    return paths


def footprint_astar(state, sites):
    """Footprint ``F`` under congestion-aware A* routing (this provider's layout)."""
    return _footprint_of_paths(state, sites, routed_paths_astar(state, sites))


def congestion_parlb_astar(state, sites):
    """Congestion proxy ``ParLB`` under congestion-aware A* routing (this provider's layout)."""
    return _congestion_parlb_of_paths(routed_paths_astar(state, sites))


def routed_length_astar(state, sites):
    """Total routed length of the A* paths: the sum over pairs of ``len - 1``."""
    return sum(len(path) - 1 for path in routed_paths_astar(state, sites))


def _canonical_octilinear_path(source, target):
    """Canonical shortest path on the octilinear lattice (Chebyshev metric).

    Each step moves along the sign vector of the remaining offset, so every
    nonzero coordinate shrinks by one per step (He & Brun Appendix F.3).
    """
    path = [source]
    current = source
    while current != target:
        nx = current[0] + (1 if target[0] > current[0] else (-1 if target[0] < current[0] else 0))
        ny = current[1] + (1 if target[1] > current[1] else (-1 if target[1] < current[1] else 0))
        current = (nx, ny)
        path.append(current)
    return path


def total_grid_distance_octilinear(state, sites):
    """Octilinear total grid distance (Chebyshev star length) of a layout."""
    total = 0
    for support in _supports(state):
        if not support:
            continue
        mx, my = _row_ancilla_site_octilinear(support, sites)
        total += sum(max(abs(sites[q][0] - mx), abs(sites[q][1] - my)) for q in support)
    return total


def routed_paths_octilinear(state, sites):
    """Routed qubit-ancilla paths for the displayed rows (octilinear)."""
    return _routed_paths(state, sites, _row_ancilla_site_octilinear,
                         _canonical_octilinear_path)


def footprint_octilinear(state, sites):
    """Octilinear footprint ``F`` (this provider's layout)."""
    return _footprint_of_paths(state, sites, routed_paths_octilinear(state, sites))


def congestion_parlb_octilinear(state, sites):
    """Octilinear congestion proxy ``ParLB = 2*max(edge load, node load)`` (this provider's layout)."""
    return _congestion_parlb_of_paths(routed_paths_octilinear(state, sites))


def _build_candidate(state, *, layers, method, slack, passes, window):
    """Build one layout candidate for a given slack; return ``(sites, side, key)``.

    The objective is unchanged across methods, so a method comparison (the
    paper's within-stage ablation) isolates the seed alone; the graph-blind
    ``blind`` method is the paper's stage-1 control under the same objective.
    """
    seed = (spectral_embedding(state) if method == "spectral"
            else mds_embedding(state) if method == "mds"
            else spring_embedding(state) if method == "spring"
            else blind_embedding(state))
    side = grid_side(state.n(), layers, slack)
    sites = grid_assignment(seed, layers, side)
    if passes:
        sites = refine(state, sites, layers, side, passes=passes, window=window)
    # objective: (r^2, sum squared diameters, footprint, parlb, W)
    coordinates = [list(sites[q]) for q in state.Q]
    index = {q: i for i, q in enumerate(state.Q)}
    radius_squared = interaction_radius_squared(
        coordinates, [[index[q] for q in s] for s in _supports(state)])
    sq_diam = sum(_diameter_squared_int(sites, s) for s in _supports(state))
    rect_paths = routed_paths(state, sites)
    F = _footprint_of_paths(state, sites, rect_paths)
    ParLB = _congestion_parlb_of_paths(rect_paths)
    W = total_grid_distance(state, sites)
    key = (radius_squared, sq_diam, F, ParLB, W)
    return sites, side, key


def _finalize_layout(state, sites, layers, provenance):
    """Validate honesty and package coordinates, provenance, and exact metrics."""
    coordinates = [list(sites[q]) for q in state.Q]
    if not layout_is_honest(coordinates, layers):
        raise AssertionError("layout provider produced a dishonest layout")
    index = {q: i for i, q in enumerate(state.Q)}
    radius_squared = interaction_radius_squared(
        coordinates, [[index[q] for q in s] for s in _supports(state)])
    occupancy = Counter(map(tuple, coordinates))
    return {
        "qubits": list(state.Q),
        "coordinates": coordinates,
        "layers": layers,
        "provenance": provenance,
        "metrics": {
            "interaction_radius_squared": str(radius_squared),
            "interaction_radius": radius_nearest_decimal(Fraction(radius_squared), 6),
            "locality_class": locality_class(radius_squared, layers),
            "total_grid_distance": total_grid_distance(state, sites),
            "max_site_occupancy": max(occupancy.values()) if occupancy else 0,
            "honest": True,
            "planar": True,
        },
    }


def _extract_sites(state, layout, layers=None, *, label="layout"):
    """Extract ``{q: (x, y)}`` and ``layers`` from a layout dict or mapping.

    Accepts a ``provide_layout`` output dict (with ``qubits`` and
    ``coordinates``), a challenge ``locality`` dict (``coordinates`` aligned
    with ``state.Q``), or a mapping ``{q: (x, y)}``.  Validates 2D planarity
    and ``layout_is_honest``.
    """
    state.validate()
    if isinstance(layout, dict) and "coordinates" in layout:
        coords = layout["coordinates"]
        if not isinstance(coords, list):
            raise ValueError("%s coordinates must be a list" % label)
        if "qubits" in layout:
            qubits = list(layout["qubits"])
            if len(qubits) != len(coords) or set(qubits) != set(state.Q):
                raise ValueError("%s qubits do not match state.Q" % label)
            sites = {q: tuple(coords[i]) for i, q in enumerate(qubits)}
        else:
            if len(coords) != len(state.Q):
                raise ValueError("%s coordinates length (%d) != state.n() (%d)"
                                 % (label, len(coords), len(state.Q)))
            sites = {q: tuple(coords[i]) for i, q in enumerate(state.Q)}
        inferred_layers = layout.get("layers", 1)
    elif isinstance(layout, dict):
        if set(layout.keys()) != set(state.Q):
            raise ValueError("%s mapping keys do not match state.Q" % label)
        sites = {q: tuple(layout[q]) for q in state.Q}
        inferred_layers = 1
    else:
        raise ValueError("%s must be a layout dict or qubit->point mapping" % label)

    resolved_layers = inferred_layers if layers is None else layers
    if isinstance(resolved_layers, bool) or not isinstance(resolved_layers, int) or resolved_layers < 1:
        raise ValueError("layers must be a positive integer")
    if layers is not None and (
        isinstance(inferred_layers, bool)
        or not isinstance(inferred_layers, int)
        or inferred_layers < 1
        or resolved_layers < inferred_layers
    ):
        raise ValueError("target layers (%s) cannot be less than %s layers (%s)"
                         % (resolved_layers, label, inferred_layers))
    for q, pt in sites.items():
        if len(pt) != 2:
            raise ValueError("%s coordinate for qubit %r is not 2D planar" % (label, q))
    ordered = [list(sites[q]) for q in state.Q]
    if not layout_is_honest(ordered, resolved_layers):
        raise ValueError("%s is not honest at layers=%d" % (label, resolved_layers))
    return sites, resolved_layers


def provide_layout(state, *, layers=1, method="spectral", slack=1, passes=4, window=2,
                   scale_sweep=False):
    """Synthesize an honest planar layout for ``state``.

    Returns a dict with ``qubits`` (``state.Q``), ``coordinates`` (integer
    ``[x, y]`` per qubit, in ``state.Q`` order), ``layers``, ``provenance``
    and exact ``metrics``. The layout is checked with
    ``machine.layout.layout_is_honest`` before it is returned; a failure is
    an internal error, never a silently dishonest layout.

    The output does not depend on the qubit labels, row identifiers or row
    order (module docstring, *Label invariance*): the pipeline runs on the
    canonical relabeling and the coordinates are mapped back.
    ``provenance["canonical_order"]`` is ``"exact"`` when that relabeling is
    an exact canonical form and ``"refined"`` when the search budget forced
    the refinement fallback.
    """
    if isinstance(layers, bool) or not isinstance(layers, int) or layers < 1:
        raise ValueError("layers must be a positive integer")
    if method not in METHODS:
        raise ValueError("method must be one of %s" % ", ".join(METHODS))
    if isinstance(slack, bool) or not isinstance(slack, int) or slack < 0:
        raise ValueError("slack must be a nonnegative integer")
    state.validate()
    order, exact = canonical_qubit_order(state)
    canonical = _canonical_state(state, order)
    provided = _provide_canonical_layout(canonical, layers=layers, method=method,
                                         slack=slack, passes=passes, window=window,
                                         scale_sweep=scale_sweep)
    position = {q: i for i, q in enumerate(order)}
    provided["qubits"] = list(state.Q)
    provided["coordinates"] = [provided["coordinates"][position[q]] for q in state.Q]
    provided["provenance"]["canonical_order"] = "exact" if exact else "refined"
    if not layout_is_honest(provided["coordinates"], layers):
        raise AssertionError("layout provider produced a dishonest layout")
    return provided


def _provide_canonical_layout(state, *, layers, method, slack, passes, window,
                              scale_sweep):
    """The provider pipeline on a state already in canonical qubit order."""
    n = state.n()
    if scale_sweep:
        slacks = list(range(0, max(slack, 0) + 3))
    else:
        slacks = [slack]
    best = None  # (key, sites, side, slack_used)
    for sl in slacks:
        sites, side, key = _build_candidate(state, layers=layers, method=method,
                                            slack=sl, passes=passes, window=window)
        coordinates = [list(sites[q]) for q in state.Q]
        if not layout_is_honest(coordinates, layers):
            continue
        if best is None or key < best[0]:
            best = (key, sites, side, sl)
    if best is None:
        raise AssertionError("layout provider produced no honest layout")
    _, sites, side, slack_used = best
    coordinates = [list(sites[q]) for q in state.Q]
    if not layout_is_honest(coordinates, layers):
        raise AssertionError("layout provider produced a dishonest layout")
    index = {q: i for i, q in enumerate(state.Q)}
    radius_squared = interaction_radius_squared(
        coordinates, [[index[q] for q in s] for s in _supports(state)])
    occupancy = Counter(map(tuple, coordinates))
    W = total_grid_distance(state, sites)
    Woct = total_grid_distance_octilinear(state, sites)
    rect_paths = routed_paths(state, sites)
    oct_paths = routed_paths_octilinear(state, sites)
    # Paper's LB (Eq. 8) is endpoint-distance only: 2 * sum(d - 1) over the
    # (row, qubit) pairs, so it is 2W minus two per edge and routing-independent.
    edge_count = sum(len(support) for support in _supports(state))
    lower_bound = 2 * (W - edge_count)
    astar_routed = n <= ASTAR_MAX_N
    if astar_routed:
        astar_paths = routed_paths_astar(state, sites)
        footprint_aware = _footprint_of_paths(state, sites, astar_paths)
        parlb_aware = _congestion_parlb_of_paths(astar_paths)
        length_aware = sum(len(path) - 1 for path in astar_paths)
    else:
        footprint_aware = parlb_aware = length_aware = None
    return {
        "qubits": list(state.Q),
        "coordinates": coordinates,
        "layers": layers,
        "provenance": {
            "provider": PROVIDER_NAME,
            "source": PROVIDER_SOURCE,
            "method": method,
            "grid": [side, side],
            "slack": slack_used,
            "slacks_tried": slacks if scale_sweep else [slack_used],
            "scale_sweep": scale_sweep,
            "passes": passes,
            "window": window,
            "astar_routed": astar_routed,
            "claim": ("witness layout: honesty, planarity, radius, W, LB, F, "
                      "ParLB, UB (and their octilinear variants) are exact for "
                      "these coordinates under this provider's convention "
                      "(checks placed at row medians, not assigned sites); no "
                      "optimality is claimed, and these proxies are not "
                      "claimed to coincide with the paper's Tanner-graph "
                      "metrics. The A* proxies are the paper's Appendix G.3 "
                      "baseline: detouring trades congestion for footprint and "
                      "length, so they are an ablation comparison, never a "
                      "better layout"),
        },
        "metrics": {
            "interaction_radius_squared": str(radius_squared),
            "interaction_radius": radius_nearest_decimal(Fraction(radius_squared), 6),
            "locality_class": locality_class(radius_squared, layers),
            "total_grid_distance": W,
            "communication_lower_bound": lower_bound,
            "total_grid_distance_octilinear": Woct,
            "footprint": _footprint_of_paths(state, sites, rect_paths),
            "footprint_octilinear": _footprint_of_paths(state, sites, oct_paths),
            "congestion_parlb": _congestion_parlb_of_paths(rect_paths),
            "congestion_parlb_octilinear": _congestion_parlb_of_paths(oct_paths),
            "communication_upper_bound": 2 * W,
            "communication_upper_bound_octilinear": 2 * Woct,
            "footprint_astar": footprint_aware,
            "congestion_parlb_astar": parlb_aware,
            "communication_upper_bound_astar": (2 * length_aware
                                                if length_aware is not None else None),
            "max_site_occupancy": max(occupancy.values()) if occupancy else 0,
            "honest": True,
            "planar": True,
        },
    }


_DIHEDRAL_TRANSFORMS = (
    lambda x, y: (x, y),
    lambda x, y: (-y, x),
    lambda x, y: (-x, -y),
    lambda x, y: (y, -x),
    lambda x, y: (-x, y),
    lambda x, y: (x, -y),
    lambda x, y: (y, x),
    lambda x, y: (-y, -x),
)


def compose_layouts(child_state, left_state, left_layout, right_state, right_layout,
                    *, layers=None, gap=1, align_seams=True):
    """Blockwise-isometric layout merger for ``C-DIRECT-SUM`` and ``E-GLUE``.

    Preserves ``left_layout`` identically and ``right_layout`` up to a
    collision-free 2D dihedral isometry and translation with horizontal
    separation at least ``gap >= 1`` between factor bounding boxes.  Because
    both factor layouts are honest and their bounding boxes are separated by at
    least 1, honesty of the merged layout is preserved without re-embedding.
    When ``align_seams`` is true and ``child_state`` has seam rows touching
    both factors, chooses the dihedral orientation and y-translation of the
    right block that minimize the child's exact ``(interaction_radius_squared,
    total_grid_distance)``.
    """
    if isinstance(gap, bool) or not isinstance(gap, (int, float)) or gap < 1:
        raise ValueError("gap must be at least 1 for collision-free separation")
    child_state.validate()
    left_q = set(left_state.Q)
    right_q = set(right_state.Q)
    if not left_q.isdisjoint(right_q):
        raise ValueError("left_state and right_state must have disjoint qubit namespaces")
    if set(child_state.Q) != (left_q | right_q):
        raise ValueError("child_state.Q must equal the disjoint union of left_state.Q and right_state.Q")

    left_sites, left_layers = _extract_sites(left_state, left_layout, label="left_layout")
    right_sites, right_layers = _extract_sites(right_state, right_layout, label="right_layout")
    resolved_layers = max(left_layers, right_layers) if layers is None else layers
    if isinstance(resolved_layers, bool) or not isinstance(resolved_layers, int) or resolved_layers < 1:
        raise ValueError("layers must be a positive integer")
    if resolved_layers < max(left_layers, right_layers):
        raise ValueError("layers (%d) cannot be less than factor layers (%d)"
                         % (resolved_layers, max(left_layers, right_layers)))

    if not left_sites:
        merged = dict(right_sites)
        chosen_iso, chosen_dx, chosen_dy = 0, 0, 0
    elif not right_sites:
        merged = dict(left_sites)
        chosen_iso, chosen_dx, chosen_dy = 0, 0, 0
    else:
        left_max_x = max(pt[0] for pt in left_sites.values())
        left_min_y = min(pt[1] for pt in left_sites.values())
        seam_rows = [
            tuple(row.support) for row in child_state.rows
            if (set(row.support) & left_q) and (set(row.support) & right_q)
        ]
        seam_left = {q for s in seam_rows for q in s if q in left_q}
        seam_right = {q for s in seam_rows for q in s if q in right_q}

        if not align_seams or not seam_rows:
            right_min_x = min(pt[0] for pt in right_sites.values())
            right_min_y = min(pt[1] for pt in right_sites.values())
            dx = (left_max_x + gap) - right_min_x
            dy = left_min_y - right_min_y
            merged = dict(left_sites)
            for q, (x, y) in right_sites.items():
                merged[q] = (x + dx, y + dy)
            chosen_iso, chosen_dx, chosen_dy = 0, dx, dy
        else:
            target_y = sum(left_sites[q][1] for q in seam_left) / len(seam_left)
            child_supports = _supports(child_state)
            child_index = {q: i for i, q in enumerate(child_state.Q)}
            indexed_supports = [[child_index[q] for q in s] for s in child_supports]

            best_key = None
            merged = None
            chosen_iso, chosen_dx, chosen_dy = 0, 0, 0
            for iso_idx, transform in enumerate(_DIHEDRAL_TRANSFORMS):
                rotated = {q: transform(x, y) for q, (x, y) in right_sites.items()}
                rot_min_x = min(pt[0] for pt in rotated.values())
                dx = (left_max_x + gap) - rot_min_x
                seam_y = sum(rotated[q][1] for q in seam_right) / len(seam_right)
                base_dy = round(target_y - seam_y)
                for offset in (0, -1, 1, -2, 2):
                    dy = base_dy + offset
                    candidate = dict(left_sites)
                    for q, (x, y) in rotated.items():
                        candidate[q] = (x + dx, y + dy)
                    coords = [list(candidate[q]) for q in child_state.Q]
                    r2 = interaction_radius_squared(coords, indexed_supports)
                    w = total_grid_distance(child_state, candidate)
                    key = (r2, w, iso_idx, abs(offset))
                    if best_key is None or key < best_key:
                        best_key = key
                        merged = candidate
                        chosen_iso, chosen_dx, chosen_dy = iso_idx, dx, dy

    provenance = {
        "provider": PROVIDER_NAME,
        "source": PROVIDER_SOURCE,
        "method": "blockwise_isometric_compose",
        "gap": gap,
        "align_seams": bool(align_seams),
        "right_isometry_index": chosen_iso,
        "right_translation": [chosen_dx, chosen_dy],
        "claim": ("witness layout: blockwise-isometric composition preserving "
                  "factor layouts up to collision-free isometry; no optimality is claimed"),
    }
    return _finalize_layout(child_state, merged, resolved_layers, provenance)


def _site_is_honest_addition(point, occupancy, layers):
    """Whether placing one qubit at ``point`` preserves honesty."""
    if occupancy.get(point, 0) > 0:
        return occupancy[point] < layers
    px, py = Fraction(point[0]), Fraction(point[1])
    for sx, sy in occupancy:
        dx = px - Fraction(sx)
        dy = py - Fraction(sy)
        if dx * dx + dy * dy < 1:
            return False
    return True


def extend_layout(child_state, parent_state, parent_layout,
                  *, layers=None, refine_delta=True, window=2):
    """Incremental Delta-extension placer for ``E-EXTEND`` and ``E-DECOUPLE``.

    Keeps ``parent_layout`` strictly unchanged on ``parent_state.Q`` and
    places each new qubit in ``Delta = child_state.Q \\ parent_state.Q`` onto
    an honest integer planar site near its already-placed Tanner neighbors.
    """
    child_state.validate()
    parent_q = set(parent_state.Q)
    child_q = set(child_state.Q)
    if not parent_q.issubset(child_q):
        raise ValueError("parent_state.Q must be a subset of child_state.Q")

    parent_sites, parent_layers = _extract_sites(
        parent_state, parent_layout, layers=layers, label="parent_layout")
    resolved_layers = parent_layers if layers is None else layers

    sites = dict(parent_sites)
    occupancy = Counter(sites.values())
    delta = [q for q in child_state.Q if q not in parent_q]

    if delta:
        graph = qubit_graph(child_state)
        supports = _supports(child_state)
        rows_of = {q: [] for q in child_state.Q}
        for idx, s in enumerate(supports):
            for q in s:
                rows_of[q].append(idx)

        unplaced = set(delta)
        while unplaced:
            # Greedily pick the unplaced Delta qubit with the most already-placed neighbors.
            q = max(
                sorted(unplaced),
                key=lambda node: (sum(1 for nbr in graph[node] if nbr in sites), -node),
            )
            unplaced.remove(q)
            placed_nbrs = [nbr for nbr in graph[q] if nbr in sites]
            if placed_nbrs:
                cx = round(sum(sites[nbr][0] for nbr in placed_nbrs) / len(placed_nbrs))
                cy = round(sum(sites[nbr][1] for nbr in placed_nbrs) / len(placed_nbrs))
            elif sites:
                cx = math.ceil(max(pt[0] for pt in sites.values())) + 1
                cy = round(min(pt[1] for pt in sites.values()))
            else:
                cx, cy = 0, 0

            chosen = None
            radius = 0
            while chosen is None:
                best_score = None
                for x in range(cx - radius, cx + radius + 1):
                    for y in range(cy - radius, cy + radius + 1):
                        if max(abs(x - cx), abs(y - cy)) != radius:
                            continue
                        pt = (x, y)
                        if not _site_is_honest_addition(pt, occupancy, resolved_layers):
                            continue
                        sites[q] = pt
                        row_diams = [
                            _diameter_squared_int(sites, supports[r])
                            for r in rows_of[q]
                            if all(m in sites for m in supports[r])
                        ]
                        del sites[q]
                        max_d = max(row_diams) if row_diams else 0
                        sum_d = sum(row_diams)
                        dist2 = (x - cx) ** 2 + (y - cy) ** 2
                        score = (max_d, sum_d, dist2, y, x)
                        if best_score is None or score < best_score:
                            best_score = score
                            chosen = pt
                radius += 1
            sites[q] = chosen
            occupancy[chosen] += 1

        if refine_delta and len(delta) > 0:
            diameters = [_diameter_squared_int(sites, s) for s in supports]
            for _ in range(4):
                improved = False
                for q in delta:
                    if not rows_of[q]:
                        continue
                    cur_pt = sites[q]
                    cur_obj = (max(diameters), sum(diameters))
                    placed_nbrs = [nbr for nbr in graph[q] if nbr in sites]
                    cx = round(sum(sites[nbr][0] for nbr in placed_nbrs) / len(placed_nbrs)) if placed_nbrs else cur_pt[0]
                    cy = round(sum(sites[nbr][1] for nbr in placed_nbrs) / len(placed_nbrs)) if placed_nbrs else cur_pt[1]
                    occupancy[cur_pt] -= 1
                    if occupancy[cur_pt] == 0:
                        del occupancy[cur_pt]
                    best_move = None
                    for x in range(cx - window, cx + window + 1):
                        for y in range(cy - window, cy + window + 1):
                            pt = (x, y)
                            if pt == cur_pt or not _site_is_honest_addition(pt, occupancy, resolved_layers):
                                continue
                            sites[q] = pt
                            fresh = {r: _diameter_squared_int(sites, supports[r]) for r in rows_of[q]}
                            new_diams = list(diameters)
                            for r, val in fresh.items():
                                new_diams[r] = val
                            new_obj = (max(new_diams), sum(new_diams))
                            if new_obj < cur_obj and (best_move is None or new_obj < best_move[0]):
                                best_move = (new_obj, pt, fresh)
                    sites[q] = cur_pt
                    occupancy[cur_pt] += 1
                    if best_move is not None:
                        _, pt, fresh = best_move
                        occupancy[cur_pt] -= 1
                        if occupancy[cur_pt] == 0:
                            del occupancy[cur_pt]
                        sites[q] = pt
                        occupancy[pt] += 1
                        for r, val in fresh.items():
                            diameters[r] = val
                        improved = True
                if not improved:
                    break

    provenance = {
        "provider": PROVIDER_NAME,
        "source": PROVIDER_SOURCE,
        "method": "incremental_delta_extend",
        "parent_qubits": len(parent_q),
        "delta_qubits": len(delta),
        "claim": ("witness layout: incremental Delta-extension keeping "
                  "parent coordinates unchanged; no optimality is claimed"),
    }
    return _finalize_layout(child_state, sites, resolved_layers, provenance)


def locality_block(provided, contributed_by=None):
    """The ``locality`` block of a challenge document for a provided layout.

    The challenge format indexes coordinates by qubit label ``0..n-1``, so
    this needs ``qubits == list(range(n))``; any other namespace is refused
    rather than padded, since padding would add sites the code does not have.

    The challenge's ``contributed_by`` credits people (``@handles`` and a
    date), so the provider never writes one on its own: pass
    ``contributed_by`` to credit whoever ran it. The provider's provenance
    stays in ``provided["provenance"]``, beside the ledger.
    """
    qubits = provided["qubits"]
    if qubits != list(range(len(qubits))):
        raise ValueError("a locality block needs the qubit namespace 0..n-1")
    block = {
        "coordinates": copy.deepcopy(provided["coordinates"]),
        "layers": provided["layers"],
    }
    if contributed_by is not None:
        block["contributed_by"] = copy.deepcopy(contributed_by)
    return block


def attach_layout(document, *, replace=False, contributed_by=None, **options):
    """A copy of a challenge document with a synthesized ``locality`` block.

    A document that already carries a layout keeps it unless ``replace`` is
    set: a supplied layout (for instance a hardware placement) is the
    consumer's input, and a synthesized one never silently overrides it.
    Returns ``(document, provided)``.
    """
    if isinstance(document.get("locality"), dict) and not replace:
        raise ValueError("document already carries a layout; pass replace=True")
    state = CodeState.from_challenge(document)
    provided = provide_layout(state, **options)
    result = copy.deepcopy(document)
    result["locality"] = locality_block(provided, contributed_by)
    return result, provided


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("document", help="qLDPC challenge JSON file")
    parser.add_argument("output", help="path for the document with a synthesized layout")
    parser.add_argument("--layers", type=int, default=1)
    parser.add_argument("--method", choices=METHODS, default="spectral")
    parser.add_argument("--slack", type=int, default=1)
    parser.add_argument("--passes", type=int, default=4)
    parser.add_argument("--replace", action="store_true",
                        help="replace an existing locality block")
    args = parser.parse_args(argv)
    with open(args.document) as source:
        document = json.load(source)
    result, provided = attach_layout(
        document, replace=args.replace, layers=args.layers, method=args.method,
        slack=args.slack, passes=args.passes)
    with open(args.output, "w") as target:
        json.dump(result, target, indent=2)
        target.write("\n")
    print(json.dumps({"provenance": provided["provenance"],
                      "metrics": provided["metrics"]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
