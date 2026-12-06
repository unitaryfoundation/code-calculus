"""A board-seeded neighbourhood source and a sound reachability prune.

Board entries of the two-block group-algebra families (`L-GROUP-ALGEBRA`:
bivariate bicycle, cyclic generalized bicycle, and the two-block codes over
metacyclic, affine, dihedral, dicyclic and small groups) are rebuilt from
their recorded construction, and the codes one move away from each are
proposed to `machine.frontier_search.FrontierSearch`.

**Rebuilding a parent.** `rebuild_parent` reads the entry's construction
text (``provenance.construction``) for a group and the two supports ``a`` and
``b``, builds the two-block code with `constructors.two_block_code`, and
keeps the presentation only when the rebuilt ``(n, k)`` equals the entry's
and the check weight agrees. It also records whether the rebuilt rows span
the entry's rows in both sectors (``checks_match``): when they do the
presentation is the entry's own code; when they do not, it is a code with the
entry's ``(n, k, w)`` written in another qubit order or convention, and the
neighbours are neighbours of that presentation. An entry whose text names no
usable presentation is tried once more from its own checks: when its X rows
form one orbit of the translations of an abelian group ``Z_l1 x ... x Z_lr``
in the qubit order of the file, the presentation is read off the first row.
`load_parents` reports, per board family, how many entries rebuilt and why
the others did not.

**Neighbours.** `neighbours` lists the one-term replacements (one term of
``a`` or of ``b`` replaced by a group element not in it), optionally the
one-term deletions (one term dropped, which lowers the check weight by one)
and a sample of two-term replacements. Over an abelian group the pairs
``(a, b)`` and ``(a + g, b + g)`` give the same row space, so a neighbour is
listed once per joint translation class. A neighbour with ``k = 0`` is
dropped. Each candidate's provenance names its parent entry
(``codes/<slug>.json``), the parent's presentation and the move, so a staged
child carries the parent link the board's lineage rule asks for.

**Targeting.** ``mode="frontier"`` ranks the neighbours of a
parent by the board threshold `reach_threshold` relative to the parent's
distance; ``mode="same-d"`` keeps only the neighbours that would enter the
board at the parent's own distance: ``k`` above the parent's at no larger
check weight, or the parent's ``k`` at a smaller check weight, and in both
cases a threshold at most the parent's ``d``. That targets the cells a
leader-driven search skips, as [[252,10,23]] entered beside [[252,8,23]].

**Sound reachability prune.** `reach_threshold` gives, for a
candidate ``(n, k, w)``, the smallest ``d*`` at which no board entry is at
least as good on every axis (`v033_campaign_pilot.board_strict_improvement`).
`reach_prune` probes the candidate with information-set sampling
(`witness_search.information_set_witness`) at a low depth and deepens along
`depth_schedule`, whose total grows with ``n`` and ``d*``
(`screening_trials`). The candidate is dropped as soon as a validated
witness lighter than ``d*`` is found. That is sound: a witness is a logical
operator, so the true distance is at most its weight, and more trials can
only lower an upper bound. A candidate that survives every stage is **not**
shown to reach ``d*``: its ``d_upper`` is an upper bound, never a lower
bound, and a survivor is a prediction. The witnesses found are returned and
put into the candidate's ledger through the consumer's transport, so staging
loses nothing.

Search control only: no constructor distance cell is read, no ledger lower
endpoint is raised, and nothing here supplies a distance value without its
support (the rule `W13` of `spec/CLAIMS.md`).
"""

import ast
import itertools
import math
import os
import re
import shutil
import subprocess
import tempfile

from machine.board import board_items, entry_axes
from machine.connectivity import board_connected
from machine.constructors import two_block_code
from machine.intervals import DistanceLedger
from machine.state import Malformed, NoDerivation, support_mask
from machine.witness_search import information_set_witness

# -- groups -------------------------------------------------------------------


def _abelian_info(orders):
    """Group info for ``Z_o1 x ... x Z_or`` in the form `two_block_code` takes."""
    orders = tuple(int(o) for o in orders)
    elements = [tuple(e) for e in itertools.product(*[range(o) for o in orders])]
    return {
        "kind": "abelian", "orders": orders, "elements": elements,
        "index": {g: i for i, g in enumerate(elements)},
        "identity": tuple(0 for _ in orders),
        "mul": lambda g, h, _o=orders: tuple((x + y) % o for x, y, o in zip(g, h, _o)),
        "inv": lambda g, _o=orders: tuple((-x) % o for x, o in zip(g, _o)),
    }


def _table_info(table):
    """Group info for a Cayley table on ``0..|G|-1`` with identity 0.

    The table is trusted to be a group (it comes from a presentation built
    here or from GAP); `two_block_code` would otherwise re-check
    associativity at cubic cost on every neighbour.
    """
    table = [list(row) for row in table]
    ell = len(table)
    identity = next(e for e in range(ell) if table[e][0] == 0 and table[0][e] == 0
                    and all(table[e][g] == g for g in range(ell)))
    inv = [0] * ell
    for g in range(ell):
        inv[g] = table[g].index(identity)
    return {
        "kind": "table", "orders": None, "elements": list(range(ell)),
        "index": {g: g for g in range(ell)}, "identity": identity,
        "table": table,
        "mul": lambda g, h, _t=table: _t[g][h],
        "inv": lambda g, _i=inv: _i[g],
    }


def metacyclic_table(m, n, r):
    """``Z_m x|_r Z_n``: elements ``x^i y^j`` at index ``i * n + j``, with
    ``y x y^-1 = x^r`` (so ``r^n = 1 mod m``)."""
    if pow(r, n, m) != 1 % m:
        raise Malformed("metacyclic action r=%d does not have order dividing %d mod %d"
                        % (r, n, m))
    powers = [pow(r, j, m) for j in range(n)]
    return [[((i1 + powers[j1] * i2) % m) * n + (j1 + j2) % n
             for i2 in range(m) for j2 in range(n)]
            for i1 in range(m) for j1 in range(n)]


def dihedral_table(N, layout="interleaved"):
    """``D_N`` of order ``2N``: ``r^i s^a``, at index ``2 i + a`` (interleaved)
    or ``a N + i`` (blocked)."""
    def idx(i, a):
        return 2 * i + a if layout == "interleaved" else a * N + i
    table = [[0] * (2 * N) for _ in range(2 * N)]
    for i1, a1, i2, a2 in itertools.product(range(N), range(2), range(N), range(2)):
        i = (i1 + (-1) ** a1 * i2) % N
        table[idx(i1, a1)][idx(i2, a2)] = idx(i, (a1 + a2) % 2)
    return table


def dicyclic_table(N, layout="interleaved"):
    """``Dic_N`` of order ``4N``: ``a^i b^j`` with ``a^(2N) = 1``,
    ``b^2 = a^N``, ``b a b^-1 = a^-1``; index ``2 i + j`` or ``j 2N + i``."""
    M = 2 * N

    def idx(i, j):
        return 2 * i + j if layout == "interleaved" else j * M + i
    table = [[0] * (2 * M) for _ in range(2 * M)]
    for i1, j1, i2, j2 in itertools.product(range(M), range(2), range(M), range(2)):
        i = i1 + (-1) ** j1 * i2
        j = j1 + j2
        if j == 2:
            i, j = i + N, 0
        table[idx(i1, j1)][idx(i2, j2)] = idx(i % M, j)
    return table


_GAP_CACHE = {}


def gap_available():
    return shutil.which("gap") is not None


def gap_smallgroup_table(order, ident, *, timeout=120):
    """The Cayley table of GAP's ``Elements(SmallGroup(order, ident))``
    (0-based), or ``None`` when GAP is not installed or fails."""
    key = (order, ident)
    if key in _GAP_CACHE:
        return _GAP_CACHE[key]
    table = None
    if gap_available():
        with tempfile.TemporaryDirectory() as tmp:
            out = os.path.join(tmp, "table.txt")
            script = ('G:=SmallGroup(%d,%d);; els:=Elements(G);; '
                      'PrintTo("%s", MultiplicationTable(els));; QUIT;\n'
                      % (order, ident, out))
            try:
                subprocess.run(["gap", "-q", "-b"], input=script, text=True,
                               capture_output=True, timeout=timeout, check=False)
                with open(out) as fh:
                    text = fh.read().replace("\\\n", "")
                table = [[v - 1 for v in row] for row in ast.literal_eval(text)]
                if table[0][0] != 0 or any(table[0][g] != g for g in range(len(table))):
                    table = None
            except (OSError, ValueError, SyntaxError, subprocess.SubprocessError):
                table = None
    _GAP_CACHE[key] = table
    return table


# -- presentations -------------------------------------------------------------


def presentation_json(presentation):
    """A JSON-serializable copy of a presentation (no group tables)."""
    return {key: (list(map(list, value)) if key in ("a", "b") and value
                  and isinstance(value[0], tuple) else
                  list(value) if key in ("a", "b", "orders") else value)
            for key, value in presentation.items() if key != "info"}


def build_presentation(presentation):
    """The `CodeState` of a presentation (``two_block_code``)."""
    state, _ = two_block_code(presentation["info"], list(presentation["a"]),
                              list(presentation["b"]))
    return state


_POLY_NAME = r"(?<![A-Za-z_])(A|B|a|b|f|g)\s*(?:\(\s*x\s*(?:,\s*y\s*)?\))?\s*=\s*"
_POLY_BODY = r"([0-9xy^{}\-+ ]+)"
_MONO = re.compile(r"^(?:(1)|(?:x(?:\^\{?(-?\d+)\}?)?)?\s*\*?\s*(?:y(?:\^\{?(-?\d+)\}?)?)?)$")


def _parse_poly(body):
    """Monomials ``(i, j)`` of a polynomial in x and y, or ``None``."""
    terms = []
    for token in body.split("+"):
        token = token.strip()
        if not token:
            if terms:
                break
            continue
        match = _MONO.match(token)
        if not match or (not match.group(1) and "x" not in token and "y" not in token):
            break
        if match.group(1):
            terms.append((0, 0))
            continue
        i = 0 if "x" not in token else int(match.group(2) or 1)
        j = 0 if "y" not in token else int(match.group(3) or 1)
        terms.append((i, j))
    return terms or None


def _int_list(text):
    return [int(v) for v in re.findall(r"-?\d+", text)]


def parse_supports(text):
    """Candidate ``(a, b, kind)`` support pairs named in a construction text.

    ``kind`` is ``"monomial"`` for exponent pairs ``(i, j)`` of ``x^i y^j``
    and ``"index"`` for element indices.
    """
    out = []
    # build_bb(l, m, [(i, j), ...], [(i, j), ...]) and A_terms=[[i, j], ...].
    for match in re.finditer(r"build_bb\(\s*(?:l\s*=\s*)?\d+\s*,\s*(?:m\s*=\s*)?\d+\s*,"
                             r"\s*(?:A_terms\s*=\s*)?(\[[^\]]*\]\]|\[[^\]]*\)\])\s*,"
                             r"\s*(?:B_terms\s*=\s*)?(\[[^\]]*\]\]|\[[^\]]*\)\])", text):
        try:
            a = [tuple(t) for t in ast.literal_eval(match.group(1))]
            b = [tuple(t) for t in ast.literal_eval(match.group(2))]
            out.append((a, b, "monomial"))
        except (ValueError, SyntaxError, TypeError):
            pass
    polys = {}
    for match in re.finditer(_POLY_NAME + _POLY_BODY, text):
        name, body = match.group(1), match.group(2)
        if not re.search(r"[xy1]", body):
            continue
        terms = _parse_poly(body)
        if terms and name not in polys and ("x" in body or "y" in body):
            polys[name] = terms
    for left, right in (("A", "B"), ("a", "b"), ("f", "g")):
        if left in polys and right in polys:
            out.append((polys[left], polys[right], "monomial"))
    # e-numbered elements: a = e0 + e6 + e66.
    enum = {}
    for match in re.finditer(r"(?<![A-Za-z_])([ab])\s*=\s*(e\d+(?:\s*\+\s*e\d+)*)", text):
        enum.setdefault(match.group(1), _int_list(match.group(2)))
    if "a" in enum and "b" in enum:
        out.append((enum["a"], enum["b"], "index"))
    # Index or exponent lists: a=[...], a = {...}, exponents [...].
    lists = {}
    for match in re.finditer(r"(?<![A-Za-z_])(?:left-support\s+|right-support\s+)?([ab])"
                             r"\s*(?:=|:)\s*[\[{]([-\d,\s]+)[\]}]", text):
        lists.setdefault(match.group(1), _int_list(match.group(2)))
    if "a" in lists and "b" in lists:
        out.append((lists["a"], lists["b"], "index"))
    exps = re.findall(r"exponents\s*\[([-\d,\s]+)\]", text)
    if len(exps) >= 2:
        out.append((_int_list(exps[0]), _int_list(exps[1]), "index"))
    seen, unique = set(), []
    for a, b, kind in out:
        key = (tuple(a), tuple(b), kind)
        if key not in seen:
            seen.add(key)
            unique.append((list(a), list(b), kind))
    return unique


def _factorizations(ell, max_factors=3):
    """Ordered factorizations of ``ell`` into at most ``max_factors``
    factors above 1 (``(ell,)`` first)."""
    out = [(ell,)]
    if max_factors < 2:
        return out
    for d in range(2, ell):
        if ell % d == 0:
            for rest in _factorizations(ell // d, max_factors - 1):
                out.append((d,) + rest)
    return out


def _abelian_label(orders):
    if len(orders) == 1:
        return "cyclic"
    if len(orders) == 2:
        return "bivariate-bicycle"
    return "abelian"


def _named_orders(text):
    """Abelian orders ``(l, m)`` the text names."""
    pats = [r"Z_\{?(\d+)\}?\s*(?:x|×|\\times)\s*Z_\{?(\d+)\}?",
            r"(?<![A-Za-z])C_?(\d+)\s*(?:x|×)\s*C_?(\d+)(?!\s*:)",
            r"x\^\{?(\d+)\}?\s*-\s*1\s*,\s*y\^\{?(\d+)\}?\s*-\s*1",
            r"x\^\{?(\d+)\}?\s*\+\s*1\s*,\s*y\^\{?(\d+)\}?\s*\+\s*1",
            r"build_bb\(\s*(?:l\s*=\s*)?(\d+)\s*,\s*(?:m\s*=\s*)?(\d+)",
            r"lattice\s*\((\d+)\s*,\s*(\d+)\)"]
    out = []
    for pat in pats:
        for match in re.finditer(pat, text):
            pair = (int(match.group(1)), int(match.group(2)))
            if pair not in out:
                out.append(pair)
    return out


def _metacyclic_params(text, ell):
    """``(label, m, n, r)`` candidates for a metacyclic or affine group."""
    found = []
    for match in re.finditer(r"metacyclic\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\)", text):
        found.append((int(match.group(1)), int(match.group(2)), [int(match.group(3))]))
    rs = [int(v) for v in re.findall(r"(?:action\s+)?(?<![A-Za-z])r\s*=\s*(\d+)", text)]
    rs += [int(v) for v in re.findall(r"->\s*(\d+)\^j", text)]
    rs += [int(v) for v in re.findall(r"y\s*x\s*y\^-1\s*=\s*x\^(\d+)", text)]
    for match in re.finditer(
            r"[CZ]_?\{?(\d+)\}?\s*(?:semidirect|:|\|x|x\|)\s*(?:_\{?(\d+)\}?\s*)?"
            r"[CZ]_?\{?(\d+)\}?", text):
        m, n = int(match.group(1)), int(match.group(3))
        local = [int(match.group(2))] if match.group(2) else []
        found.append((m, n, local + rs))
    for match in re.finditer(r"Aff\(\s*F_\{?(\d+)\}?\s*\)|affine group of F_\{?(\d+)\}?", text):
        q = int(match.group(1) or match.group(2))
        found.append((q, q - 1, rs))
    out, seen = [], set()
    label = "affine" if re.search(r"Aff\(|affine", text, re.I) else "metacyclic"
    for m, n, r_list in found:
        if m * n != ell:
            continue
        candidates = [r for r in r_list if 1 < r < m and pow(r, n, m) == 1]
        if not candidates:
            candidates = [r for r in range(2, m) if pow(r, n, m) == 1
                          and (label != "affine" or _order_mod(r, m) == n)][:64]
        extra = []
        for r in candidates:
            try:
                extra.append(pow(r, -1, m))
            except ValueError:
                pass
        for r in candidates + extra:
            if (m, n, r) not in seen:
                seen.add((m, n, r))
                out.append((label, m, n, r))
    return out


def _order_mod(r, m):
    x, k = r % m, 1
    while x != 1 % m and k <= m:
        x, k = (x * r) % m, k + 1
    return k


def group_candidates(text, ell, *, use_gap=True):
    """``(family, label, info_factory, kind, named)`` groups of order
    ``ell`` the text points at. ``kind`` is ``"abelian"`` or ``"table"``;
    ``named`` is false for a guessed abelian factorization, whose rebuild
    `rebuild_parent` accepts only when it reproduces the entry's rows."""
    out = []
    lower = text.lower()
    nonabelian_named = bool(re.search(
        r"semidirect|metacyclic|dihedral|dicyclic|quaternion|aff\(|affine|"
        r"nonabelian|non-abelian|x\||\|x|SmallGroup", text, re.I))
    for label, m, n, r in _metacyclic_params(text, ell):
        out.append((label, "Z_%d x|_%d Z_%d" % (m, r, n),
                    lambda m=m, n=n, r=r: metacyclic_table(m, n, r), "table", True))
    if "dihedral" in lower:
        for match in re.finditer(r"D_?\{?(\d+)\}?", text):
            N = int(match.group(1))
            for rot in (N, N // 2):
                if rot and 2 * rot == ell:
                    for layout in ("interleaved", "blocked"):
                        out.append(("dihedral", "D_%d (%s)" % (rot, layout),
                                    lambda N=rot, lay=layout: dihedral_table(N, lay),
                                    "table", True))
    if "dicyclic" in lower or "quaternion" in lower:
        for match in re.finditer(r"Dic_?\{?(\d+)\}?", text):
            N = int(match.group(1))
            for half in (N, N // 2):
                if half and 4 * half == ell:
                    for layout in ("interleaved", "blocked"):
                        out.append(("dicyclic", "Dic_%d (%s)" % (half, layout),
                                    lambda N=half, lay=layout: dicyclic_table(N, lay),
                                    "table", True))
    named = [pair for pair in _named_orders(text) if pair[0] * pair[1] == ell]
    for orders in named:
        out.append((_abelian_label(orders), "Z_%d x Z_%d" % orders,
                    lambda o=orders: _abelian_info(o), "abelian", True))
    says_abelian = re.search(r"(?<!non)(?<!non-)\babelian|\bcyclic group|"
                             r"bivariate|generalized.bicycle|circulant", lower)
    if not nonabelian_named or says_abelian:
        cyclic_named = bool(re.search(
            r"(?:[CZ]_?\{?%d\}?(?!\d)|x\^\{?%d\}?\s*[-+]\s*1|circulant size %d)"
            % (ell, ell, ell), text))
        out.append(("cyclic", "Z_%d" % ell, lambda: _abelian_info((ell,)), "abelian",
                    cyclic_named))
        for orders in _factorizations(ell, 2)[1:]:
            if orders not in named:
                out.append(("bivariate-bicycle", "Z_%d x Z_%d" % orders,
                            lambda o=orders: _abelian_info(o), "abelian", False))
    # GAP tables last: the slowest to build.
    for match in re.finditer(r"SmallGroup\(\s*(\d+)\s*,\s*(\d+)\s*\)", text):
        order, ident = int(match.group(1)), int(match.group(2))
        if order == ell and use_gap:
            out.append(("smallgroup", "SmallGroup(%d,%d)" % (order, ident),
                        lambda o=order, i=ident: gap_smallgroup_table(o, i), "table", True))
    return out


def _terms_for(info, support, kind):
    """``support`` as group elements of ``info``, or ``None``."""
    if info["kind"] == "abelian":
        orders = info["orders"]
        if kind == "monomial":
            if len(orders) == 1:
                if any(j for _, j in support):
                    return None
                return [(i % orders[0],) for i, _ in support]
            if len(orders) != 2:
                return None
            return [(i % orders[0], j % orders[1]) for i, j in support]
        size = len(info["elements"])
        if any(not 0 <= v < size for v in support):
            if len(orders) == 1:
                return [(v % orders[0],) for v in support]
            return None
        return [info["elements"][v] for v in support]
    if kind != "index":
        return None
    size = len(info["elements"])
    if any(not 0 <= v < size for v in support):
        return None
    return list(support)


def _rank(masks):
    basis = {}
    for v in masks:
        while v:
            p = v.bit_length() - 1
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                break
    return len(basis)


def _same_rowspace(state, entry):
    """Whether the state's rows and the entry's checks span the same spaces."""
    checks = entry.get("checks") or {}
    for side in "XZ":
        mine = [row.mask for row in state.sector_rows(side)]
        theirs = [support_mask(s) for s in checks.get(side, ())]
        r = _rank(mine)
        if r != _rank(theirs) or r != _rank(mine + theirs):
            return False
    return True


def _construction_text(entry):
    prov = entry.get("provenance") or {}
    return " ".join(str(v) for v in (prov.get("construction"), entry.get("name")) if v)


TWO_BLOCK_FAMILIES = ("generalized-bicycle", "bivariate-bicycle", "2bga-nonabelian",
                      "2bga-coset", "multivariate-bicycle")


def _translation_perm(orders, g):
    elements = list(itertools.product(*[range(o) for o in orders]))
    index = {e: i for i, e in enumerate(elements)}
    return [index[tuple((x + y) % o for x, y, o in zip(e, g, orders))] for e in elements]


def detect_abelian_presentation(entry, *, max_factors=3):
    """A presentation read from the entry's checks, or ``None``.

    Tries every ordered factorization ``Z_l1 x ... x Z_lr`` of ``n / 2``
    (``r <= max_factors``) in the mixed-radix qubit order of each block, and
    accepts one when the X rows are closed under the unit translations; the
    supports are read off the first X row (taken as the row of the identity,
    which changes the pair only by a joint translation).
    """
    n = entry.get("n")
    checks = entry.get("checks") or {}
    xs = checks.get("X") or []
    if not isinstance(n, int) or n % 2 or not xs:
        return None
    ell = n // 2
    if len(xs) < ell:
        return None
    rows = {support_mask(s) for s in xs}
    first = sorted(xs[0])
    for orders in _factorizations(ell, max_factors):
        closed = True
        for t in range(len(orders)):
            unit = tuple(1 if u == t else 0 for u in range(len(orders)))
            perm = _translation_perm(orders, unit)
            moved = 0
            for q in first:
                moved |= 1 << (perm[q] if q < ell else ell + perm[q - ell])
            if moved not in rows:
                closed = False
                break
        if not closed:
            continue
        info = _abelian_info(orders)
        elements = info["elements"]
        a = [info["inv"](elements[q]) for q in first if q < ell]
        b = [info["inv"](elements[q - ell]) for q in first if q >= ell]
        if not a or not b:
            continue
        yield {"family": _abelian_label(orders),
               "group": "x".join("Z_%d" % o for o in orders),
               "orders": orders, "info": info, "a": tuple(a), "b": tuple(b)}


def rebuild_parent(entry, slug=None, *, use_gap=True, max_tries=96,
                   detect_from_checks=True):
    """``(parent, reason)``: the rebuilt parent dict, or ``None`` and why.

    The parent dict carries ``slug``, ``point`` (the entry's ``(n, k, d, w)``),
    ``presentation`` (with the group ``info``), ``state``, ``rebuilt_from``
    (``"construction text"`` or ``"check matrix"``), and ``checks_match``.
    """
    axes = entry_axes(entry)
    if axes is None:
        return None, "not a CSS entry with (n, k, d)"
    n, k, d, w = axes
    if n % 2:
        return None, "odd n: not a two-block code"
    ell = n // 2
    text = _construction_text(entry)
    supports = parse_supports(text)
    fallback = None
    tries = 0
    reason = "no supports in construction text" if not supports else None
    if supports:
        groups = group_candidates(text, ell, use_gap=use_gap)
        if not groups:
            reason = "no group of order n/2 named in construction text"
        any_built = False
        for family, label, factory, kind, named in groups:
            info = None
            for a_raw, b_raw, skind in supports:
                if tries >= max_tries:
                    break
                if info is None:
                    try:
                        table_or_info = factory()
                    except (Malformed, ValueError):
                        table_or_info = None
                    if table_or_info is None:
                        reason = reason or "group %s unavailable (GAP not installed?)" % label
                        break
                    info = table_or_info if kind == "abelian" else _table_info(table_or_info)
                variants = [(a_raw, b_raw)]
                if "nonidentity" in text.lower():
                    variants = [([0] + list(a_raw), [0] + list(b_raw)),
                                ([0] + [v - 1 for v in a_raw], [0] + [v - 1 for v in b_raw])]
                for av, bv in variants:
                    a = _terms_for(info, av, skind)
                    b = _terms_for(info, bv, skind)
                    if a is None or b is None or len(set(a)) != len(a) or len(set(b)) != len(b):
                        continue
                    for a2, b2 in ((a, b), ([info["inv"](g) for g in a],
                                            [info["inv"](g) for g in b])):
                        tries += 1
                        pres = {"family": family, "group": label, "info": info,
                                "a": tuple(a2), "b": tuple(b2)}
                        if kind == "abelian":
                            pres["orders"] = info["orders"]
                        try:
                            state = build_presentation(pres)
                        except (Malformed, NoDerivation):
                            continue
                        any_built = True
                        if state.n() != n or state.k() != k or state.w() != w:
                            continue
                        if _same_rowspace(state, entry):
                            return _parent(slug, axes, pres, state, "construction text",
                                           True), None
                        if fallback is None and named:
                            fallback = (pres, state)
        if fallback is not None:
            return _parent(slug, axes, fallback[0], fallback[1], "construction text",
                           False), None
        if any_built:
            reason = "rebuilt (n, k, w) does not match the entry"
    if detect_from_checks:
        for pres in detect_abelian_presentation(entry):
            try:
                state = build_presentation(pres)
            except (Malformed, NoDerivation):
                continue
            if (state.n(), state.k(), state.w()) == (n, k, w) and _same_rowspace(state, entry):
                return _parent(slug, axes, pres, state, "check matrix", True), None
    if reason == "no supports in construction text" and detect_from_checks:
        reason = "no supports in construction text, checks not an abelian orbit"
    return None, reason or "no presentation rebuilt"


def _parent(slug, axes, presentation, state, rebuilt_from, checks_match):
    return {"slug": slug, "point": axes, "presentation": presentation, "state": state,
            "rebuilt_from": rebuilt_from, "checks_match": checks_match,
            "family": presentation["family"]}


def frontier_entries(items):
    """The board items whose point no other entry strictly dominates."""
    from machine.board import point_dominated
    points = [entry_axes(entry) for _, entry in items]
    board = [p for p in points if p is not None]
    return [(slug, entry) for (slug, entry), p in zip(items, points)
            if p is not None and not point_dominated(p, board)]


def load_parents(board, *, families=TWO_BLOCK_FAMILIES, max_n=None, slugs=None,
                 frontier_only=False, use_gap=True, limit=None):
    """Rebuild the two-block parents of a board snapshot.

    Returns ``(parents, report)``; ``report[family]`` counts the entries
    considered, rebuilt (and of those, how many reproduce the entry's rows
    exactly), and the skipped ones by reason. ``families`` filters on the
    entry's ``family`` field (``None``: every family).
    """
    items = board_items(board)
    if frontier_only:
        items = frontier_entries(items)
    parents, report = [], {}
    for slug, entry in items:
        if not isinstance(entry, dict) or entry.get("code_type") == "stabilizer":
            continue
        if slugs is not None and slug not in slugs:
            continue
        family = entry.get("family") or "unknown"
        if families is not None and family not in families:
            continue
        n = entry.get("n")
        if max_n is not None and isinstance(n, int) and n > max_n:
            continue
        stats = report.setdefault(family, {"considered": 0, "rebuilt": 0, "exact": 0,
                                           "by_presentation": {}, "skipped": {}})
        stats["considered"] += 1
        try:
            parent, reason = rebuild_parent(entry, slug, use_gap=use_gap)
        except (Malformed, NoDerivation, ValueError, KeyError, TypeError) as exc:
            parent, reason = None, "error: %s" % type(exc).__name__
        if parent is None:
            stats["skipped"][reason] = stats["skipped"].get(reason, 0) + 1
            continue
        stats["rebuilt"] += 1
        stats["exact"] += int(parent["checks_match"])
        fam = parent["family"]
        stats["by_presentation"][fam] = stats["by_presentation"].get(fam, 0) + 1
        parents.append(parent)
        if limit is not None and len(parents) >= limit:
            break
    return parents, report


# -- neighbours ----------------------------------------------------------------


def _canonical_abelian(info, a, b):
    """The least joint translate ``(a - t, b - t)`` over ``t`` in ``a``."""
    inv, mul = info["inv"], info["mul"]
    best = None
    for t in a:
        s = inv(t)
        key = (tuple(sorted(mul(g, s) for g in a)), tuple(sorted(mul(g, s) for g in b)))
        if best is None or key < best:
            best = key
    return best


def neighbours(presentation, *, moves=("replace",), two_term_samples=0, rng=None):
    """``(presentation, move)`` pairs one move from ``presentation``.

    ``moves`` holds ``"replace"`` (one term of ``a`` or ``b`` replaced by an
    element not in it) and ``"drop"`` (one term removed, when the support
    keeps a term). ``two_term_samples`` adds that many random two-term
    replacements (needs ``rng``). Over an abelian group the result is
    unique up to joint translation; the presentation itself is never listed.
    """
    info = presentation["info"]
    elements = info["elements"]
    abelian = info["kind"] == "abelian"
    a0, b0 = tuple(presentation["a"]), tuple(presentation["b"])

    def key(a, b):
        return _canonical_abelian(info, a, b) if abelian else (tuple(sorted(a)),
                                                               tuple(sorted(b)))
    seen = {key(a0, b0)}

    def emit(a, b, move):
        if not a or not b:
            return None
        k = key(a, b)
        if k in seen:
            return None
        seen.add(k)
        child = dict(presentation, a=tuple(a), b=tuple(b))
        return child, move

    sides = {"a": a0, "b": b0}
    if "replace" in moves:
        for side in ("a", "b"):
            support = sides[side]
            present = set(support)
            for pos, old in enumerate(support):
                for new in elements:
                    if new in present:
                        continue
                    changed = support[:pos] + (new,) + support[pos + 1:]
                    a, b = (changed, b0) if side == "a" else (a0, changed)
                    out = emit(a, b, {"move": "one-term replacement", "side": side,
                                      "removed": old, "added": new})
                    if out:
                        yield out
    if "drop" in moves:
        for side in ("a", "b"):
            support = sides[side]
            if len(support) < 2:
                continue
            for pos, old in enumerate(support):
                changed = support[:pos] + support[pos + 1:]
                a, b = (changed, b0) if side == "a" else (a0, changed)
                out = emit(a, b, {"move": "one-term deletion", "side": side,
                                  "removed": old})
                if out:
                    yield out
    if two_term_samples and rng is not None:
        slots = [("a", i) for i in range(len(a0))] + [("b", i) for i in range(len(b0))]
        for _ in range(two_term_samples):
            if len(slots) < 2:
                break
            (s1, p1), (s2, p2) = rng.sample(slots, 2)
            new = {"a": list(a0), "b": list(b0)}
            removed = []
            ok = True
            for s, p in ((s1, p1), (s2, p2)):
                g = rng.choice(elements)
                if g in new[s]:
                    ok = False
                    break
                removed.append((s, new[s][p], g))
                new[s][p] = g
            if not ok:
                continue
            out = emit(tuple(new["a"]), tuple(new["b"]),
                       {"move": "two-term replacement",
                        "changes": [{"side": s, "removed": o, "added": g}
                                    for s, o, g in removed]})
            if out:
                yield out


# -- reachability prune --------------------------------------------------------


def reach_threshold(n, k, w, board):
    """The smallest ``d*`` at which ``(n, k, d*, w)`` would strictly improve
    the board: one more than the largest ``d`` among the entries with at
    most ``n`` qubits, at least ``k`` logicals and check weight at most
    ``w`` (1 when there is none). Below ``d*`` some entry is at least as
    good on every axis (`v033_campaign_pilot.board_strict_improvement`).
    """
    best = 0
    for bn, bk, bd, bw in board:
        if bn <= n and bk >= k and bw <= w and bd > best:
            best = bd
    return best + 1


def screening_trials(n, d_star, *, base=100, reference_n=100, exponent=1.5,
                     reference_d=10, cap=20000):
    """The total information-set trials per sector for a candidate.

    ``base`` trials at ``n <= reference_n`` and ``d* <= reference_d``,
    growing as ``(n / reference_n) ** exponent`` and linearly in
    ``d* / reference_d``, at most ``cap``. A 300-trial screen was sound up to
    about ``n = 100`` and badly optimistic above ``n = 300``;
    this is a search-control schedule, not a guarantee of any kind.
    """
    scale = max(1.0, n / reference_n) ** exponent * max(1.0, d_star / reference_d)
    return int(min(cap, math.ceil(base * scale)))


def depth_schedule(n, d_star, *, probe=12, growth=4, **kwargs):
    """Per-stage trial counts: ``probe``, then ``growth`` times more per
    stage, summing to `screening_trials` (``probe`` alone when that is
    smaller)."""
    total = max(probe, screening_trials(n, d_star, **kwargs))
    stages, spent, step = [], 0, probe
    while spent < total:
        step = min(step, total - spent)
        stages.append(step)
        spent += step
        step *= growth
    return stages


def reach_prune(state, d_star, *, sectors=("X", "Z"), seed=0, schedule=None,
                **schedule_kwargs):
    """Probe, then deepen; drop as soon as a witness is lighter than ``d*``.

    Returns a dict: ``drop`` (a validated witness of weight below ``d*``
    exists, so the candidate cannot strictly improve the board), ``d_upper``
    (the lightest witness weight found, an upper bound), ``witnesses``
    (``{side: support}``, each validated by `information_set_witness`),
    ``trials`` (per sector, summed over stages) and ``stages``.

    Sound: a candidate is dropped only on a witness, and its true distance
    is at most that witness's weight, so no candidate whose distance is at
    least ``d*`` is ever dropped. A kept candidate has only an upper bound
    ``d_upper >= d*``; it is a prediction, never a lower bound.
    """
    if schedule is None:
        schedule = depth_schedule(state.n(), d_star, **schedule_kwargs)
    best = {}
    trials = 0
    for stage, count in enumerate(schedule):
        for side in sectors:
            support, _ = information_set_witness(state, side, trials=count,
                                                 seed=seed + 7919 * stage,
                                                 stop_at=d_star - 1)
            if support is not None and (side not in best or len(support) < len(best[side])):
                best[side] = support
        trials += count
        d_upper = min((len(s) for s in best.values()), default=None)
        if d_upper is not None and d_upper < d_star:
            return {"drop": True, "d_upper": d_upper, "witnesses": best,
                    "trials": trials, "stages": stage + 1}
    d_upper = min((len(s) for s in best.values()), default=None)
    return {"drop": False, "d_upper": d_upper, "witnesses": best, "trials": trials,
            "stages": len(schedule)}


def ledger_with_witnesses(state, witnesses):
    """``DistanceLedger.for_constructed`` lowered by the witnesses, through
    the consumer's transport (each is re-validated there)."""
    ledger = DistanceLedger.for_constructed(state)
    if witnesses:
        ledger = ledger.propagate({"op": "C-SKIP"}, state,
                                  observations={s: tuple(v) for s, v in witnesses.items()})
    return ledger


# -- the source ----------------------------------------------------------------


MODES = ("frontier", "same-d")


class NeighbourhoodSource:
    """One-move neighbours of rebuilt board parents (`load_parents`).

    Parents are visited round robin; each visit builds the next ``chunk``
    neighbours of one parent (``moves``, ``two_term_samples``), drops those
    with ``k = 0`` or a disconnected Tanner graph (the board refuses them),
    ranks the rest (``mode``), and, with ``prune``, runs `reach_prune` on
    each before handing it out. ``stats`` counts enumerated, ``k = 0``,
    disconnected, off-target, screened, pruned and kept neighbours, per
    parent family. The beam is not read: the parents are the board's.
    """

    name = "neighbourhood"

    def __init__(self, parents, board_entries, *, mode="frontier", moves=None,
                 two_term_samples=0, prune=True, chunk=256, prune_kwargs=None,
                 name=None):
        if mode not in MODES:
            raise Malformed("neighbourhood mode must be one of %s" % (MODES,))
        self.parents = list(parents)
        self.board = list(board_entries)
        self.mode = mode
        self.moves = tuple(moves or (("replace", "drop") if mode == "same-d"
                                     else ("replace",)))
        self.two_term_samples = two_term_samples
        self.prune = prune
        self.chunk = chunk
        self.prune_kwargs = dict(prune_kwargs or {})
        if name:
            self.name = name
        self._iters = {}
        self._done = set()
        self._pending = []
        self._turn = 0
        self.stats = {}

    def _family_stats(self, family):
        return self.stats.setdefault(family, {
            "enumerated": 0, "k_zero": 0, "disconnected": 0, "off_target": 0, "screened": 0,
            "pruned": 0, "kept": 0, "refused": 0})

    def _iterator(self, index, rng):
        if index not in self._iters:
            parent = self.parents[index]
            self._iters[index] = neighbours(parent["presentation"], moves=self.moves,
                                            two_term_samples=self.two_term_samples,
                                            rng=rng)
        return self._iters[index]

    def _target(self, parent, n, k, w, d_star):
        """Rank key, or ``None`` when the mode skips the neighbour."""
        _, pk, pd, pw = parent["point"]
        if self.mode == "same-d":
            if d_star > pd:
                return None
            if k > pk and w <= pw:
                return (0, -k, w, d_star)
            if k == pk and w < pw:
                return (1, w, -k, d_star)
            return None
        return (max(0, d_star - pd), -k, w)

    def _fill(self, rng):
        """Build the next chunk of one parent's neighbours."""
        live = [i for i in range(len(self.parents)) if i not in self._done]
        if not live:
            return False
        index = live[self._turn % len(live)]
        self._turn += 1
        parent = self.parents[index]
        stats = self._family_stats(parent["family"])
        it = self._iterator(index, rng)
        batch = []
        pulled = 0
        for pres, move in itertools.islice(it, self.chunk):
            pulled += 1
            stats["enumerated"] += 1
            try:
                state = build_presentation(pres)
            except (Malformed, NoDerivation):
                stats["refused"] += 1
                continue
            k = state.k()
            if k < 1:
                stats["k_zero"] += 1
                continue
            if not board_connected(state):
                stats["disconnected"] += 1
                continue
            n, w = state.n(), state.w()
            d_star = reach_threshold(n, k, w, self.board)
            rank = self._target(parent, n, k, w, d_star)
            if rank is None:
                stats["off_target"] += 1
                continue
            batch.append((rank, rng.random(), index, pres, move, state, d_star))
        # A chunk shorter than asked means the iterator is exhausted.
        if pulled < self.chunk:
            self._done.add(index)
        batch.sort(key=lambda item: (item[0], item[1]))
        self._pending.extend(batch)
        self._pending.sort(key=lambda item: (item[0], item[1]))
        return True

    def propose(self, budget, *, beam=None, rng):
        out = []
        while len(out) < budget:
            if not self._pending and not self._fill(rng):
                break
            if not self._pending:
                continue
            _, _, index, pres, move, state, d_star = self._pending.pop(0)
            parent = self.parents[index]
            stats = self._family_stats(parent["family"])
            reach = None
            witnesses = {}
            if self.prune:
                stats["screened"] += 1
                reach = reach_prune(state, d_star, seed=rng.randrange(1 << 30),
                                    **self.prune_kwargs)
                if reach["drop"]:
                    stats["pruned"] += 1
                    continue
                witnesses = reach["witnesses"]
            stats["kept"] += 1
            try:
                ledger = ledger_with_witnesses(state, witnesses)
            except (Malformed, NoDerivation):
                ledger = DistanceLedger.for_constructed(state)
            slug = parent.get("slug")
            out.append({
                "source": self.name, "state": state, "ledger": ledger,
                "n": state.n(), "k": state.k(),
                "provenance": {
                    "operation": "L-GROUP-ALGEBRA",
                    "move": move,
                    "parent": "codes/%s.json" % slug if slug else None,
                    "parent_point": list(parent["point"]),
                    "parent_family": parent["family"],
                    "parent_rebuilt_from": parent["rebuilt_from"],
                    "parent_checks_match": parent["checks_match"],
                    "parent_presentation": presentation_json(parent["presentation"]),
                    "presentation": presentation_json(pres),
                    "reach": None if reach is None else {
                        "d_star": d_star, "d_upper": reach["d_upper"],
                        "trials_per_sector": reach["trials"],
                        "note": "d_upper is a witness upper bound; a kept "
                                "candidate is a prediction"},
                    "mode": self.mode,
                },
            })
        return out

    def exhausted(self):
        return not self._pending and len(self._done) == len(self.parents)

    def report(self):
        return {"mode": self.mode, "moves": list(self.moves), "parents": len(self.parents),
                "per_family": self.stats}


NEIGHBOURHOOD = ("neighbourhood", "neighbourhood-same-d")
"""Source names `machine/experiments/frontier_search_run.py` accepts."""


def neighbourhood_source(name, board, board_entries, *, frontier_only=True, **kwargs):
    """The source ``name`` (one of `NEIGHBOURHOOD`) on the board's frontier
    two-block parents; ``kwargs`` go to `NeighbourhoodSource`."""
    if name not in NEIGHBOURHOOD:
        raise Malformed("unknown neighbourhood source %r" % (name,))
    parents, report = load_parents(board, frontier_only=frontier_only)
    mode = "same-d" if name.endswith("same-d") else "frontier"
    source = NeighbourhoodSource(parents, board_entries, mode=mode, name=name, **kwargs)
    source.rebuild_report = report
    return source
