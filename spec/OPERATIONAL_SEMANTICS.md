# Operational Semantics

**Status:** normative. The transition relation: which terms have an evaluation
derivation, and what state they yield.

This document consolidates the proposal's operational semantics.

---

## 1. The relation

$$
\mathrm{Eval}(m,\,S,\,S')
$$

is a **partial big-step** relation over phase-insensitive presented CSS states.
There is no judgment when a command is inapplicable, and no partial result is
ever exposed: no residual commands, no half-updated states.

$$
\mathrm{Eval}(m\triangleright e,\, S')
\quad\text{when}\quad
\mathrm{EvalExpr}(e,\,S)\ \text{and}\ \mathrm{Eval}(m,\,S,\,S')
$$

**Base rule.** $\mathrm{Eval}(\mathrm{skip}, S, S)$.

**Sequencing.**

$$
\frac{\mathrm{Eval}(m_1,S_0,S_1)\qquad\mathrm{Eval}(m_2,S_1,S_2)}
 {\mathrm{Eval}(m_1;m_2,S_0,S_2)}
$$

If either subcommand is inapplicable the sequence has **no** evaluation
derivation. Associativity and denotational adequacy are
`OBL-SEQUENCE-ASSOCIATIVITY` — proof obligations, **not assumed equations**
(the denotation the adequacy half is stated against is §1a).

## 1a — The derived denotation

The relation above is the **primary** semantics, and the denotation is derived
from it. The disciplines that remain in force: erasure of `steps`, no
consequence and no computation, and the `Option`-shaped carrier.

$$
\llbracket m\rrbracket(S) \;=\;
\begin{cases}
\mathsf{some}\ S' & \text{if } \mathrm{Eval}(m,\,S,\,S'),\\
\mathsf{none} & \text{otherwise,}
\end{cases}
\qquad
\llbracket e\rrbracket \;=\;
\begin{cases}
\mathsf{some}\ S & \text{if } \mathrm{EvalExpr}(e,\,S),\\
\mathsf{none} & \text{otherwise.}
\end{cases}
$$

Adequacy is definitional in this direction: $\mathrm{Eval}(m,S,S')$
holds iff $\llbracket m\rrbracket(S) = \mathsf{some}\ S'$, by the clause
itself. The clause reads $\llbracket m\rrbracket(S) = \mathsf{some}\ S'$ for
the unique $S'$ with $\mathrm{Eval}(m,S,S')$, and $\mathsf{none}$ if
there is none; uniqueness is §4.8's determinism derivation for the five MVP
primitives (`C-SKIP`, `C-DIRECT-SUM`, `C-DELETE-CHECK`, `C-ADD-CHECK`,
`C-SEQUENCE`) and the explicit update functions of the §2 and §4 transitions
(`graftState`, `rebaseState`, and so on) for the rest. The mechanized relation
is literally single-valued (`eval_unique` in `lean/CodeCalculus/Eval.lean`,
one line from `denote_eval`). The denotation adds no rule and
computes no distance (D2), and `steps` is read by no `Eval` premise, so
erasing it loses nothing (D1). A command with no derivation denotes `none`,
and no partial result is ever exposed (`W10`) — the `Option` carrier is the
archived decision's.

The mechanization carries the same reading: `denoteExpr`, `denote` and the
equivalence theorems `denoteExpr_eval`, `denote_eval`
(`denote m S = some S' ↔ Eval m S S'`) in
[`lean/CodeCalculus/Eval.lean`](../lean/CodeCalculus/Eval.lean).
`OBL-SEQUENCE-ASSOCIATIVITY` is unchanged by this subsection — no obligation
status changes here.

## 2. Kernel rules and in-scope construction transition

Each rule carries: a typed signature; applicability preconditions; an explicit
update of the check structure; an explicit update of presentation data; output
well-formedness; and sound property judgments where available
([`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md)).

### `C-SKIP`

No preconditions. State unchanged; one `skip` record appended to `steps`.

### `C-DIRECT-SUM`

$$
\mathrm{EvalExpr}(S_1\oplus S_2,\,S)
$$

premises: $Q_1\cap Q_2=\varnothing$ and
$\mathsf{used}_1\cap\mathsf{used}_2=\varnothing$. Result: $Q=Q_1\cup Q_2$, rows
concatenated, identifier sets unioned. Both collisions make the constructor
**inapplicable**.

### `C-DELETE-CHECK`

$$
\frac{\mathrm{DisplayedGenerator}(r,\mathsf{pres})\qquad
 \mathrm{Independent}(r;\mathsf{pres})}
 {\mathrm{Eval}(\mathrm{delete}_r,\,C,\,C')}
$$

$C'$ removes exactly the selected generator. The qubit namespace is unchanged; the
identifier is **retired but stays in `used`**.

### `C-ADD-CHECK`

$$
\frac{r\in Z^\perp\qquad r\notin X}
 {\mathrm{Eval}(\mathrm{addStab}_{r:X},\,C,\,C')}
\qquad
\frac{r\in X^\perp\qquad r\notin Z}
 {\mathrm{Eval}(\mathrm{addStab}_{r:Z},\,C,\,C')}
$$

The premises are the standard CSS commutation and same-sector independence
conditions, **with both complements taken inside $\mathbb{F}_2^Q$**
([`STATE_MODEL.md`](STATE_MODEL.md) §1): $r\in Z^\perp$ presupposes
$r\in\mathbb{F}_2^Q$, i.e. $\mathrm{supp}(r)\subseteq Q$. A candidate row
whose support leaves $Q$ fails the premise and the outcome is **no derivation**,
not malformation — the term is well-typed, and the same row applies against a
state whose namespace contains its support (probe `W22`). Reading $Z^\perp$ as a
bare dot product accepts such a row and produces a display that satisfies I1–I5
while not being a code on $Q$. The identifier is minted **canonically** — there
is no fresh-name choice.

**Capacity premise (H-4, decided 2026-10-31; aligned 2026-11-11).** The mint must exist: the fixed enumeration of 70,000 identifiers
(`STATE_MODEL.md` I3) is not exhausted by $\mathsf{used}$. When every
identifier is in $\mathsf{used}$ the command is inapplicable, a
no-derivation outcome and not a malformation. The same premise, one mint per
new row, governs every minting rule: `E-GRAFT` (the $m-1$ adjacent-product
rows), `P-REBASE` (the $m$ mixes, §4.26), `E-EXTEND` (one per addition,
§4.30), and `E-GLUE` (one per seam check, §4.31). `machine/priced_calculus.py`
raises `NoDerivation` at exhaustion, and `lean/CodeCalculus/Eval.lean` carries
the premise on the five rules (`canonicalMint s.used < totalIdentifiers` for
`Eval.add`, `MintsWithinCapacity` for the multi-mint rules), with
`eval_used_within_capacity` showing that no evaluation mints an identifier
outside the enumeration.

**Gauging-as-merge boundary (face-set model only).** A gauging step equals a
one-face union merge iff the added row is the face boundary of a defect face
(edge-present, unchecked) — the merge is defect filling. On a defect-free patch
no gauging step is a merge. Multi-defect combined gauging ($k-1$) differs from
multi-face filling ($k-|D'|$). This is an identification under the face-set
model; the remainder (graft as a one-qubit split; check deletion as a mapping
cone or sui generis) is open. Source: *code-deformation* claim 15.10
(Theorem 22.1 + Corollary 22.2).

### `C-SEQUENCE`

The rule in §1.

**Order dependence (face-set model only).** Sequencing is not commutative in
general. Punch and fuse commute iff the punched faces are disjoint from the
fusion partner's face set; when they are not disjoint, order moves the
distance (punch-then-fuse $d_Z=5$ versus fuse-then-punch $d_Z=4$ on the
frame+plug family). Sequence certificates must record row order. This is a
conditional statement about the face-set model, not a claim about general
schedules. Source: *code-deformation* claims 15.8 (Prop. 20.2) and 15.9
(Witness 20.3).

### `E-GRAFT`

**Introduced in:** `stdCSS-2`.

For a qubit $q\in Q$, selected sector $\tau\in\{X,Z\}$, and ordered list
$\vec r=(r_1,\ldots,r_m)$ of displayed $\tau$-rows, the list must name exactly
all selected-sector rows whose supports contain $q$. The move is inapplicable
when the list is empty, incomplete, duplicated, or names a non-live row.

The transition removes $q$ from $Q$ and retires the listed row identifiers.
It inserts canonically named $\tau$-rows for the adjacent products
$r_i+r_{i+1}$, restricted to $Q\setminus\{q\}$, for $1\le i<m$; selected-sector
rows not touching $q$ are retained. Every opposite-sector row is retained with
$q$ removed from its support. The ordered chain is part of the command, so the
transition is deterministic for a fixed state and command. The $m-1$ minted
identifiers are subject to the capacity premise of the `C-ADD-CHECK` card: past the enumeration's capacity the graft is inapplicable.

Ambient containment (W22 reading). Every row the transition introduces or
transforms has support in the new namespace $Q'=Q\setminus\{q\}$: surviving
selected-sector rows are $q$-free by construction (they were not in the
touching chain), every opposite-sector row is shortened at $q$, and each minted
adjacent-product row $r_i\oplus r_{i+1}$ has $q$-coordinate $0$ because $q$
belongs to both endpoints, so its support lies in $Q'$. No row leaves the
ambient space $\mathbb{F}_2^{Q'}$; a constructed row that did would be
malformed at the encoding, not a no-derivation.

Applicability additionally requires that the result is CSS-orthogonal, that
both displayed sectors remain independent, that $k'=k$, and that every
remaining qubit is touched by at least one check of each sector. The grafted
qubit must also belong to at least one opposite-sector row. This guard
restricts the admitted domain to the source's modeling regime and carries no
distance rationale: the relation it was introduced to protect, the source's
spliced-sector-unchanged relation $d'_\tau=d_\tau$, is refuted with the guard
in place (§4.20), and no derivation of this document reads the guard (§4.13's
sector arguments use only a nonempty chain, and the Lean well-formedness
proof `wf_graftState` takes neither guard as a hypothesis; ,
`OBL-GRAFT-TRANSITION-SOUNDNESS` row). The
coverage condition and this opposite-sector condition are empirical modeling
guards from the admitted graft relation, not general theorems about all CSS
families. A failed condition gives no derivation. Conditional distance prices
are not read by this state transition; they enter only in the judgment layer.
Output well-formedness and the conditional distance rule remain subject to
`OBL-GRAFT-TRANSITION-SOUNDNESS` and `OBL-JUDGMENT-SOUNDNESS`.

### `L-HGP`

**Introduced in:** `stdCSS-3` candidate (admitted 2026-11-11;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{hgp}(H_1, H_2), S)
$$

Typed inputs: binary matrices $H_1 \in \mathbb{F}_2^{m_1 \times n_1}$ and
$H_2 \in \mathbb{F}_2^{m_2 \times n_2}$ with $m_i, n_i \ge 1$, given row by
row. Applicability: the inputs are well-typed (rows of equal length, entries
in $\{0, 1\}$); every well-typed input evaluates. State update: the qubit set
is $Q = \{0, \ldots, n-1\}$ with $n = n_1 n_2 + m_1 m_2$, the left qubit
$(i, j)$ for $i < n_1$, $j < n_2$ at label $i n_2 + j$ and the right qubit
$(a, b)$ for $a < m_1$, $b < m_2$ at label $n_1 n_2 + a m_2 + b$. The natural
$X$-rows, one per pair $(a, j)$, have support
$\{(i, j) : H_1[a, i] = 1\} \cup \{(a, b) : H_2[b, j] = 1\}$; the natural
$Z$-rows, one per pair $(i, b)$, have support
$\{(i, j) : H_2[b, j] = 1\} \cup \{(a, b) : H_1[a, i] = 1\}$. The displayed
rows are the retained display of the natural rows (§4.34: within each
sector, in index order, a natural row is kept when it lies outside the span
of the rows of its sector kept before it), with identifiers minted
canonically from the empty used set, $X$-rows first; $\mathsf{used}$ is the
set of minted identifiers. Ambient membership: every natural row has support
in $Q$ by construction. Inapplicability: none beyond malformed input (a
matrix that is not binary or not rectangular is malformed at the encoding).
Output well-formedness, $n$, and $k = k_1 k_2 + k_1^{T} k_2^{T}$, with
$k_i = n_i - \mathrm{rank}(H_i)$ and $k_i^{T} = m_i - \mathrm{rank}(H_i)$,
are derived in §4.34. No distance rule is attached (§4.34, *Distances*).

### `L-LIFTED`

**Introduced in:** `stdCSS-3` candidate (admitted 2026-11-11; generalized to
finite nonabelian groups 2026-11-22; `transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{lift}_G(A, B), S)
$$

Typed inputs: a finite group $G$ of order $\ell = |G|$, given either as a finite
abelian group $G = \mathbb{Z}_{\ell_1} \times \cdots \times \mathbb{Z}_{\ell_r}$
by its cyclic orders (the empty product is the trivial group, enumerated by
exponent tuples in lexicographic order) or (since 2026-11-22) as a finite
(possibly nonabelian) group by an explicit $\ell \times \ell$ multiplication
table on $\{0, \dots, \ell - 1\}$ (or permutation generators generating a finite
group table in lexicographic closure order), and base matrices
$A \in \mathbb{F}_2[G]^{m_A \times n_A}$ and
$B \in \mathbb{F}_2[G]^{m_B \times n_B}$, an entry being a finite list/set of
elements of $G$ with repeated terms cancelling modulo $2$. With $\mathrm{idx}(g)$
the enumeration index of $g \in G$ and $g^{-1}$ its group inverse, write
$x^* = \sum_{g \in x} g^{-1}$ for the antipode involution on $\mathbb{F}_2[G]$,
$L(x)$ for the **left regular representation** of $x \in \mathbb{F}_2[G]$ (the
$\ell \times \ell$ binary matrix with $L(x)[h, k] = 1$ iff $h k^{-1}$ is a term
of $x$, so $L(x)^T = L(x^*)$), and $R(y)$ for the **right regular
representation** of $y \in \mathbb{F}_2[G]$ (the $\ell \times \ell$ binary
matrix with $R(y)[h, k] = 1$ iff $k^{-1} h$ is a term of $y$, so
$R(y)^T = R(y^*)$). When $G$ is abelian, $h k^{-1} = k^{-1} h$ (written
additively as $h - k$), so $R(y) = L(y)$ entry for entry and abelian inputs are
preserved conservatively. Applicability: well-typed inputs only (a table that violates closure, associativity, identity, or invertibility is malformed at the encoding).
State update: the qubits are the left triples $(i, j, g)$ at label
$(i n_B + j)\ell + \mathrm{idx}(g)$ and the right triples $(a, b, g)$ at
label $n_A n_B \ell + (a m_B + b)\ell + \mathrm{idx}(g)$, so that
$n = \ell (n_A n_B + m_A m_B)$. The natural $X$-rows, one per triple
$(a, j, h)$, carry row $h$ of $L(A[a, i])$ on the left qubits $(i, j, g)$,
$g \in G$, for every $i$, and row $h$ of $R(B[b, j]^{*})$ on the right qubits
$(a, b, g)$ for every $b$; the natural $Z$-rows, one per triple $(i, b, h)$,
carry row $h$ of $R(B[b, j])$ on the left qubits $(i, j, g)$ for every $j$
and row $h$ of $L(A[a, i]^{*})$ on the right qubits $(a, b, g)$ for every
$a$. The displayed rows are the retained display with canonically minted
identifiers, $X$-rows first. Over the trivial group the transition is
`hgp(A, B)` read with entries $\{()\}$ for $1$ and $\varnothing$ for $0$.
Output well-formedness and $n$ are derived in §4.34 (abelian) and §4.44
(general finite groups); $k$ is the rank bookkeeping of the output, with no
closed form claimed; no automatic distance rule is attached.

*Coset inputs.* The production $\mathrm{lift}_{G;H}(A, B)$ takes an optional
subgroup argument $H \le G$, given by generators, and selects the coset lift. The block index becomes the left cosets $G/H$,
enumerated by least member index, so $\ell$ above reads $[G:H]$. $A$ acts
through the left action $cH \mapsto gcH$ and $B$ through the right action
$cH \mapsto cnH$. Applicability adds one typing premise: every term of $B$
lies in the normalizer $N_G(H)$, and a term outside it is malformed at the
encoding. With $H$ trivial the transition is the one above, row for row.
Output well-formedness and $n$ are derived in §4.49.

### `L-GROUP-ALGEBRA`

**Introduced in:** `stdCSS-3` candidate (admitted 2026-11-11; generalized to
finite nonabelian groups 2026-11-22; `transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{twoblock}_G(a, b), S)
$$

Typed inputs: a finite group $G$ (abelian by cyclic orders, or nonabelian via an
explicit multiplication table or permutation-generator presentation) as for
`L-LIFTED`, and two elements $a, b \in \mathbb{F}_2[G]$. Applicability:
well-typed inputs only. State update: $n = 2\ell$, the left qubits $(0, g)$ at
label $\mathrm{idx}(g)$ and the right qubits $(1, g)$ at label
$\ell + \mathrm{idx}(g)$; the natural $X$-row $h$ carries row $h$ of $L(a)$ on
the left and row $h$ of $R(b)$ on the right, and the natural $Z$-row $h$ carries
row $h$ of $R(b)^{T} = R(b^*)$ on the left and row $h$ of $L(a)^{T} = L(a^*)$ on
the right, so that the natural check matrices are $H_X = [L(a) \mid R(b)]$ and
$H_Z = [R(b)^{T} \mid L(a)^{T}]$ (which reduces to $[L(a) \mid L(b)]$ and
$[L(b)^T \mid L(a)^T]$ when $G$ is abelian); the displayed rows are the retained
display with canonically minted identifiers. The transition equals, row for row,
`lift_G((a), (b^*))` (§4.34, §4.44). Output well-formedness and
$k = 2\ell - \mathrm{rank}[L(a) \mid R(b)] - \mathrm{rank}[L(b) \mid R(a)]$
(reducing to $2(\ell - \mathrm{rank}[L(a) \mid L(b)])$ when $G$ is abelian) are
derived in §4.34 and §4.44; no automatic distance rule is attached.

*Cyclic-polynomial presentation (2026-11-27).* For $G = \mathbb{Z}_P$ the two
elements may be given as polynomials $f(x) = \sum_{e \in E_f} x^e$ and
$g(x) = \sum_{e \in E_g} x^e$ in $\mathbb{F}_2[x]/(x^P - 1)$ by their exponent
lists, or as families $(f_m)$, $(g_m)$ with an index selecting one pair. The
presentation denotes $\mathrm{twoblock}_{\mathbb{Z}_P}(a, b)$ with
$a = \{e \bmod P : e \in E_f\}$ and $b = \{e \bmod P : e \in E_g\}$, repeated
terms cancelling in pairs; it is an input presentation of this production, not
a new one, and changes neither the production nor the state update. The natural rows
have weight $|a| + |b|$, and since $\mathbb{F}_2[\mathbb{Z}_P]$ is the quotient
ring above, $k = 2 \deg \gcd(f, g, x^P - 1)$ (`TAXONOMY.md` §3.8,
*Specialization note: polynomial recipe*).

### `A-CONCAT`

**Introduced in:** `stdCSS-3` candidate (admitted 2026-11-11;
`transition-defined`). The constructor is distinct from the `A-CONCAT`
tower price provider of `JUDGMENT_LAYER.md` §2a, which supplies deletion and
exposure prices for the constructed state and remains the only distance
input path for it.

$$
\mathrm{EvalExpr}(\mathrm{concat}(e_O, e_I; \vec B), S)
$$

Typed inputs: the outer factor $O$, the value of $e_O$, a well-formed CSS
state on $N$ qubits; the inner factor $I$, the value of $e_I$, a well-formed
CSS state on $n_{\mathrm{in}}$ qubits with $k_{\mathrm{in}} \ge 1$ logical
qubits; a block list $\vec B = (B_1, \ldots, B_{n_{\mathrm{out}}})$ of
ordered $k_{\mathrm{in}}$-tuples of outer labels that partition $Q_O$, the
position of a label in its block naming the inner logical that encodes it;
and, optionally, representatives, which are $k_{\mathrm{in}}$ $X$-logical
and $k_{\mathrm{in}}$ $Z$-logical representatives of $I$ forming dual bases,
defaulting to the dual logical bases of the inner level data
(`tower_level_data`, `DERIVED_RELATIONS.md` §2a). Applicability:
$k_{\mathrm{in}} \ge 1$ and the inner level data within its enumeration
ceiling; a block list that is not a partition into
$k_{\mathrm{in}}$-tuples is malformed at the encoding. Non-CSS inner codes
are not inputs (the flagged gap of `TAXONOMY.md` §2.14 stands). State
update: $Q = \{0, \ldots, n_{\mathrm{in}} n_{\mathrm{out}} - 1\}$, copy $j$ of
the inner qubits at labels $j n_{\mathrm{in}} + \iota$ for $\iota$ the index
of the inner label; the natural rows are every inner row on every copy,
then every outer row lifted block by block through the representatives
(the lift of an outer row $h$ of sector $\sigma$ carries, on copy $j$, the
$\sigma$-representative of the class $h_j$ read off block $B_j$); the
displayed rows are the retained display, which drops nothing (§4.34), with
canonically minted identifiers. Output well-formedness,
$n = n_{\mathrm{in}} n_{\mathrm{out}}$, and $k = k_O$ are derived in §4.34;
no distance rule is attached.

### `A-PRODUCT`

**Introduced in:** `stdCSS-3` candidate (admitted 2026-11-11;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{product}(e_A, e_B), S)
$$

Typed inputs: two well-formed CSS states $A$ and $B$, the values of $e_A$
and $e_B$. For a factor $F$ write $n_F$ for its number of qubits, taken in
the order of $Q_F$, and $m_X^F$ and $m_Z^F$ for its numbers of displayed
$X$-rows and $Z$-rows, taken in display order. The product structure is
fixed: it is the CSS tensor product of Audoux and Couvreur
(`TAXONOMY.md` §2.13), the middle three terms of the tensor product of the
two factors read as chain complexes ($Z$-rows, then qubits,
then $X$-rows; §4.35). Homological products of longer complexes and mapping
cones are not inputs. Applicability: both factors well-formed; every such
pair evaluates. State update: the qubits are, in this order, the pairs
$(z, x)$ of a $Z$-row $z$ of $A$ and an $X$-row $x$ of $B$ at label
$z m_X^B + x$; the pairs $(i, j)$ of a qubit of $A$ and a qubit of $B$ at
label $m_Z^A m_X^B + i n_B + j$; and the pairs $(x, z)$ of an $X$-row of $A$
and a $Z$-row of $B$ at label $m_Z^A m_X^B + n_A n_B + x m_Z^B + z$. So
$n = m_Z^A m_X^B + n_A n_B + m_X^A m_Z^B$. The natural $X$-rows are, first,
one per pair $(i, x)$ of a qubit of $A$ and an $X$-row of $B$, with support
the pairs $(z, x)$ for which $z$ contains $i$ and the pairs $(i, j)$ for
which $x$ contains $j$; then one per pair $(x, j)$ of an $X$-row of $A$ and
a qubit of $B$, with support the pairs $(i, j)$ for which $x$ contains $i$
and the pairs $(x, z)$ for which $z$ contains $j$. The natural $Z$-rows are,
first, one per pair $(z, j)$ of a $Z$-row of $A$ and a qubit of $B$, with
support the pairs $(i, j)$ for which $z$ contains $i$ and the pairs
$(z, x)$ for which $x$ contains $j$; then one per pair $(i, z)$ of a qubit
of $A$ and a $Z$-row of $B$, with support the pairs $(x, z)$ for which $x$
contains $i$ and the pairs $(i, j)$ for which $z$ contains $j$. The
displayed rows are the retained display (§4.34), with canonically minted
identifiers; this is repair (a) of `TAXONOMY.md` §2.13, the retention
decision being fixed by the index order of this card. The output is a
function of the two displays and not only of the two codes: two displays
of one factor code give outputs with the same $n$ and $k$ that need not be
equal up to relabeling (§4.35). Output well-formedness, $n$, and
$k = k_A k_B$ are derived in §4.35. No distance rule is attached.

### `A-DOUBLE`

**Introduced in:** `stdCSS-3` candidate (admitted 2026-11-11;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{double}_{w,s}(e), S)
$$

Typed inputs: a well-formed CSS state $C$ on $n_C$ qubits, the value of $e$;
a wiring map $w$, which assigns to each displayed row $r$ of $C$ a subset
$w(r)$ of its support, the twisted incidences of $r$; and an optional
sector-duality choice $s$, a flag that is absent or `conjugate`. A wiring
that names an identifier not displayed in $C$, or a qubit outside the row's
support, is malformed at the encoding. State update: the qubits are the
pairs $(q, t)$ of a qubit $q$ of $C$ and a sheet $t \in \{0, 1\}$, at label
$t n_C + \iota(q)$ with $\iota(q)$ the index of $q$ in $Q_C$, so
$n = 2 n_C$. Each displayed row $r$ gives two natural rows $(r, 0)$ and
$(r, 1)$, in display order with sheet $0$ first: the support of $(r, t)$ is
the set of $(q, t)$ for $q$ in the support of $r$ and outside $w(r)$,
together with the $(q, 1 - t)$ for $q \in w(r)$. The sector of $(r, t)$ is
the sector of $r$, except that under `conjugate` the rows of sheet $1$ take
the opposite sector. Applicability: the natural rows of the two sectors
have pairwise even overlap; a wiring for which they do not gives no
derivation. The displayed rows are the retained display with canonically
minted identifiers. The output is a function of the display of $C$ and of
$w$, which is keyed by displayed identifiers. Output well-formedness and
$n$ are derived in §4.35; $k$ is the rank bookkeeping of the output, with
$k = 2 k_C$ for the empty wiring. No distance rule is attached. This card
fixes one mechanism for the record of `TAXONOMY.md` §2.16, the two-sheet
cover of the incidence structure. It does not settle that record's
factorization question (§4.35).

### `L-BALANCED`

**Introduced in:** `stdCSS-3` candidate (admitted 2026-11-11; generalized to
finite nonabelian groups 2026-11-22; `transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{balanced}_G(H_1, \alpha_1; H_2, \alpha_2), S)
$$

Typed inputs: a finite group $G$ (abelian by cyclic orders, or nonabelian via an
explicit multiplication table or permutation-generator presentation), as for
`L-LIFTED`; binary matrices $H_1 \in \mathbb{F}_2^{m_1 \times n_1}$ and
$H_2 \in \mathbb{F}_2^{m_2 \times n_2}$; a right permutation action $\alpha_1$
of $G$ on the row and column index sets of $H_1$
($\alpha_1(g h) = \alpha_1(h) \circ \alpha_1(g)$) and a left permutation action
$\alpha_2$ of $G$ on the row and column index sets of $H_2$
($\alpha_2(g h) = \alpha_2(g) \circ \alpha_2(h)$), given by one row permutation
and one column permutation per generator (or per group element). When $G$ is
abelian, right and left actions coincide and the cyclic-generator permutations
commute with orders dividing the cyclic orders. Each $H_c$ must be equivariant:
$H_c[\alpha_c^{\mathrm{row}}(g)(a), \alpha_c^{\mathrm{col}}(g)(i)] = H_c[a, i]$
for every $g \in G$, row $a$, and column $i$. An input that fails one of these
is malformed at the encoding. Applicability: well-typed inputs only. State
update: $G$ acts on the right on a pair $(x, y)$ of an index of $H_1$ and an
index of $H_2$ by $(x, y) \cdot g = (\alpha_1(g)(x), \alpha_2(g)^{-1}(y))$, so
that its orbits are the classes of the relation
$(\alpha_1(g)(x), y) \sim (x, \alpha_2(g)(y))$. The qubits are the orbits of the
pairs $(i, j)$ of two column indices, then the orbits of the pairs $(a, b)$ of
two row indices, each family in the order of the least pair of an orbit, pairs
compared lexicographically; $n$ is the number of these orbits. There is
one natural $X$-row for each orbit of the pairs $(a, j)$ of a row index of
$H_1$ and a column index of $H_2$, and one natural $Z$-row for each orbit of
the pairs $(i, b)$, in the same order. With $\xi(a, j)$ and $\zeta(i, b)$
the natural rows of `hgp(H₁, H₂)` (the `L-HGP` card), the natural $X$-row of
an orbit $c$ contains the qubit orbit $o$ exactly when an odd number of the
pairs $(a, j) \in c$ have the least pair of $o$ in $\xi(a, j)$; the natural
$Z$-row of an orbit with least pair $(i, b)$ contains the qubit orbit $o$
exactly when an odd number of the qubits of $\zeta(i, b)$ lie in $o$. The
displayed rows are the retained display with canonically minted
identifiers. Over the trivial group the transition is `hgp(H₁, H₂)`, row
for row. Output well-formedness and $n$ are derived in §4.35 and §4.44; $k$ is
the rank bookkeeping of the output, with no closed form claimed. No automatic
distance rule is attached.

### `L-TANNER`

**Introduced in:** `stdCSS-3` candidate (admitted 2026-11-11;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{tanner}(n; \Lambda_X, \Lambda_Z; \iota_X, \iota_Z), S)
$$

Typed inputs: a qubit count $n \ge 1$; two local codes, binary matrices
$\Lambda_X$ with $w_X$ columns and $\Lambda_Z$ with $w_Z$ columns, whose rows
are the local $X$-checks and the local $Z$-checks; and the typed graph with
its embeddings, given as two lists $\iota_X$ and $\iota_Z$. Each entry of
$\iota_X$ is a vertex of the $X$ class with its embedding, an ordered list
of $w_X$ distinct labels below $n$, and each entry of $\iota_Z$ is a vertex
of the $Z$ class with an ordered list of $w_Z$ distinct labels. The graph is
the bipartite incidence structure these lists define: a vertex is incident
to the qubits of its embedding. State update: $Q = \{0, \ldots, n - 1\}$.
The natural rows are, for each vertex of the $X$ class in list order and
each row $\lambda$ of $\Lambda_X$ in order, the $X$-row whose support is the
set of labels at the positions where $\lambda$ is $1$; then the same for
the $Z$ class with $\Lambda_Z$. Applicability: the natural rows of the two
sectors have pairwise even overlap (cross-partition commutation); an input
for which they do not gives no derivation. The displayed rows are the
retained display with canonically minted identifiers. Output
well-formedness and $n$ are derived in §4.35, with a sufficient condition
for the commutation premise when the local codes are tensor codes; $k$ is
the rank bookkeeping of the output. No distance rule is attached, and no
expansion hypothesis is an input of the transition.

### `L-TILE`

**Introduced in:** `stdCSS-3` candidate (admitted 2026-11-11;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{tile}(\tau; \alpha; \beta), S)
$$

Typed inputs: a tile set $\tau$, a nonempty list of tiles, a tile being a
local qubit count $t \ge 1$ with a list of local $X$-row supports and a
list of local $Z$-row supports over $\{0, \ldots, t - 1\}$; a cellulation
$\alpha$, a nonempty list of placements, a placement being a tile of $\tau$
with an ordered list of $t$ distinct site labels (natural numbers), one per
local qubit; and boundary rules $\beta$, a list of pairs of placed sites to
identify and a list of removed checks, each naming a placement, a sector,
and a local row of that placement's tile. Two placements that name one site
share it. State update: the site classes are the classes of the placed
sites under the equivalence generated by the identifications; the qubits
are the site classes in the order of their least site, relabeled
$0, \ldots, n - 1$, so $n$ is the number of site classes. The natural rows
are, placement by placement in list order, the local $X$-rows and then the
local $Z$-rows of the placement's tile that are not removed; the support of
a natural row is the set of site classes that contain an odd number of the
sites of the local row's qubits. Applicability: the natural rows of the two
sectors have pairwise even overlap (interface orthogonality); an assembly
for which they do not gives no derivation. The displayed rows are the
retained display with canonically minted identifiers, so a check imposed
by two placements is displayed once. Output well-formedness and $n$ are
derived in §4.35; $k$ is the rank bookkeeping of the output. No distance
rule is attached.

### `L-NESTED-CSS`

**Introduced in:** `stdCSS-3` / `v0.2.0` (admitted 2026-11-13;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{nested}(H_X, H_Z), S)
$$

Typed inputs: two binary matrices $H_X$ and $H_Z$, each with at least one
row, with the same number $n \ge 1$ of columns. They are read as
parity-check matrices of two classical codes of length $n$, the kernels of
$H_X$ and of $H_Z$. State update: $Q = \{0, \ldots, n - 1\}$. The natural
rows are the rows of $H_X$ in order, each an $X$-row whose support is the
set of columns where the row is $1$, then the rows of $H_Z$ in order as
$Z$-rows. Applicability: every row of $H_X$ has even overlap with every
row of $H_Z$, that is, $H_X H_Z^{T} = 0$, which says that the dual of each
code is contained in the other code (the nesting, §4.36); an input for
which it fails gives no derivation. The displayed rows are the retained
display with canonically minted identifiers, so a sector with no check is
given as one zero row. Output well-formedness, $n$, and the closed form
$k = n - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)$ are derived in §4.36. No
distance rule is attached, and no classical distance is an input of the
transition.

### `L-MAPPING-CONE`

**Introduced in:** `stdCSS-3` / `v0.3.0` (admitted 2026-11-18;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{cone}(\partial_A, \partial_B, f_1, f_0), S)
$$

Typed inputs: four binary matrices $\partial_A$, $\partial_B$, $f_1$, $f_0$,
with $\partial_A$ of shape $a_1 \times a_0$, $\partial_B$ of shape
$b_1 \times b_0$, $f_1$ of shape $a_1 \times b_1$, and $f_0$ of shape
$a_0 \times b_0$. They are read as the differentials and chain map of two
two-term complexes $A$ and $B$ over $\mathbb{F}_2$. State update:
$Q = \{0, \ldots, a_0 + b_1 - 1\}$, with the first $a_0$ labels the
basis of $A_0$ and the remaining $b_1$ labels the basis of $B_1$. The
natural $Z$-rows are, for each basis element of $A_1$, the support of
$\delta_2(a_1) = (\partial_A a_1, f_1 a_1)$, and the natural $X$-rows
are, for each basis element of $B_0$, the support of the corresponding row
of $\delta_1(a_0, b_1) = f_0 a_0 + \partial_B b_1$. Applicability: the
chain-map premise $\partial_A f_0 = f_1 \partial_B$ (equivalently $\partial_A f_0 + f_1 \partial_B = 0 \pmod 2$, of shape $a_1 \times b_0$); an input for which
it fails gives no derivation. Under the premise the natural rows of the two
sectors have pairwise even overlap, so the retained display is well-formed.
The displayed rows are the retained display with canonically minted
identifiers. Output well-formedness, $n = a_0 + b_1$, and
$k = a_0 + b_1 - \mathrm{rank}(\text{natural }X) - \mathrm{rank}(\text{natural }Z)$
are derived in §4.41. No distance rule is attached: the ledger starts at
$[0, +\infty)$, and the conditional sector-distance cells are
$\min(D_B, D_A)$ as recorded in `JUDGMENT_LAYER.md` §2g.

### `L-EMPTY`

**Introduced in:** `stdCSS-3` / `v0.3.0` (admitted 2026-11-19;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{empty}, S)
$$

Typed inputs: none (`()`). State update: $Q = \varnothing$, empty display
(`rows = []`), empty `used`. Applicability: always applicable. Output
well-formedness ($n = 0$, $k = 0$) and semantic distance ($d_X = d_Z = d = +\infty$)
are derived in §4.43. No automatic distance rule is attached beyond §2g.

### `L-FREE`

**Introduced in:** `stdCSS-3` / `v0.3.0` (admitted 2026-11-19;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{free}(Q), S)
$$

Typed inputs: a finite set $Q \subset \mathbb{N}$ of distinct nonnegative
qubit labels, stored in strictly increasing order. State update: $Q$, empty
display (`rows = []`), empty `used` (`free(∅) ≡ empty`). Applicability: always
applicable for a well-typed $Q$. Output well-formedness ($n = |Q|$, $k = |Q|$)
and semantic distance ($d_X = d_Z = d = 1$ for $Q \neq \varnothing$, $+\infty$
for $Q = \varnothing$) are derived in §4.43. No automatic distance rule is
attached beyond §2g.

### `A-PULLBACK`

**Introduced in:** `stdCSS-3` / `v0.3.0` (admitted 2026-11-19;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{pullback}(e_1, e_2, e_I; \phi_1, \phi_2), S)
$$

Typed inputs: three state expressions $e_1, e_2, e_I$ evaluating to well-formed
CSS states $C_1, C_2, I$, together with total qubit maps $\phi_1 : Q_1 \to Q_I$
and $\phi_2 : Q_2 \to Q_I$. State update: the qubits are the fiber-product pairs
$P = \{(q_1, q_2) \in Q_1 \times Q_2 : \phi_1(q_1) = \phi_2(q_2)\}$ in
lexicographic order ($Q_1$ outer, $Q_2$ inner), relabeled $0, \dots, n - 1$ where
$n = |P|$. The natural rows are, for each displayed row $r$ of $C_1$ in order,
its pullback $\pi_1^*(r) = \{i \in \{0,\dots,n-1\} : q_1^{(i)} \in \mathrm{supp}(r)\}$
in the same sector, followed by, for each displayed row $r$ of $C_2$ in order,
its pullback $\pi_2^*(r) = \{i \in \{0,\dots,n-1\} : q_2^{(i)} \in \mathrm{supp}(r)\}$
in the same sector. The displayed rows are the retained independent display
(§4.34) with canonically minted identifiers from empty `used`. Applicability:
(i) $\phi_1$ and $\phi_2$ are **CSS code morphisms** into $I$, i.e., for each
$i \in \{1, 2\}$ and every displayed $\sigma$-row $r$ of $C_i$, its
$\mathbb{F}_2$-pushforward $(\phi_i)_*(\mathrm{supp}(r)) = \{y \in Q_I : |\phi_i^{-1}(y) \cap \mathrm{supp}(r)| \equiv 1 \pmod 2\}$
lies in the $\sigma$-row space of $I$; and (ii) the natural rows of the two
sectors on $0, \dots, n - 1$ have pairwise even overlap ($X \perp Z$). A failed
premise gives no derivation. Output well-formedness and $n$ are derived in §4.43;
$k$ is the rank bookkeeping of the output. No distance rule is attached.

### `A-PUSHOUT`

**Introduced in:** `stdCSS-3` / `v0.3.0` (admitted 2026-11-19;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{pushout}(e_1, e_2, e_S; \psi_1, \psi_2), S)
$$

Typed inputs: three state expressions $e_1, e_2, e_S$ evaluating to well-formed
CSS states $C_1, C_2, S$, together with total qubit maps $\psi_1 : Q_S \to Q_1$
and $\psi_2 : Q_S \to Q_2$. State update: form the disjoint union
$Q_1 \sqcup Q_2$ (tagged $(0, q_1)$ for $q_1 \in Q_1$ and $(1, q_2)$ for
$q_2 \in Q_2$) and quotient by the equivalence relation $\sim$ generated by
$(0, \psi_1(s)) \sim (1, \psi_2(s))$ for all $s \in Q_S$. Order the equivalence
classes by first appearance in $[(0, q_1) : q_1 \in Q_1] \mathbin{++} [(1, q_2) : q_2 \in Q_2]$
and relabel $0, \dots, n - 1$ where $n = |Q_1 \sqcup_{Q_S} Q_2|$. The natural
rows are, for each displayed row $r$ of $C_1$ in order, its $\mathbb{F}_2$-pushforward
to the quotient classes (class $c$ is in the support iff an odd number of
$(0, q_1)$ with $q_1 \in \mathrm{supp}(r)$ lie in $c$), followed by, for each
displayed row $r$ of $C_2$ in order, its $\mathbb{F}_2$-pushforward to the
quotient classes (class $c$ is in the support iff an odd number of $(1, q_2)$
with $q_2 \in \mathrm{supp}(r)$ lie in $c$). The displayed rows are the retained
independent display (§4.34) with canonically minted identifiers from empty
`used`. Applicability: (i) $\psi_1$ and $\psi_2$ are **CSS code morphisms** from
$S$, i.e., for each $i \in \{1, 2\}$ and every displayed $\sigma$-row $r$ of $S$,
$(\psi_i)_*(\mathrm{supp}(r))$ lies in the $\sigma$-row space of $C_i$; and
(ii) the natural rows of the two sectors on $0, \dots, n - 1$ have pairwise even
overlap ($X \perp Z$). A failed premise gives no derivation. Output
well-formedness and $n$ are derived in §4.43; $k$ is the rank bookkeeping of
the output. No distance rule is attached.

### `L-PAIR-PARTITION`

**Introduced in:** `stdCSS-3` / `v0.3.1` (admitted 2026-11-22;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{pair\_partition}(p;\, B_X, B_Z),\, S)
$$

Typed inputs: a lift size $p \ge 1$ and two block matrices
$B_X \in (\mathbb{Z}_p^\times \times \mathbb{Z}_p)^{J_X \times L}$ and
$B_Z \in (\mathbb{Z}_p^\times \times \mathbb{Z}_p)^{J_Z \times L}$ with
$J_X, J_Z \ge 1$ and an even number of block columns $L \ge 2$. Each block
descriptor $(a, b)$ specifies the $p \times p$ affine permutation matrix
$A(a, b)$ over $\mathbb{Z}_p$ with entry $(A(a, b))_{u, v} = 1$ iff
$v \equiv a u + b \pmod p$ (when $a = 1$, $A(1, b)$ is the circulant
permutation matrix of CPM-PP; for general unit $a \in \mathbb{Z}_p^\times$ with
$\gcd(a, p) = 1$, it is an APM-PP block). State update: the qubits are the
pairs $(c, v)$ of a block column $c \in \{0, \dots, L - 1\}$ and a lift
coordinate $v \in \{0, \dots, p - 1\}$ at label $c p + v$, so
$n = L \cdot p$. The natural $X$-rows are, for each $r \in \{0, \dots, J_X - 1\}$
and $u \in \{0, \dots, p - 1\}$ in lexicographic order, the row supported on
$\{c p + ((a^X_{r, c} u + b^X_{r, c}) \bmod p) : 0 \le c < L\}$ where
$(a^X_{r, c}, b^X_{r, c}) = B_X[r, c]$; the natural $Z$-rows are, for each
$s \in \{0, \dots, J_Z - 1\}$ and $u \in \{0, \dots, p - 1\}$ in lexicographic
order, the row supported on
$\{c p + ((a^Z_{s, c} u + b^Z_{s, c}) \bmod p) : 0 \le c < L\}$ where
$(a^Z_{s, c}, b^Z_{s, c}) = B_Z[s, c]$. The displayed rows are the retained
independent display (§4.34) with canonically minted identifiers from empty
`used`. Applicability: (i) $p \ge 1$, $L \ge 2$ is even, and every slope $a$ in
$B_X, B_Z$ is a unit modulo $p$ ($\gcd(a, p) = 1$); and (ii) for every
block-row pair $(r, s)$, the $L$ block columns partition into $L/2$ pairs
$\{c_1, c_2\}$ on which the relative affine maps
$A(a^X_{r, c}, b^X_{r, c})\, A(a^Z_{s, c}, b^Z_{s, c})^T$ coincide, so that the
natural $X$- and $Z$-rows have pairwise even overlap ($H_X H_Z^T = 0 \pmod 2$).
A failed premise gives no derivation. Output well-formedness and $n = L \cdot p$
are derived in §4.46; $k$ is the rank bookkeeping of the output. No automatic
distance rule is attached.

### `PP-SCALE`

**Introduced in:** `stdCSS-3` / `v0.3.1` (promoted 2026-11-22;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{pp\_scale}(e;\, P),\, S)
$$

Typed inputs: a state expression $e$ evaluating to a well-formed CSS state
$C_0$ that is **PP-presented** (accompanied by a typed PP-parameter bundle
$B = (M, Q, (e_j), \lambda, \theta, \text{conventions})$ extracted from $C_0$ at
base size $P_0$, or its evaluated target block matrices $B_X(P), B_Z(P)$ over
$\mathbb{Z}_P$), together with a target lift size $P \ge 2$. State update:
construct a **new** CSS state $C'$ on $n' = L \cdot P$ qubits
$Q' = \{0, \dots, L \cdot P - 1\}$. From the bundle $B$ at target size $P$, the
slopes are $a_q(P) = \prod_j r_j(P)^{\mathcal{Q}_{qj}} \pmod P$ (with $r_j(P)^{e_j} \equiv 1 \pmod P$)
and the shifts are $b(P) = G(P)\,\theta \pmod P$ (where $G = V C$ from the Smith
normal form of the shift congruence matrix); the natural $X$- and $Z$-rows are
assembled from the resulting $A(a, b)$ blocks as in `L-PAIR-PARTITION`. The
displayed rows $\mathsf{pres}'$ are the retained independent display (§4.34)
with identifiers **canonically minted starting from $\mathsf{used}_0$** (the
first elements of the fixed enumeration not in $\mathsf{used}_0$), and
$\mathsf{used}'$ is the union of $\mathsf{used}_0$ with all newly minted
identifiers. No mutation of $C_0$ occurs. The minted identifiers are kept
disjoint from $\mathsf{used}_0$ even though the qubit namespace restarts at $0$
and is therefore not disjoint from $C_0$'s namespace: this preserves identifier
uniqueness under any later combination, while the non-disjoint (restarted)
qubit namespace reflects that $C'$ is a scaled code rather than a direct
summand of $C_0$, so `C-DIRECT-SUM` does not apply. Applicability: (i) $C_0$ is
well-formed and PP-presented, and all original and target slopes are units;
(ii) the PP conditions (2) hold at $P_0$ and at $P$ (at $P$, checked directly;
    general all-$P$ transfer from SNF is cited from Kasai 2026 §2.1 as
    `proposed (classical)`, not derived here — see §4.47); (iii) when an SNF bundle at $P_0$ is supplied, the
SNF reproduction check at $P_0$ passes; (iv) $P \ge 2$ and $L \ge 2$ is even;
(v) positive logical dimension
$k' = L \cdot P - \mathrm{rank}(H_X') - \mathrm{rank}(H_Z') > 0$, checked
separately (not automatic); and (vi) the generated natural $X$- and $Z$-rows
have pairwise even overlap ($H_X' (H_Z')^T = 0 \pmod 2$). Absence of a
derivation when $k' \le 0$ is part of the partial big-step semantics, not a
failure. Output well-formedness, $n' = L \cdot P$, and $k'$ by rank bookkeeping
are derived in §4.47; $w' = L$ carries (each natural row has one 1 in each of the $L$ block columns); $d, d_X, d_Z$
are `unavailable` automatically unless supplied as priced hypotheses; $r'$ and Tanner
connectivity are recomputed over the generated presentation. No automatic
distance rule is attached.

### `L-SHEAF`

**Introduced in:** `stdCSS-3` (admitted 2026-11-27;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{sheaf}(X, F;\, i),\, S)
$$

Typed inputs: a finite list of cells $c_0, \ldots, c_{m-1}$ of a cell complex
$X$, each with a dimension $\dim c_j \in \mathbb{N}$ and a stalk
$F(c_j) = \mathbb{F}_2^{s_j}$ ($s_j \ge 0$); a finite list of face relations
$(\sigma, \tau, F_{\sigma \to \tau})$ with $\dim \tau = \dim \sigma + 1$ and
restriction map $F_{\sigma \to \tau} : F(\sigma) \to F(\tau)$ an
$s_\tau \times s_\sigma$ binary matrix; and a degree $i \in \mathbb{N}$. The
cochain spaces are $C^d = \bigoplus_{\dim c = d} F(c)$, with basis the pairs
$(c, a)$ of a $d$-cell and a stalk coordinate $a < s_c$, cells in list order and
coordinates increasing; the coboundary $\delta^d : C^d \to C^{d+1}$ has entry
$\delta^d[(\tau, a), (\sigma, b)] = \sum F_{\sigma \to \tau}[a, b]$ over the
listed relations $(\sigma, \tau, \cdot)$, summed over $\mathbb{F}_2$ (a
relation listed twice cancels, as a cellular incidence number does). State
update: $Q = \{0, \ldots, n - 1\}$, $n = \dim C^i$, the labels in basis order
of $C^i$. The natural $X$-rows are, for each basis vector of $C^{i-1}$ in basis
order, the corresponding column of $\delta^{i-1}$ (none when $i = 0$); the
natural $Z$-rows are, for each basis vector of $C^{i+1}$ in basis order, the
corresponding row of $\delta^i$. So $H_X = (\delta^{i-1})^T$ and
$H_Z = \delta^i$; for the constant sheaf on a cellulated surface in degree
$1$ this is the toric convention ($X$-rows vertex stars, $Z$-rows plaquettes).
The displayed rows are the retained display with canonically minted
identifiers from empty `used`. Applicability: (i) every relation names two
listed cells, one dimension apart, with a restriction map of the stated shape;
and (ii) the cochain condition $\delta^i \delta^{i-1} = 0 \pmod 2$, which is
exactly $H_X H_Z^T = 0$, the pairwise even overlap of the natural rows of the
two sectors. It is checked on the input, not assumed: functoriality of $F$ on a
regular cell complex implies it, but the constructor reads only the two
coboundaries it uses. A failed premise gives no derivation. Output
well-formedness, $n = \dim C^i$, and
$k = \dim C^i - \mathrm{rank}\,\delta^{i-1} - \mathrm{rank}\,\delta^i = \dim H^i(X; F)$
are derived in §4.54. No automatic distance rule is attached.


### `L-CLIFFORD-IMAGE`

**Introduced in:** `stdCSS-3` (admitted 2026-11-27, option 2;
`transition-defined`).

$$
\mathrm{EvalExpr}(\mathrm{clifford}(n;\, b;\, U;\, S),\, C)
$$

Typed inputs: a block size $b \ge 1$ with $b \mid n$, giving $m = n/b$ blocks
of $b$ consecutive qubits; a list $S = (g_1, \ldots, g_r)$ of Pauli strings on
$n$ qubits over $\{I, X, Y, Z\}$, the generators of a stabilizer code with
signs omitted (the state model is phase-insensitive); and a list
$U = (M_1, \ldots, M_m)$ of $2b \times 2b$ binary matrices, each symplectic over
$\mathbb{F}_2$, $M_j^{\mathsf T} J_b M_j = J_b$ with $J_b = \begin{pmatrix} 0 & I_b \\ I_b & 0 \end{pmatrix}$,
acting on the block coordinates $(x_{\mathrm{blk}}, z_{\mathrm{blk}})$ of block $j$.
A Pauli is an $x \| z$ vector in $\mathbb{F}_2^{2n}$, and the declared block
Clifford acts blockwise, $g' = Ug$ with $g'_j = M_j (x_{\mathrm{blk}\,j}, z_{\mathrm{blk}\,j})$.
State update: $Q = \{0, \ldots, n - 1\}$; the natural $X$-rows are the
$X$-parts $x(g'_t)$ and the natural $Z$-rows the $Z$-parts $z(g'_t)$ of the
image generators, $t = 1, \ldots, r$; the displayed rows are the retained
independent display with canonically minted identifiers from empty `used`.
So $H_X = (x(g'_t))_t$ and $H_Z = (z(g'_t))_t$.

Applicability: (i) the typing above; (ii) **the split**: for every $t$, the
pure parts $(x(g'_t), 0)$ and $(0, z(g'_t))$ lie in the $\mathbb{F}_2$-span of
$g'_1, \ldots, g'_r$; (iii) the cochain-type condition $H_X H_Z^{\mathsf T} = 0$,
the pairwise even overlap of the natural rows of the two sectors. The
premises are checked on the input and the output, not assumed: a malformed
input (a block size not dividing $n$, a non-symplectic block, a signed or
ill-formed Pauli string) is refused as malformed, and a failure of (ii) or (iii)
gives no derivation.

The constructor takes a stabilizer code as input and emits its CSS image, the
direction the challenge's Clifford-image provenance records direct (`TAXONOMY.md`
§4.4). Under (ii) the image group $\mathcal S' = \langle g'_t \rangle$ is generated
by its pure-$X$ and pure-$Z$ elements, so it is the CSS group of the natural
rows (§4.55 (c)); (iii) is then the commutation of that group. The constructor
adds an input type, not a transport of states: `X-LOCAL-CLIFFORD` (§4.4) stays
deferred. Output well-formedness, $n$ and $k = n - \mathrm{rank}\,S$ are derived
in §4.55. No automatic distance rule is attached: the parent-child relation
depends on the declared block Clifford (`TAXONOMY.md` §4.4, parameter effects),
is not computed, and a supplied bound enters only as a priced hypothesis.

### `L-BRUHAT`

**Introduced in:** `stdCSS-3` (admitted 2026-11-27;
`transition-defined`; patch-level inventory, [`VERSIONING.md`](VERSIONING.md)
§5.3a).

$$
\mathrm{EvalExpr}(\mathrm{bruhat}(M;\, w_1, \dots, w_r;\, p),\, S)
$$

Typed inputs: a Coxeter matrix $M = (m_{st})$ of rank $\rho \ge 1$, symmetric,
with $m_{ss} = 1$ and off-diagonal labels in the crystallographic set
$\{2, 3, 4, 6, \infty\}$, where the label $\infty$ is encoded as `0` (no
other encoding of $\infty$ is accepted); $r \ge 1$ reduced words $w_1, \dots, w_r$ over the
generators; and a degree $p \ge 1$. Each group element $u$ is represented by its
weight $u(\varrho)$ in fundamental-weight coordinates, where
$\varrho = (1, \dots, 1)$ and $s_i$ acts by
$\lambda'_j = \lambda_j - \lambda_i\, a_{ji}$ for the generalized Cartan matrix
$A$ with $a_{ii} = 2$ and $(a_{ij}, a_{ji}) = (0,0), (-1,-1), (-1,-2), (-1,-3),
(-2,-2)$ for $m_{ij} = 2, 3, 4, 6, \infty$ and $i < j$. The selection is the
down-closed union $D = [e, w_1] \cup \dots \cup [e, w_r]$ in the Bruhat order,
enumerated as the products of all subwords of the $w_j$. $D_p$ is its set of
elements of length $p$, ordered lexicographically by weight. State update: the
qubits are $D_p$ at labels $0, \dots, |D_p| - 1$. The natural $X$-rows are, for
each $a \in D_{p-1}$ in order, the row on $\{b \in D_p : a \lessdot b\}$, and
the natural $Z$-rows are, for each $c \in D_{p+1}$ in order, the row on
$\{b \in D_p : b \lessdot c\}$, where $\lessdot$ is the Bruhat cover relation.
The displayed rows are the retained independent display (§4.34) with
canonically minted identifiers from empty `used`. Applicability: (i) the inputs
are typed as above, and a word that is not reduced, an index out of range, no
word, $p = 0$, or a non-crystallographic label is malformed at the encoding;
(ii) the natural rows have pairwise even cross-sector overlap, which §4.50
derives from the thinness of the Bruhat order, so (ii) never fails on a typed
input. Output well-formedness and $n = |D_p|$ are derived in §4.50; $k$ is the
rank bookkeeping of the output. A degree above the top length of $D$ gives
$D_p = \varnothing$ and evaluates to the empty state ($n = k = 0$), the state
`empty` denotes. No automatic distance rule is attached.

### `L-MONOMIAL`

**Introduced in:** `stdCSS-3` (admitted 2026-11-27;
`transition-defined`; patch-level inventory, [`VERSIONING.md`](VERSIONING.md)
§5.3a).

$$
\mathrm{EvalExpr}(\mathrm{monomial}(m;\, \Delta;\, \Gamma),\, S)
$$

Typed inputs: $m \ge 1$ and two lists of generator subsets of the variables
$\{0, \dots, m-1\}$. $\Delta$ and $\Gamma$ are their down-closures in
$2^{[m]} \equiv \mathbb{F}_2^m$, and
$\Delta^\perp = \{A : [m] \setminus A \notin \Delta\}$ is the dual downset.
State update: the qubits are the points of $\mathbb{F}_2^m \setminus \Gamma$ in
increasing bitmask order, so $n = 2^m - |\Gamma|$. The natural $X$-rows are the
evaluations $\mathrm{ev}(x^A)$, restricted to the qubits, for
$A \in \Delta \setminus \Gamma$ in increasing bitmask order, where $x^A(V) = 1$
iff $A \subseteq V$. The natural $Z$-rows are the same evaluations for
$A \in \Delta^\perp \setminus \Gamma$. The displayed rows are the retained
independent display (§4.34) with canonically minted identifiers from empty
`used`; it drops no row. Applicability: $\varnothing \in \Gamma \subseteq
\Delta \subseteq \Delta^\perp$, and every variable index is below $m$. A
violation is malformed at the encoding. Output well-formedness, $n$ and
$k = |\Gamma|$ are derived in §4.51. No automatic distance rule is attached:
the source's closed-form distance enters only as a sourced lower bound or a
validated witness (§4.51, *Distance*). The transversal-$T$ property of the
source is a logical-gate property and stays outside the object language.

### `L-BOOTSTRAP`

**Introduced in:** `stdCSS-3` (admitted 2026-11-27;
`transition-defined`; patch-level inventory, [`VERSIONING.md`](VERSIONING.md)
§5.3a).

$$
\mathrm{EvalExpr}(\mathrm{bootstrap}(H_1, \dots, H_p;\, q, w;\, (I_1, P_1), \dots, (I_s, P_s)),\, S)
$$

Typed inputs: $p \ge 2$ binary matrices $H_i \in \mathbb{F}_2^{m_i \times n_i}$,
read as boundaries $\delta^i : \mathbb{F}_2^{n_i} \to \mathbb{F}_2^{m_i}$;
integers $p > q > w \ge 0$; and $s \ge 1$ solutions $(I_l, P_l)$, each a set
$I_l$ of $t_l$ distinct factor indices with $q < t_l \le p$ and a non-empty list
$P_l$ of distinct $(t_l - q)$-subsets of $I_l$. The tensor complex has degree-$k$
part $C_k = \bigoplus_{|S| = k} \bigotimes_i C^{(i)}_{[i \in S]}$, with
$C^{(i)}_1 = \mathbb{F}_2^{n_i}$ and $C^{(i)}_0 = \mathbb{F}_2^{m_i}$, and
$\delta^T$ applies $\delta^i$ on every factor $i \in T$, mapping the component
$S \supseteq T$ to $S \setminus T$. State update: the qubits are the basis of
$C_q$, components $S$ in increasing mask order and, within a component,
mixed-radix digits with factor $0$ most significant. The natural $X$-rows are
the rows of $\partial_1 = \sum_{|T| = q - w} \delta^T : C_q \to C_w$, one per
basis vector of $C_w$ in the same order. For each solution in order, the
natural $Z$-rows are the columns of
$\partial_2^{l} = \sum_{U \in P_l} \delta^U : C_{I_l} \to C_q$, one per basis
vector of the component $I_l$. The displayed rows are the retained independent
display (§4.34) with canonically minted identifiers from empty `used`.
Applicability: (i) the inputs are typed as above, and a violation is malformed
at the encoding; (ii) the **bootstrap equation**
$R_{I_l}[\partial_1]\, \partial_2^l = 0$ holds in
$\mathbb{F}_2[\delta_1, \dots, \delta_p]/(\delta_i^2)$ for every solution, where
$R_I$ keeps the monomials supported in $I$. A failure of (ii) gives no
derivation. Output well-formedness and $n = \dim C_q$ are derived in §4.52; $k$
is the rank bookkeeping of the output. No automatic distance rule is attached.

### `C-COLUMN-CNOT`

**Introduced in:** `stdCSS-3` / `v0.3.0` (admitted 2026-11-18;
`transition-defined`).

$$
\mathrm{Eval}(\mathrm{cnotSwap}_U, S) = S'
$$

Typed input: an invertible binary matrix $U \in \mathrm{GL}(n, 2)$ on $Q$
(`|Q| = n`). State update: $Q' = Q$, $\mathsf{used}' = \mathsf{used}$, every
displayed $X$-row $x$ transforms to $x U^{-1}$ and every displayed $Z$-row $z$
transforms to $z U^{\mathsf{T}}$ (retaining generator identifiers and sectors;
supports sorted onto the display contract). Malformed when $U$ is not a square
binary matrix of dimension $|Q|$ (with the empty $0 \times 0$ matrix valid at
$|Q| = 0$). Inapplicable (no derivation, no partial state emitted) when $U$ is
a well-typed $|Q| \times |Q|$ binary matrix that is singular over
$\mathbb{F}_2$ ($\det U = 0$, i.e. $U \notin \mathrm{GL}(|Q|, 2)$). Output
well-formedness, single-valuedness, `steps` inertness, $n' = n$, $k' = k$, and
the sector-wise distance windows
$[\lceil L_\sigma / \rho_\sigma^- \rceil, \rho_\sigma U_\sigma]$ are derived
in §4.42 and `JUDGMENT_LAYER.md` §2k.

### `E-LOCAL-HADAMARD`

**Introduced in:** `stdCSS-2` for $T=Q$ and $T=\varnothing$; the split-subset
instance $\varnothing\subsetneq T\subsetneq Q$ is an inventory widening of
the same command on `stdCSS-3` (`VERSIONING.md` §4.2), with the canonical-mint
rule unchanged.

$$
\mathrm{Eval}(\mathrm{hadamard}_T, S) = S'
$$

Typed input: a list $T$ of distinct qubit labels; a list that repeats a label
is malformed (`TERM_LANGUAGE.md` §2). Applicability: $T\subseteq Q$, and the
**row-space splitting guard** holds: for every displayed row $r$ of sector
$\sigma$, the restriction $\mathsf{supp}(r)\cap T$ lies in the $\sigma$ row
span. Restriction to $T$ is linear, so the guard is exactly the condition
$v|_T\in X$ for all $v\in X$ and $w|_T\in Z$ for all $w\in Z$ of
`TAXONOMY.md` §2.12, decided by one span-membership test per displayed row.
$T=Q$ and $T=\varnothing$ satisfy it trivially. A $T\not\subseteq Q$, or a
guard that fails in either sector, gives no derivation.

Call a displayed row **inner** when its support is a nonempty subset of $T$,
**outer** when its support is disjoint from $T$, and **mixed** otherwise.
State update: $Q'=Q$, and the output display is built in **identifier order**
(the order of the fixed identifier enumeration, used both to seed the inner
and outer rows and for the pass over mixed rows).

1. An outer row is retained unchanged.
2. An inner row is retained with its identifier and support; its sector is
   exchanged.
3. A mixed row $r$ of sector $\sigma$ offers two pieces, in this order: the
   outer piece $\mathsf{supp}(r)\setminus T$ in sector $\sigma$, then the inner
   piece $\mathsf{supp}(r)\cap T$ in sector $\bar\sigma$. A piece is kept
   exactly when it is outside the span of the output rows of its sector that
   are already fixed: every inner and outer row landing in that sector (this
   seed is fixed before any piece is considered) and the pieces kept before
   it. The first kept piece of $r$ inherits the identifier $r$. A second kept
   piece receives the canonical mint: the first identifier of the fixed
   enumeration not in $\mathsf{used}$, taken in identifier/emission order. A
   mixed row with no kept piece is retired; its identifier stays in
   $\mathsf{used}$.

$\mathsf{used}'$ is $\mathsf{used}$ together with the minted identifiers, which
are subject to the capacity premise of the `C-ADD-CHECK` card. Because the
displayed rows are read in identifier order rather than display order, the
update is a deterministic function of the state ($\equiv$-input invariant): no
choice is made anywhere. At $T=Q$ every row is inner, and the update is the
sector exchange of every displayed row. At $T=\varnothing$ every row is outer,
and the update is the identity. Output well-formedness, $n'=n$, $k'=k$, $d'=d$,
and the $T$-split sector distances are derived in §4.27.

### `E-SPLIT`

**Introduced in:** `stdCSS-3` / `v0.3.2` (admitted 2026-11-25 by dated
maintainer decision; `transition-defined`, meeting
[`VERSIONING.md`](VERSIONING.md) §4.2; two-state projection refused).

$$
\frac{Q_A \subseteq Q \qquad \forall r \in R,\ \mathrm{DisplayedGenerator}(r,\mathsf{pres}) \qquad \forall \rho \in \mathit{rows},\ \mathrm{Crosses}(\rho, Q_A) \Rightarrow \rho.\mathrm{id} \in R}
 {\mathrm{Eval}(\mathrm{split}_{Q_A; R},\, C,\, C')}
$$

Typed input: a cut $(Q_A, R)$, where $Q_A$ is a finite set of distinct qubit
labels (the *block*, with complement $Q_B = Q \setminus Q_A$) and $R$ is an
explicit finite set of distinct generator identifiers. A displayed row $\rho$
*crosses* $Q_A$ ($\mathrm{Crosses}(\rho, Q_A)$) when its support meets both
$Q_A$ and $Q_B$. $R$ may include displayed rows that do not cross (for example
intra-factor `E-GLUE` seam checks). A list $Q_A$ with duplicate qubit labels or
a list $R$ with duplicate identifiers is **malformed** at the encoding.

Applicability: (1) $Q_A \subseteq Q$; (2) every $r \in R$ is displayed in $C$;
and (3) every displayed row of $C$ that crosses $Q_A$ has its identifier in
$R$. Failure of any premise gives **no derivation** (`no_derivation`, `W10`),
with no partial result. No capacity premise is required because nothing is
minted.

State update: $Q' = Q$; $\mathit{rows}'$ consists of the displayed rows of $C$
whose identifiers are not in $R$, in their order; $\mathsf{used}' =
\mathsf{used}$ (the identifiers in $R$ are retired and stay in `used`; nothing
is minted). Context update: one `E-SPLIT` record is appended to `steps` (inert,
`STATE_MODEL.md` §5); future-$\Pi$ fields $\mathsf{log}$ and $\mathsf{bd}$
follow §1a of [`STATE_MODEL.md`](STATE_MODEL.md).

Factorization, determinism, output well-formedness, $n' = n$, $k' = k + |R| =
k(C'|_A) + k(C'|_B)$, separation at $Q_A$, block-minimum and price
decompositions, conditional block-interval cell soundness, partial inverse
against `E-GLUE`, row-space cut rank, and the binding §4.2 instance-contract
audit are derived in §4.48. Conditional block-interval distance hypotheses are
judgment inputs (`JUDGMENT_LAYER.md` §2a, §2b, §2c, §2f), not command
arguments.

### `P-RELABEL`

**Introduced in:** `stdCSS-3` / `v0.3.3` (admitted 2026-11-27 by dated
maintainer decision; `transition-defined`, meeting
[`VERSIONING.md`](VERSIONING.md) §4.2).

$$
\frac{\sigma\ \text{a bijection given without repetition} \qquad \mathrm{dom}(\sigma) = Q}
 {\mathrm{Eval}(\mathrm{relabel}_\sigma,\, C,\, \sigma C)}
$$

Typed input: a finite relabeling $\sigma$, written as its pairs
$(q, \sigma(q))$ of nonnegative qubit labels. A list that repeats a source label
or an image label does not name a bijection and is **malformed**.
Applicability: the sources of $\sigma$ are exactly $Q$. A source set other than
$Q$, whether it misses a qubit or names a label outside $Q$, gives no
derivation.

State update: $Q' = \sigma(Q)$. Every displayed row keeps its identifier and
sector, and its support becomes $\sigma(\mathsf{supp})$, presented in
increasing order by the display contract. $\mathsf{used}' = \mathsf{used}$, and
nothing is minted or retired. Context update: one `P-RELABEL` record carrying
$\sigma$ is appended to `steps` (inert, `STATE_MODEL.md` §5). Output
well-formedness, determinism, the exact carry of every property in the
inventory, the transport of the ledger, and the conjugation law of
`OBL-PRESENTATION-CONJUGATION` are derived in §4.56.

### `E-DECOUPLE`

**Introduced in:** `stdCSS-3` / `v0.3.3` (admitted 2026-11-27 by dated
maintainer decision; `transition-defined`, meeting
[`VERSIONING.md`](VERSIONING.md) §4.2). This is the certificate-checked
relation of `design/DECOUPLING_CONSTRUCTOR.md` §1–§3 (He, Wang, Song, Gu,
arXiv 2610.40592), taken as a command.

$$
\frac{\mathrm{Eval}(\mathrm{extend}_{\Delta;\vec a};\ \mathrm{cnotSwap}_{U_\gamma},\, C,\, C') \qquad
 |Q| = q\,|G| \qquad \langle C'_X\rangle = \langle T_X\rangle \qquad \langle C'_Z\rangle = \langle T_Z\rangle}
 {\mathrm{Eval}(\mathrm{decouple}_{L;q;A;\gamma;T_X,T_Z},\, C,\, C')}
$$

Typed input: periods $L = (L_1, \dots, L_D)$ with $D \ge 1$ and every
$L_i \ge 1$, which give the torus group
$G = \mathbb{Z}_{L_1} \times \dots \times \mathbb{Z}_{L_D}$ and its group algebra
$R = \mathbb{F}_2[G]$. The cells of $G$ are enumerated in lexicographic order.
Then a site count $q \ge 1$; a list $A$ of ancilla sectors, one per ancilla site
$q + j$; a circuit $\gamma$, a list of gates $\mathrm{SUM}(c, t, f)$ with
$c \ne t$ and $f \in R$, and $\mathrm{SWAP}(a, b)$, on the $q + |A|$ sites; and
target matrices $T_X$, $T_Z$ over $R$ with $q + |A|$ columns. An element of $R$
is a list of exponent tuples of length $D$, reduced mod 2. A site out of range,
a SUM with $c = t$, or a mistyped entry is **malformed**.

**Torus presentation.** The $i$-th label of sorted $Q$ is site $i \bmod q$ of
cell number $\lfloor i/q \rfloor$. Ancilla site $q + j$ of cell number $c$ gets
the label $\max Q + 1 + c\,|A| + j$, and $\Delta$ is the set of these labels.
The ancilla rows $\vec a$ are, cell by cell, the single-qubit row of sector
$A_j$ on each ancilla label. A polynomial matrix $M$ is displayed on the torus
as one row per matrix row $i$ and cell $g$, with support
$\{(g - \alpha, a) : \alpha \in M_{ia}\}$ reduced mod 2.
$\mathrm{SUM}(c, t, f)$ is the set of CNOTs with control $(g + \alpha, t)$ and
target $(g, c)$, over every cell $g$ and every $\alpha \in f$. $U_\gamma$ is the
matrix of the whole circuit over sorted $Q \cup \Delta$, oriented as in the
`C-COLUMN-CNOT` card: $X$-rows map by $U_\gamma^{-1}$ and $Z$-rows by
$U_\gamma^{\mathsf{T}}$.

Applicability: $|Q| = q\,|G|$; the factorization
$\mathrm{extend}_{\Delta;\vec a};\ \mathrm{cnotSwap}_{U_\gamma}$ evaluates; and
the **certificate premise** holds: in each sector, the output rows and the
target display span the same space. A failed premise gives no derivation. The
target's own premise $T_X T_Z^{\dagger} = 0$ is implied by the certificate on
a well-formed output. The consumer checks it first anyway.

State update: $C'$ is the output of the factorization. The carried rows keep
their identifiers and sectors under $U_\gamma$, and the ancilla rows are
canonically minted by the extension (capacity premise of the `C-ADD-CHECK`
card). Output well-formedness, determinism, $n' = n + |A|\,|G|$, $k' = k$, the
sector distance window, and what the certificate does not establish are
derived in §4.57.

### `A-QUOTIENT`

**Introduced in:** `stdCSS-3` / `v0.3.3` (expression production admitted
2026-11-27 by dated maintainer decision; `transition-defined`,
CSS-preserving instance only).

$$
\frac{\mathrm{EvalExpr}(e, C) \qquad G \le \mathrm{Sym}(Q)\ \text{free} \qquad g X = X,\ g Z = Z\ (g \in G) \qquad \pi_* X \perp \pi_* Z}
 {\mathrm{EvalExpr}(\mathrm{quotient}(e; \alpha),\, C/G)}
$$

Typed input: a state expression $e$ and an action $\alpha$, a list of every
element of a finite group $G$ given as a permutation of the namespace $Q$ of
the value of $e$ by its pairs $(q, g(q))$. The list must name each element
once, contain the identity, and be closed under composition. A list that is
not a permutation group of $Q$ listed without repetition is **malformed**. The consumer also takes optional single-qubit Cliffords
$c_g$ (`TAXONOMY.md` §2.15). On qubits a sector-preserving $c_g$ is a Pauli,
which acts only on phases, so the state update ignores it. A sector-swapping or
sector-mixing $c_g$ has no derivation and routes as §2.15 records.

Applicability: the value $C$ of $e$ is well-formed; the action is **free**
(for every $q$ the orbit map $g \mapsto g q$ is injective); both row spaces are
**$G$-invariant** (the image of every displayed row under every $g$ lies in its
own sector's span); and the projected rows of the two sectors commute. The last
premise is implied by the other two (§4.58). A failed premise gives no
derivation.

State update: a fresh namespace $Q' = \{0, \dots, |Q/G| - 1\}$. Qubit $i$ is
the $i$-th orbit, with orbits ordered by their least label. Each displayed row
$r$ projects to $\pi_* r$, whose entry at orbit $o$ is
$|\mathsf{supp}(r) \cap o| \bmod 2$. The output display is the retained
independent display (§4.34) of the projected rows in parent display order,
canonically minted from an empty `used`. Output well-formedness, determinism,
$n' = |Q|/|G|$, the exact rank bookkeeping for $k'$, $w' \le w$, and the
distance boundary are derived in §4.58. The transfer-theorem slot stays
conditional with no usable rule (`JUDGMENT_LAYER.md` §2i).

#### Self-zipping coequalizer instance (`coequalize(e; f, g)`)

**Introduced in:** `stdCSS-3` / `v0.3.3` (expression production admitted
2026-12-03 by dated maintainer decision; `transition-defined`,
CSS-preserving self-zipping instance).

$$
\frac{\mathrm{EvalExpr}(e, C) \qquad \forall (q_1, q_2) \in \mathsf{pairs},\ q_1, q_2 \in Q \qquad \pi_* X \perp \pi_* Z}
 {\mathrm{EvalExpr}(\mathrm{coequalize}(e; f, g),\, C/\!\sim)}
$$

Typed input: a state expression $e$ and a list of identification pairs
$\mathsf{pairs} = [(q_1, q_2), \dots]$ representing parallel maps $f, g : I \to Q$
on the namespace $Q$ of the value of $e$. Any pair with $q_1 \notin Q$ or
$q_2 \notin Q$ is **malformed**.

Applicability: the value $C$ of $e$ is well-formed, and the projected rows of
the two sectors commute ($\pi_* X \perp \pi_* Z$). Unlike `quotient(e; α)`, no
freeness or group-invariance premise is required; projected commutation is
decided directly. A failed commutation premise gives no derivation.

State update: let $\sim$ be the smallest equivalence relation on $Q$ containing
every $(q_1, q_2) \in \mathsf{pairs}$. Order the equivalence classes of $Q/\!\sim$
by their least label and relabel them $0, \dots, n' - 1$, where $n' = |Q/\!\sim|$.
Each displayed row $r$ projects to $\pi_* r$, whose entry at class $c$ is
$|\mathsf{supp}(r) \cap c| \bmod 2$. The output display is the retained
independent display (§4.34) of the projected rows in parent display order,
canonically minted from an empty `used`. Output well-formedness, determinism,
$n' = |Q/\!\sim|$, exact rank bookkeeping for $k'$, $w' \le w$, and the
conditional 1-complex separation bound $d(Q) \ge \min(d(A), \Delta(f, g))$ are
derived in §4.59.

## 3. The two derivations the rules rest on

These are the ranking arguments the deletion and addition laws depend on. Both are
**proved by hand** and recorded with their dated qualifications; both are to be
re-derived mechanically.

**Deletion.** The deleted row is displayed and independent (I2), so removing it
drops the rank of its sector's row space by exactly one and leaves the other
sector unchanged; $Q$ is unchanged. With $k=n-\dim X-\dim Z$: $n'=n$ and
$k'=k+1$. Output well-formedness: removing rows cannot violate $X\perp Z$.

**Addition.** The premise $r\notin X$ (resp. $r\notin Z$) makes $r$ independent of
the target sector's row space, whose rank therefore rises by exactly one: $n'=n$
and $k'=k-1$.

**Both steps are valid because the display spans** — under I1 as definitional). Deleting an independent row from a *spanning* set drops the
span's dimension by one; from a non-spanning independent set it need not, and
§2's addition premise is a row-space condition while display independence is a
span-of-displayed-rows condition. The two coincide **by construction**, not by
hypothesis. The red-team qualification that raised this is kept at
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4 and its disposition in
REDTEAM_D3_SPANNING_2026-10-10.md.

**Distance non-increase under deletion** ($d_X'\le d_X$, $d_Z'\le d_Z$, and
$d'\le d$ by `MIN-ORDER` + `TRANSITIVITY`) and **the skip identity** are recorded
at [`OBLIGATIONS.md`](OBLIGATIONS.md)'s §5.5 and §5.6. The skip
identity is the one obligation discharged to date — `proved`, and **not yet
`promoted`**, since promotion is a human-owned review disposition.


## 4. The dated hand derivations

Folded here 2026-10-11 from OPERATION_SEMANTICS.md §5.
These are **evidence in this repository, not machine-checked proofs**, and each is to be
re-derived mechanically. Their qualifications are retained verbatim, per `AGENTS.md`:
*review findings are dispositions, not silent edits.*

Dated hand derivations behind the
`established` claim-status tags of the proposal. Each is to be re-derived
– — these are not machine-checked. All parameters are the
proposal §3.1 definitions.

**§4.1 — Deletion (`C-DELETE-CHECK`).** The deleted row is displayed and
independent (I2), so removing it drops the rank of its sector's row space by
exactly one and leaves the other sector unchanged; $Q$ is unchanged. With
$k=n-\dim X-\dim Z$: $n'=n$ and $k'=k+1$. Output well-formedness: removing
rows cannot violate $X\perp Z$.

**Qualification (red-team a review finding, 2026-10-10 — DISPOSITIONED the same day, D-3
closed, : reading (A), I1's span clause is
*definitional*).** The pass raised that the step "drops the rank of its sector's
row space by exactly one" is valid **only if the displayed rows span that
sector's row space** — deleting an independent row from a *spanning* set drops
the span's dimension by one; deleting one from a non-spanning independent set
need not — and that §4.2's $r\notin X$ is a *row-space* condition while display
independence is a *span-of-displayed-rows* condition, the two coinciding only
under spanning. **Both derivations above now stand as written**: under reading
(A), $X=\langle rows\_X\rangle$ holds by construction for every well-formed
state, so the coincidence is not a hypothesis but a fact, and $k'=k+1$ and
$k'=k-1$ follow from I1 together with I2 rather than from I2 alone. The
"conditional" branch — under which these two `established` claims would have
needed restating — **was not taken**. The qualification is superseded by this
dated disposition and kept rather than deleted, per `AGENTS.md`. See
REDTEAM_D3_SPANNING_2026-10-10.md
for the disposition record and for what survives it (a review finding, T-4 — repair work in
other artifacts, not here).

**§4.2 — Addition (`C-ADD-CHECK`).** The premise $r\notin X$ (resp.
$r\notin Z$) makes $r$ independent of the target sector's row space, whose
rank therefore rises by exactly one: $n'=n$, $k'=k-1$. *(Qualification a review finding
above covers this step too; the premise is row-space-based and display
independence is span-based — they coincide only under spanning. Note also T-7:
no `C-ADD-CHECK` premise mentions spanning of the existing display, so the gap
under (B) is incompleteness, not unsoundness.)*

**§4.3 — Distance monotonicity under addition.** $X$-type case ($Z$-type
symmetric). $X\subseteq X'$ and $Z'=Z$, so $Z'^\perp\setminus X'\subseteq
Z^\perp\setminus X$ (a subtracted superset shrinks the remainder), and
dually $X'^\perp\subseteq X^\perp$ gives $X'^\perp\setminus Z\subseteq
X^\perp\setminus Z$. Taking minima over subsets (with $+\infty$ for the empty
set) yields $d_X(C')\ge d_X(C)$ and $d_Z(C')\ge d_Z(C)$. The argument uses
CSS stabilizer inclusions only; for gauge constraints the inclusions fail,
which is the proposal's scoping caveat.

**§4.4 — Direct-sum parameters and distances.** Block-disjoint unions give
$n=n_A+n_B$, $\dim X=\dim X_A+\dim X_B$, $\dim Z=\dim Z_A+\dim Z_B$, hence
$k=k_A+k_B$. For distances, orthogonality splits per block:
$Z^\perp=Z_A^\perp\oplus Z_B^\perp$. Then:

- ($\le$) every $u\in Z_A^\perp\setminus X_A$ embeds as
 $(u,0)\in Z^\perp\setminus X$, so $d_X(A\oplus B)\le d_X(A)$; symmetrically
 for $B$; hence $d_X(A\oplus B)\le\min(d_X(A),d_X(B))$.
- ($\ge$) every $(u_A,u_B)\in Z^\perp\setminus X$ has some block outside its
 summand's row space (else it lies in $X$), say $u_A\notin X_A$. Then
 $\mathrm{wt}(u_A,u_B)\ge\mathrm{wt}(u_A)\ge
 d_X(A)\ge\min(d_X(A),d_X(B))$.

So $d_X(A\oplus B)=\min(d_X(A),d_X(B))$, and symmetrically for $d_Z$ with
$X^\perp=X_A^\perp\oplus X_B^\perp$; empty sectors obey the $+\infty$
convention on both sides.

**§4.5 — Deletion distance non-increase.**
Deleting a displayed row drops one generator from its sector's row space and
leaves the other sector and $Q$ unchanged, so $X'\subseteq X$ and $Z'=Z$ (a
deleted $X$ row; the $Z$ case is symmetric). For $d_X$ the forbidden set is
$Z^\perp\setminus X$, and since $X'\subseteq X$,
$Z^\perp\setminus X\subseteq Z^\perp\setminus X'$: removing fewer forbidden
vectors only enlarges the remainder. For $d_Z$, orthogonal complement reverses
inclusion, $X^\perp\subseteq X'^\perp$, so
$X'^\perp\setminus Z\supseteq X^\perp\setminus Z$. In both sectors the
relevant set only grows, and with the $+\infty$ convention for the empty set a
minimum over a superset never exceeds a minimum over a subset. Hence
$d_X(C')\leq d_X(C)$ and $d_Z(C')\leq d_Z(C)$; if either original set was
empty the bound reads $+\infty\leq+\infty$ or a finite value $\leq+\infty$,
both true. The argument uses only CSS stabilizer inclusions (same scoping caveat
as §4.3) and the definition of distance. This is the hand derivation behind the
`upper-bound` row of [`CLAIMS.md`](CLAIMS.md) *MVP
property inventory*; like the others it is evidence, not a machine-checked
proof, and is re-derived in Lean (`ExactDistance.lean`).

**§4.5 full-distance consequence.**
[`CLAIMS.md`](CLAIMS.md) §6 defines
$d(C)=\min(d_X(C),d_Z(C))$. The minimum is monotone non-decreasing in each
argument, so the two sector bounds already derived above jointly give
$$ d(C')=\min(d_X(C'),d_Z(C'))\ \leq\ \min(d_X(C),d_Z(C))\ =\ d(C). $$
The $+\infty$ convention preserves this: $+\infty$ is the top element of the
extended reals, so monotonicity is unaffected. This is a **consequence** of the
two sector bounds, not an independent argument, and it is re-derived
together with them.

**§4.6 — Skip identity.** The
first obligation discharged end to end; the five above back per-operation
properties, this one is a metatheorem about the rule system's own machinery.

**Lemma (framing).** If two states agree on every field except `steps`, then
`Eval` has the same derivability on them. This is not a new assumption: it is
the recorded design decision at
[`STATE_MODEL.md`](STATE_MODEL.md) §2 — *"no `Eval`
premise, conclusion, or property judgment reads `steps`; derivability is
unchanged if `steps` is dropped"* — under the resolution that made `used`,
not `steps`, the semantic field. Write $S_1 \equiv_{\mathrm{sem}} S$ for
agreement on all semantic fields ($Q$, $X$, $Z$, labeled rows, `used`).

**Premises used.** The `C-SKIP` card: the only derivable form of
`Eval(skip,·,·)` is $Eval(\mathrm{skip},S,S)$; state update $S'=S$ on every
semantic field; applicability *none*, so always applicable. The `C-SEQUENCE`
card: $\dfrac{Eval(m_1,S_0,S_1)\quad Eval(m_2,S_1,S_2)}{Eval(m_1;m_2,S_0,S_2)}$.

**Forward ($m \Rightarrow \mathrm{skip};m$).** Assume
$Eval(m,S,S')$. The bare `C-SKIP` rule gives $Eval(\mathrm{skip},S,S)$ with
no premises. Applying `C-SEQUENCE` to that and the assumption yields
$Eval(\mathrm{skip};m,S,S')$, i.e. the left conjunct holds with
$S''=S'$.

**Reverse ($\mathrm{skip};m \Rightarrow m$).** Assume
$Eval(\mathrm{skip};m,S,S'')$. By `C-SEQUENCE` there is an intermediate
$S_1$ with $Eval(\mathrm{skip},S,S_1)$ and $Eval(m,S_1,S'')$. The `C-SKIP`
card forces $S_1\equiv_{\mathrm{sem}}S$ — the rule's conclusion is $S$ itself,
and only the semantically inert step record differs. By the framing lemma,
$Eval(m,S_1,S'')$ is equivalent to $Eval(m,S,S'')$. Hence the right conjunct
holds.

**Sequencing on the right is the same argument.** $Eval(m;\mathrm{skip},S,S''')$
holds iff there is $S_1$ with $Eval(m,S,S_1)$ and $Eval(\mathrm{skip},S_1,S''')$,
and the `C-SKIP` card forces $S'''\equiv_{\mathrm{sem}}S_1$; conversely
$Eval(m,S,S')$ together with the bare skip rule on $S'$ gives
$Eval(m;\mathrm{skip},S,S')$ directly, with no lemma needed. $\square$

**Stronger than the obligation states.** The obligation asserts $S''$ and $S'''$
"agree with $S'$ up to $\equiv$". The derivation delivers more: they agree on
**every field $\equiv$ reads**, and differ only in a field no judgment reads, so
$\equiv$ holds a fortiori. No congruence of `Eval` under $\equiv$ is used or
needed — worth recording, since the review dispositioned the relabeling congruence
narrowly and this obligation was its most likely consumer.

**Standing of this derivation.** Hand-written 2026-10-11, evidence and not a
machine-checked proof; it is re-derived mechanically in the sequencing slice, per the
obligation's *Intended mechanization status*. It discharges the obligation's
`open` evidence status to `proved` and nothing else: `promoted` is a review
disposition and remains human-owned (`AUTHORITY.md` §B1–§B2), so no promotion
occurs here.

## 4.7 — Well-formedness preservation (`OBL-WELL-FORMEDNESS-PRESERVATION`)

Hand derivations, for the five MVP instances. Each assumes the input
state satisfies I1–I5 and the primitive's applicability premises
(`spec/STATE_MODEL.md` §3, §4). Output well-formedness is then checked
invariant by invariant. These are evidence, not machine-checked proofs, and are
re-derived in Lean: the `C-SKIP`, `C-DELETE-CHECK`,
`C-ADD-CHECK`, and `C-SEQUENCE` instances are mechanized in
`lean/CodeCalculus/WellFormedness.lean` (`wf_of_eval`), the
`C-DIRECT-SUM` instance as `directSum_wellFormed`, and the
`E-GRAFT` instance of §4.12 in `lean/CodeCalculus/GraftWellFormedness.lean`
(`wf_graft_of_eval`); `wf_of_eval_all` there lifts preservation to
every command.

**`C-SKIP`.** The rule's state update is $S'=S$ on every semantic field, so
I1–I5 hold of $S'$ by identity. One line.

**`C-DELETE-CHECK`.** Let the deleted row be $r$ in sector $\tau$; the premise
`Independent(r; pres)` gives $r\notin\langle\mathit{rows}_\tau\setminus\{r\}\rangle$.

- I1: if $\tau=X$, then $X'=\langle\mathit{rows}_X\setminus\{r\}\rangle\subseteq X$ and
 $Z'=Z$. Since $X\perp Z$ and a subspace of an orthogonal complement is still
 orthogonal, $X'\perp Z$. The $\tau=Z$ case is symmetric.
- I2: deleting a row from an independent set leaves an independent set; the
 remaining rows of $\tau$ were independent in $S$ by I2 and stay so, and the
 other sector is untouched.
- I3: no identifier is minted or retired; `used` is unchanged; live identifiers
 remain injective and subset of `used`.
- I4, I5: sector labels and provenance are unchanged.

**`C-ADD-CHECK`.** Let the added row be $r$ in sector $\tau$, with support in
$Q$, commuting with the opposite sector (applicability), and independent of
$\tau$'s row space (applicability).

- I1: if $\tau=X$, then $X'=X+\langle r\rangle$ and $Z'=Z$. The commutation
 premise gives $r\perp Z$, and $X\perp Z$ by input I1, so every vector in
 $X'$ is orthogonal to every vector in $Z'$; hence $X'\perp Z'$. The
 $\tau=Z$ case is symmetric.
- I2: the existing $\tau$-rows are independent by input I2; $r$ is not in their
 span by the independence premise; therefore the enlarged set is independent.
 The opposite sector is untouched.
- I3: the new identifier is minted canonically as the first element of the fixed
 enumeration not in `used`, so injectivity and the no-reuse rule hold; `used`
 is updated to include it.
- I4, I5: sector label is fixed by the command; provenance is append-only.

**`C-DIRECT-SUM`.** Inputs $S_A,S_B$ well-formed, with disjoint qubit
namespaces and disjoint `used` sets.

- I1: row spaces are block-disjoint, so $X'=X_A\oplus X_B$ and
 $Z'=Z_A\oplus Z_B$ (as subspaces of $\mathbb F_2^{Q_A\sqcup Q_B}$). Cross-block
 dot products vanish because supports are disjoint, and within each block
 $X_A\perp Z_A$, $X_B\perp Z_B$ by input I1; hence $X'\perp Z'$.
- I2: a linear combination of all rows that is zero splits into a combination
 in block $A$ and one in block $B$, both zero; independence in each block
 (input I2) forces all coefficients zero.
- I3: live identifiers are the union of the two disjoint live sets, hence
 injective; `used` is the union of the disjoint `used` sets, so no reuse and
 canonical minting is preserved.
- I4, I5: sector labels and provenance are inherited blockwise.

**`C-SEQUENCE`.** If $\mathrm{Eval}(m_1,S_0,S_1)$ and
$\mathrm{Eval}(m_2,S_1,S_2)$ with $S_0$ well-formed, then $S_1$ is
well-formed by the instance for $m_1$, and $S_2$ is well-formed by the instance
for $m_2$. By induction on the sequence length, every intermediate state and the
final state satisfy I1–I5.

$\square$

## 4.8 — Primitive determinism, sequencing associativity, and direct-sum laws

Hand derivations. Evidence, not machine-checked; re-derived in Lean (`KernelObligations.lean`).

**`OBL-PRIMITIVE-DETERMINISM`.** Each MVP primitive's state update is a
function of the complete semantic input state and its explicit term data:

- `C-SKIP`: $S'=S$.
- `C-DELETE-CHECK`: the identifier names the row; the output is the input with
 that row removed and `used` unchanged. The canonical mint is not invoked.
- `C-ADD-CHECK`: the new row's support, sector and identifier are determined
 by the term and the canonical mint (first enumeration element not in
 `used`), which is a function of `used`; `used' = used ∪ {id}`.
- `C-DIRECT-SUM`: $Q'=Q_A\sqcup Q_B$, rows' = rows$_A$ + rows$_B$, used' =
 used$_A$ ∪ used$_B$; the disjointness premises are part of applicability.
- `C-SEQUENCE`: $S'=S_2$ where $S_1$ is the unique output of the first command
 and $S_2$ the unique output of the second (induction).

`steps` is semantically inert and is read by no rule, so it cannot affect the
output. Hence on its applicability domain each primitive is functional: two
derivations with the same input and term yield $\equiv$-equal outputs. $\square$

**`OBL-SEQUENCE-ASSOCIATIVITY`.** $\mathrm{Eval}(m_1;m_2,S,S')$ holds iff
there is an intermediate $S_1$ with $\mathrm{Eval}(m_1,S,S_1)$ and
$\mathrm{Eval}(m_2,S_1,S')$. For $(m_1;m_2);m_3$ this requires
$S_{12}$ with $\mathrm{Eval}(m_1;m_2,S,S_{12})$ and
$\mathrm{Eval}(m_3,S_{12},S')$, i.e. $S_1$ with
$\mathrm{Eval}(m_1,S,S_1)$ and $S_2$ with
$\mathrm{Eval}(m_2,S_1,S_2)$ and $\mathrm{Eval}(m_3,S_2,S')$ —
exactly the chain for $m_1;(m_2;m_3)$. When a middle command is inapplicable,
no intermediate exists in either bracketing, so both are undefined together
(`W10`). $\square$

**`OBL-DIRECT-SUM-LAWS`.** Direct sum is $Q'=Q_A\sqcup Q_B$, rows' =
rows$_A$ + rows$_B$, used' = used$_A$ ∪ used$_B$, with disjointness
premises. Set union is associative and commutative, and the summands' rows,
identifiers and supports are retained unchanged; no relabeling occurs. Hence
$(C_A\oplus C_B)\oplus C_C \equiv C_A\oplus (C_B\oplus C_C)$ and
$C_A\oplus C_B \equiv C_B\oplus C_A$ as literal equality. $\square$

**Re-evidenced 2026-10-29.** $\equiv$ reads $Q$ since that date
([`STATE_MODEL.md`](STATE_MODEL.md) §2). The three conclusions of this section
agree on $Q$: a function's two outputs are equal on every field, and the sum's
namespace is the set union $Q_A\sqcup Q_B$, associative and commutative. They
stand as written.


## 4.9 — Partial-inverse laws and frame law for direct-sum blocks

Hand derivations. Evidence, not machine-checked; re-derived in Lean (`KernelObligations.lean`).

**`OBL-PARTIAL-INVERSE-LAWS`.**

- *Add-then-delete.* `add_check` appends a row $r$ with support $s$ that is
 independent of its sector's row space and commutes with the opposite sector;
 `delete_check` on $r$'s (canonically minted) identifier removes exactly that
 row. The displayed rows and row space are restored to the start; `used`
 strictly grows (the minted identifier is retired but retained), so the
 endpoint is not $\equiv$ to the start — only displayed-row and row-space
 identity holds.
- *Delete-then-add.* Deleting $r$ removes it from the display; re-adding
 support $s$ restores the row space and displayed supports, but the mint yields
 a fresh identifier (the retired one is never reused), so the endpoint is
 not $\equiv$ to the start by the identifier-visibility ruling. Multiplicity
 is recorded by the retained identifier history.

$\square$

**`OBL-FRAME-LAW`.**

- *Deletion clause (unconditional).* If $r$ is displayed in exactly one summand
 of $A\oplus B$, its independence and displayedness are per-block properties,
 and `delete_r` on the sum is applicable iff applicable on that summand; the
 result is that summand's deletion result plus the untouched other summand.
 `used` bookkeeping is per-block (the retired identifier stays in the owning
 summand's `used`). Hence the frame law holds.
- *Addition clause (conditional).* If $\mathrm{supp}(r)\subseteq Q_A$,
 then $r$ annihilates $Z_B$ and cannot meet $X_B$, so applicability splits
 per block and holds on the sum iff it holds on $A$. The result is $A'\oplus B$
 provided the allocation-compatibility premise holds:
 $\mathrm{mint}(\mathsf{used}_A\cup\mathsf{used}_B)=
 \mathrm{mint}(\mathsf{used}_A)$, i.e.
 $\mathrm{mint}(\mathsf{used}_A)\notin\mathsf{used}_B$. Every
 identifier before $\mathrm{mint}(\mathsf{used}_A)$ in the fixed
 enumeration lies in $\mathsf{used}_A$, so under the `C-DIRECT-SUM`
 disjointness of the two `used` sets the premise says that
 $\mathsf{used}_B$ starts strictly after $\mathrm{mint}(\mathsf{used}_A)$.
 Without that premise the summands are still applicable but mint
 differently, and the clause fails, which is why it is a hypothesis.

$\square$


## 4.10 — Cross-sector conditional permutation (`OBL-CROSS-SECTOR-PERMUTATION`)

 Evidence, not machine-checked; re-derived in Lean (`KernelObligations.lean`).

Let $m_X$ be a command of $X$-sector type and $m_Z$ a command of $Z$-sector
type, both over the same well-formed single state $S = (Q, X, Z, \mathsf{pres},
\mathsf{used})$. Applicability of each command on $S$ is a decidable property
of $S$ and the command's explicit data (card premises,
`spec/OPERATIONAL_SEMANTICS.md` §2), so for each order either it applies or it
does not. This gives four exhaustive, mutually exclusive situations. The
analysis below is by command pair; there are no summands and no per-sector
$\mathsf{used}_X, \mathsf{used}_Z$ sets — $m_X$ and $m_Z$ act sequentially
on one state.

- **`Delete` / `Delete` ($\mathrm{delete}_{r_X}, \mathrm{delete}_{r_Z}$).**
 Deletions do not mint identifiers and do not change $\mathsf{used}$, and
 opposite-sector deletions do not affect each other's `DisplayedGenerator` or
 `Independent` premises. Both orders apply iff both deletions apply on $S$; when
 both apply the outputs are always $\equiv$-equal (**Case 1**), and otherwise
 **Case 4**.

- **`Delete` / `Add` ($\mathrm{delete}_{r_X}, \mathrm{addStab}_{s:Z}$
 or the symmetric pair).** Because deletion leaves $\mathsf{used}$ unchanged,
 $\mathrm{addStab}$ mints $\mathrm{mint}(\mathsf{used})$ in
 both orders whenever both orders apply, yielding $\equiv$-equal outputs
 (**Case 1**). **Case 3** (exactly one order applies) arises iff $r_X$ is
 displayed and independent in $S$, $s \in \mathbb{F}_2^Q \setminus Z$
 commutes with $\mathit{rows}_X \setminus \{r_X\}$, and
 $s \cdot r_X = 1$: then $\mathrm{delete}_{r_X};\mathrm{addStab}_{s:Z}$
 applies while $\mathrm{addStab}_{s:Z};\mathrm{delete}_{r_X}$
 fails (fixture `W8`). The reverse single-order case
 ($\mathrm{addStab};\mathrm{delete}$ applies while
 $\mathrm{delete};\mathrm{addStab}$ fails) is impossible because
 deleting $r_X$ only shrinks $X$ (weakening $s \in X^\perp$) and leaves $Z$
 untouched.

- **`Add` / `Add` ($\mathrm{addStab}_{r:X}, \mathrm{addStab}_{s:Z}$).**
 Both orders apply iff each applies on $S$ and $r \cdot s = 0$. When both
 apply, the first command always mints $i_1 = \mathrm{mint}(\mathsf{used})$
 and the second always mints
 $i_2 = \mathrm{mint}(\mathsf{used} \cup \{i_1\}) \neq i_1$,
 swapping the identifier-to-sector assignment between
 $m_X;m_Z$ and $m_Z;m_X$ (the witness). Thus when both orders apply for
 `Add`/`Add`, they always fall into **Case 2** (never Case 1). And if
 $r \cdot s = 1$ while both apply individually on $S$, **both** sequential
 orders fail at the second step (**Case 4**, never Case 3).

Every pair $(m_X,m_Z,S)$ falls into exactly one of (1)–(4) because
applicability is binary for each order and the mint equality is binary when
both apply. The side conditions $\Pi(m_X,m_Z,S)$ selecting Case 1 over Case 2
among applicable pairs are simply that **not both** $m_X$ and $m_Z$ are
`C-ADD-CHECK` (equivalently, at least one of the two commands is a
`C-DELETE-CHECK`). The allocation-compatibility premises of the frame law
(`OBL-FRAME-LAW`, addition clause) are the underlying mint-equality
conditions. $\square$

## 4.11 — Judgment soundness and judgment transport

Hand derivations. Evidence, not machine-checked; re-derived in Lean (`KernelObligations.lean`). First mechanization slice landed 2026-10-25 (`lean/CodeCalculus/Soundness.lean`, `lake build` green with no `sorry`):
the models predicate `Models` over the chain a closed command unfolds through,
the L3 rule inventory below as the inductive `Derives`, and
`judgment_soundness` by induction on a derivation, for a well-formed
evaluation chain (`Chain cs` and `WellFormedContext cs`). `Models` returns the
chain hypothesis unchanged, so the slice proves the `⊨` half under an assumed
evaluation: the `Eval` conjunct is assumed rather than proved, and the chain
hypothesis cannot be dropped (`le_refl` and the pure order rows are derivable
over any list of states). The chain is supplied from the evaluation in
`lean/CodeCalculus/TermSoundness.lean` (2026-11-12):
`Trace m s cs t` is the list of states the command `m` passes through from
`s` to `t`, one per primitive step; a command has a trace exactly when it
evaluates (`eval_iff_trace`), the trace is unique (`Trace.unique`), and it
is a `Chain` from `s` to `t` (`Trace.chain`, `Trace.getLast`).
`judgment_soundness_of_eval` and `judgment_soundness_of_term` conclude
`Models` over that trace from `Eval m s t`, respectively `EvalTerm`, and the
well-formedness of the input state, with `_exact` forms for the exact
distance. The well-formedness of the state the term's expression evaluates
to stays the FD1 hypothesis.
The expanded-operation-set mechanization is
`lean/CodeCalculus/ExpandedSoundness.lean`:
`ExtDerives` over `ExtNat = ℕ ∪ {+∞}`, with `TermModels`,
`ext_judgment_soundness`, and its `_exact`, `_exact_uncertified`, and
`_exact_admissible` instances; seam-certificate equality is retained as
`SeamCertSound` and proved for `AdmissibleSeam`. It covers the kernel
commands, `E-GRAFT`, all five unary Gate 6 moves, `C-DIRECT-SUM`,
`E-GLUE` (uncertified and certified), and the ten typed constructors; the
conditional priced cells are mechanized in `PricedInterval.lean` and
`Gate6Exact.lean`. `Soundness.lean` / `TermSoundness.lean` keep the
`Nat`-valued sentinel reading for fixed-namespace rows; since 2026-11-28
`Derives.toExt` (`DerivesTranslation.lean`) translates every derivation of
the first system into the second, and `ext_judgment_soundness_of_term` is the
one statement cited for this obligation. The slice proves the instantiation base for skip's
identity (every field) and the `n` cells of deletion, addition, and the graft,
and the `k` cells and the distance monotonicity/bounds
cells of deletion and addition, the latter two taken as premises at the row
rather than discharged by per-primitive lemmas; and
the output well-formedness cells of skip, deletion, addition, and the graft,
the first three discharged by the §4.7 lemmas of
`lean/CodeCalculus/WellFormedness.lean` and the graft's by `wf_graft_of_eval` of
`lean/CodeCalculus/GraftWellFormedness.lean`, with the `k` cells of deletion
and addition discharged by the rank-decrease lemmas under the dimension bound
`rank X + rank Z ≤ |Q|`, which `ranksFit_of_wf`
(`lean/CodeCalculus/RanksFit.lean`, 2026-10-28) derives from
well-formedness. The measure's monotonicity is taken once, as the hypothesis
`MeasureMonotone dMeasure` of `judgment_soundness`,
with the deletion and addition span inclusions proved and the span form
`SpanMonotone` bridged to it, and discharged for the exact sector distance by
`lean/CodeCalculus/ExactDistance.lean`;
`OBL-JUDGMENT-TRANSPORT` is mechanized in `lean/CodeCalculus/Transport.lean`. In the transcription `d` is defined as

$\min(d_X,d_Z)$, matching the unfolding this section's `TRANSITIVITY` argument
uses.

**`OBL-JUDGMENT-SOUNDNESS`.** The judgment system $\vdash$ is the L3 rule
inventory recorded in
§3.4 and §3.4.1: instantiation (the only source of a distance fact),
`TRANSITIVITY`, `MIN-ORDER` (three order rules), and the ambient order theory on
$\mathbb{N}\cup\{+\infty\}$. Soundness is proved by induction on a
derivation in this system.

Define satisfaction $(S,m,S')\models R$ by claim shape: for each carry-table cell
property $P$ ($n$, $k$, $d_X$, $d_Z$, $d$, output well-formedness),
$(S,m,S')\models P$ iff $P$ holds of the denoted evaluation; for `unavailable`
cells no derivable claim exists, so soundness is vacuous.

- *Instantiation (base).* The rule looks up the card of $m$ and checks each cell
 it records as `included` at the input/output pair $(S,S')$. Each such cell is
 true of the denoted evaluation by the per-primitive derivations already
 recorded: dimension counts (bold labels §4.1–§4.2, §4.4 folded in §4),
 distance monotonicity and bounds (§4.3, §4.5), well-formedness preservation
 (§4.7), and the skip identity (§4.6). `unavailable` cells contribute no
 derivable claim.
- *`TRANSITIVITY`.* If $t_1 \lesssim t_2$ and $t_2 \lesssim t_3$ are
 derivable in the same closed term, then $t_1 \lesssim t_3$ is derivable.
 Sound because $\le$ and $=$ are transitive on
 $\mathbb{N}\cup\{+\infty\}$, and because $d(C)$ unfolds syntactically to
 $\min(d_X(C),d_Z(C))$, so a $\min$ of transitive chains composes.
- *`MIN-ORDER` (three rules).* Sound because the order on
 $\mathbb{N}\cup\{+\infty\}$ is a total order with $\min$; each rule is an
 instance of order-theoretic monotonicity of $\min$.
- *Ambient order theory.* Sound by the standard order theory on
 $\mathbb{N}\cup\{+\infty\}$.
- *Context.* $\Gamma$ contains only well-formedness assumptions, which
 hold of $S$ by hypothesis, so no unsound assumption is introduced.

Hence every derivable annotation is true of the denoted evaluation. $\square$

**`OBL-JUDGMENT-TRANSPORT`.** Structural judgments compose through valid
sequences when their schemas compose. Schema-composition condition: a claim's
schema mentions only fields that are invariant (or compose by substitution or
equality) across the sequence; for a claim referencing a generator $r$, $r$ must
survive (not be deleted) along the sequence.

- *`W13` half (deleted generator).* If $r$ is deleted, the claim's schema fails
 the composition condition (the deleted identifier is not in the output's live
 set and not in its row space), so **no derivation closes** for the transported
 claim. This is the refutation witness of Reading III: non-transport is a
 consequence of the composition schema failing to fire, not a rule concluding a
 negative. See `spec/JUDGMENT_LAYER.md` §4 (the `W13` half) and the
 2026-10-20 diary entry on decidability of the search for the MVP instance.

 *Instance for the generator-referencing claim (2026-11-11).*
 Let $\mathsf{gen}_i(r,\sigma,S)$ be the claim of `spec/JUDGMENT_LAYER.md`
 §4: the state at chain position $i$ displays a row with identifier $r$,
 sector $\sigma$, and support $S$. Its rules are sound. The source rule
 concludes $\mathsf{gen}_{i+1}(r,\sigma,S)$ at a `C-ADD-CHECK` of
 $(\sigma,S)$ with $r$ the canonical mint, and the addition's update appends
 exactly that row. The three transport rules pass from position $i$ to
 $i+1$: `C-SKIP` leaves the state unchanged, `C-ADD-CHECK` keeps every
 displayed row, and `C-DELETE-CHECK` of $r'$ keeps every row whose
 identifier differs from $r'$, which includes the row named $r$ because
 $r \ne r'$ is the rule's side condition. Now let the step from position $i$
 to $i+1$ be `C-DELETE-CHECK` of $r$. The output display is the input
 display with every row of identifier $r$ removed (§2), so no row of the
 output has identifier $r$, and $\mathsf{gen}_{i+1}(r,\sigma,S)$ holds for
 no $\sigma$ and no $S$. By soundness of the whole inventory it has no
 derivation over that chain: no derivation closes. The claim is derivable
 at position $i$ whenever it was derived there, so the refusal is of the
 transport and not of the claim. $\square$

 *The input display and the graft (2026-11-11).* The
 input-display rule concludes $\mathsf{gen}_0(r,\sigma,S)$ for a row
 $(r,\sigma,S)$ displayed by the state at position $0$, which is what the
 claim says. Let the step from position $i$ to $i+1$ be `E-GRAFT` at $q$ in
 sector $\tau$ along the chain $\vec r = (r_1,\ldots,r_m)$. By the §2 card
 the output display consists of the rows of the input whose identifiers are
 not in $\vec r$, each with its identifier and sector and with $q$ removed
 from its support when it is an opposite-sector row that contains $q$, and
 of the $m-1$ minted rows, of sector $\tau$, with supports the adjacent
 products restricted to $Q \setminus \{q\}$. The surviving-generator rule
 concludes exactly the first kind of row from the claim of its input row,
 with $r \notin \vec r$ as its side condition, and the minted-row rule
 concludes the second kind, the restricted adjacent product being
 $S_j \mathbin{\triangle} S_{j+1}$ because $q$ is in both supports. Both are
 sound. Now let $r \in \vec r$. No surviving row has identifier $r$,
 because surviving rows keep identifiers outside $\vec r$. No minted row
 has identifier $r$ either: $r$ names a displayed row of the well-formed
 input, so $r \in \mathsf{used}$ (I3), and the canonical mints are not in
 $\mathsf{used}$. So $\mathsf{gen}_{i+1}(r,\sigma,S)$ holds for no $\sigma$
 and no $S$, and by soundness of the inventory it has no derivation: the
 `W13` half holds across the graft for the generators the graft retires.

 *Transport of the input-display rule.* Let a derivation over the second
 segment of a sequence conclude a generator-referencing claim. Every rule
 it uses other than the input-display rule is an instantiation at a step of
 that segment, and it is the same instantiation at the same step of the
 composed chain, at the shifted position. A use of the input-display rule
 concludes the claim of a row of the seam state at the segment's position
 $0$; in the composed chain that is the claim at the seam position, which
 the seam condition of `spec/JUDGMENT_LAYER.md` §4 supplies. So under the
 seam condition the derivation transports. A derivation of a sentence that
 is not a generator-referencing claim uses no generator rule, since each
 rule with such a sentence as its conclusion has premises of the same kind,
 so it transports with no condition, as before. $\square$

 *Seam condition on chains of kernel, graft, and Gate 6 steps.* Let every
 step of a chain be a single (non-sequence) command. Then at every
 position $i$ the claim $\mathsf{gen}_i(r,\sigma,S)$ of every row
 $(r,\sigma,S)$ the state at position $i$ displays is derivable, by
 induction on $i$. At $i = 0$ it is the input-display rule. Across a step
 from position $i$ to $i+1$, read the output display off the transition.
 After `skip` the display is unchanged, and the `skip` row carries the
 claim. After the deletion of $r'$ a displayed row has $r \ne r'$ and was
 displayed before, and the deletion row carries it. After an addition a
 displayed row was displayed before, and the addition row carries it, or it
 is the minted row, which the minting rule sources. After a graft a
 displayed row is a minted adjacent-product row, which the graft's minting
 rule sources, or it is the image
 $(r,\sigma,\mathrm{graftSupport}(S_0))$ of a row $(r,\sigma,S_0)$
 displayed before with $r$ outside the graft's chain, and the graft's
 survival row carries the claim of $(r,\sigma,S_0)$ to it. After a peel at
 $q$ of the row $r_{\mathrm{id}}$ in sector $\tau$, every displayed output row
 is the shortening at $q$ of an input row $(r,\sigma,S_0)$ with
 $r \ne r_{\mathrm{id}}$ (same-sector survivors are $q$-free by uniqueness of
 $r_{\mathrm{id}}$, so `peelSupport` agrees with `graftSupport`), and the
 peel row carries its claim; the retired row $r_{\mathrm{id}}$ has no
 derivation for any $\sigma, S$. After a puncture at $q$, every displayed
 output row was displayed before with $q \notin S$ and its claim is carried
 unchanged; no claim with $q \in S$ is derivable, and by I3 identifier
 injectivity no retired identifier whose input row contained $q$ has a
 derivable claim for any $\sigma, S$. After an extend, a displayed row was
 displayed before and its claim is carried unchanged, or it is a minted row,
 which the minting rule sources. After a local Hadamard at $T=Q$ or
 $T=\varnothing$: when $T$ is empty the display is unchanged and the claim is
 carried with its sector unchanged; when $T$ is non-empty the sector of every
 displayed row is swapped and the claim follows the swap. After a split-subset
 Hadamard ($\varnothing\subsetneq T\subsetneq Q$, §4.27(b)), every displayed
 output row is a row of the canonical update, which the split rule sources. After a rebase at
 sector $\tau$, every displayed output row is either a surviving
 opposite-sector row (carried unchanged) or a minted row of sector $\tau$
 (sourced by the minting rule); by I3 identifier injectivity and mint
 freshness, no retired identifier of sector $\tau$ has a derivable claim for
 any $\sigma, S$. In each case the claim at position $i$ is derivable by the
 induction hypothesis. Because every command evaluation unfolds through its
 trace (`Trace`) into a chain of single (non-sequence) steps, the seam
 condition holds unconditionally at the seam of every sequence $m_1; m_2$.
 With soundness of the rows, on any well-formed single-step chain or command
 trace from a well-formed input, $\mathsf{gen}_i(r,\sigma,S)$ is derivable
 exactly when the state at position $i$ displays $(r,\sigma,S)$. $\square$

 *The Gate 6 rows (2026-11-14; completed 2026-11-18).*
 The rows of `Derives` for `Ann.gen` under `E-EXTEND`, `E-PEEL`, `E-PUNCTURE`,
 `E-LOCAL-HADAMARD`, and `P-REBASE` are sound. `E-EXTEND` keeps every
 displayed row and mints rows for the additions; a claim of a displayed row
 is carried with its identifier, sector and support unchanged, and each
 minted row is a source. `E-PEEL` at $q$ in sector $\tau$ retires the
 named row $r_{\mathrm{id}}$ and shortens the support of every surviving
 opposite-sector row at $q$ (agreeing with `peelSupport` because $r_{\mathrm{id}}$
 is the unique $\tau$-row containing $q$); a claim with $r \ne r_{\mathrm{id}}$
 is carried with its support shortened, and $r_{\mathrm{id}}$ names no output
 row, so $\mathsf{gen}_{i+1}(r_{\mathrm{id}},\sigma,S)$ has no derivation
 for any $\sigma, S$ (the `W13` half for the peel). `E-PUNCTURE` at $q$
 deletes every row whose support contains $q$; a claim with $q \notin S$ is
 carried unchanged, no claim with $q \in S$ is derivable, and by I3 identifier
 injectivity of a well-formed input state no retired identifier whose input
 row contained $q$ names any output row, so $\mathsf{gen}_{i+1}(r,\sigma,S)$
 has no derivation for any $\sigma, S$ (the `W13` half for the puncture).
 `E-LOCAL-HADAMARD` ($T=Q$ or $T=\varnothing$) keeps every displayed row and
 swaps its sector when $T$ is non-empty; the claim keeps its identifier and
 support and follows the sector swap (design choice: under this command the
 claim keeps its identifier and changes sector). At a split subset
 ($\varnothing\subsetneq T\subsetneq Q$) the carrying rule does not apply:
 a mixed row's support changes. Instead, every output row of the canonical
 update is a source, as `P-REBASE`'s minted rows are (`genHadamardSplit`).
 A $T$-pure row appears among those output rows with its identifier and
 support, and with its sector exchanged exactly when it lies inside $T$. `P-REBASE` at sector $\tau$
 retires every old row of sector $\tau$, keeps every opposite-sector row, and
 mints fresh rows for sector $\tau$ outside $\mathsf{used}$; a claim of an
 opposite-sector row is carried unchanged, each minted row is a source, and
 by I3 identifier injectivity (excluding opposite-sector survivors) together
 with mint freshness (excluding minted rows), a retired identifier of sector
 $\tau$ names no output row, so $\mathsf{gen}_{i+1}(r,\sigma,S)$ has no
 derivation for any $\sigma, S$ (the `W13` half for the rebase). *Decidability
 re-check (per the 2026-10-20 diary obligation).* For the extended `Ann.gen`
 inventory (kernel, `E-GRAFT`, and the five Gate 6 commands), the rule set is
 finite, every state's display and `used` set are finite, and every transport
 row strictly decreases chain position $i$ in its premise while source rows
 have no `Ann.gen` premise; each step has only finitely many premises, because
 a shortened support $S'$ is drawn from $S'$ or $S' \cup \{q\}$ and a swapped
 sector from a single sector; derivation search for $\mathsf{gen}_i(r,\sigma,S)$
 therefore terminates in at most $i$ steps, so failure to close remains a
 decidable refutation on the extended inventory. On a well-formed trace the
 same conclusion follows from `derives_gen_iff_displayed_of_trace` (Lean,
 `SeamChains.lean`), which reduces it to a membership test on the display.
 $\square$
- *Positive half (surviving generator).* If $r$ survives, its schema persists and
 the claim transports. For the carry-table properties: across `C-SEQUENCE`,
 equalities compose by substitution; one-sided bounds of the same polarity
 compose by transitivity of $\le$ on $\mathbb{N}\cup\{+\infty\}$;
 opposite-polarity bounds on mixed delete/add chains do not compose into a
 two-sided bound. This discharges the positive half's schema-composition
 condition and argument. $\square$

Mechanization, 2026-10-27:
the positive half as `Derives.weaken` and `Derives.shift` (a derivation over
either segment of a sequence is a derivation over the composed chain, the
second segment's positions shifted past the first) with the seam compositions
`transport_eq_eq`, `transport_le_le_down`, `transport_le_le_up`,
`transport_le_eq`, and `transport_eq_le`, closed by `judgment_soundness` on
the composed chain (`transport_models`); the fixed-reference-set model of
§4.15 over an arbitrary certificate type; and the `W13` shape as
`not_derivable_of_false`, with the non-composition clause above witnessed on
a delete-then-add chain (`not_derivable_mixed_le`, `not_derivable_mixed_ge`,
and, for every measure, `not_derivable_mixed_eq`). Mechanization,
2026-11-11: the generator-referencing claim is `Ann.gen` with
the rows `Derives.genMint`, `genSkip`, `genDelete`, and `genAdd`, proved
sound in `judgment_soundness` and carried through `Derives.weaken` and
`Derives.shift`; the `W13` half's derivation-level instance is
`not_derivable_gen_of_deleted`, and on one parent the claim transports
across the deletion of another generator
(`derives_gen_across_other_deletion`) and has no derivation across its own
(`not_derivable_gen_across_own_deletion`). Mechanization, 2026-11-11: the input-display rule is `Derives.genInput` and the graft's rows are
`Derives.genGraft` and `Derives.genGraftMint`, proved sound in
`judgment_soundness` and carried through `Derives.weaken`; the graft's
refusal is `not_derivable_gen_of_grafted`; `Derives.shift` is restated for
sentences that are not generator-referencing claims, and `Derives.shift_gen`
transports any derivation under the seam condition `SeamRowsDerived`. The
Gate 6 rows for the claim are `Derives.genExtend`, `genExtendMint`,
`genPeel`, `genPuncture`, `genHadamard`, `genRebase`, and `genRebaseMint`,
with refusals `not_derivable_gen_of_peeled`,
`not_derivable_gen_of_punctured`, `not_derivable_gen_of_punctured_id`, and
`not_derivable_gen_of_rebased`. The
instances are an input row claimed, transported across an addition, and
refused across its own deletion
(`derives_gen_input_across_addition`,
`not_derivable_gen_input_across_own_deletion`), a graft with a shortened
row, a kept row, a minted row, and its two retired generators
(`derives_gen_graft_shortened`, `derives_gen_graft_kept`,
`derives_gen_graft_minted`, `not_derivable_gen_graft_chain`), and worked
instances for all five Gate 6 commands on `graftableState`
(`derives_gen_extend_kept`, `derives_gen_extend_minted`,
`derives_gen_peel_shortened`, `derives_gen_peel_kept`,
`not_derivable_gen_peel_retired`, `derives_gen_puncture_kept`,
`not_derivable_gen_puncture_retired`, `derives_gen_hadamard_swapped`,
`derives_gen_hadamard_empty`, `derives_gen_rebase_kept`,
`derives_gen_rebase_minted`, `not_derivable_gen_rebase_retired`).
Mechanization, 2026-11-12 (`lean/CodeCalculus/SeamChains.lean`)
and 2026-11-15: the seam condition on chains of single
(non-sequence) kernel, graft, and Gate 6 steps is
`derives_gen_of_displayed`, `seamRowsDerived_of_stepChain`, and
`derives_gen_iff_displayed`, with `Derives.shift_gen_of_stepChain`
the resulting unconditional shift. Mechanization, 2026-11-18:
`peelSupport_eq_graftSupport_of_eval` (`Soundness.lean`) proves `peelSupport`
agrees with `graftSupport` on surviving rows of `E-PEEL`;
`not_derivable_gen_of_punctured_id` and the strengthened
`not_derivable_gen_of_rebased` (`Transport.lean`) refuse any retired
punctured or rebased generator for arbitrary sector and support via I3
identifier injectivity; `stepChain_append`, `Trace.stepChain`,
`seamRowsDerived_of_prefix_stepChain`, `seamRowsDerived_of_trace`,
`Derives.shift_gen_of_trace`, and `derives_gen_iff_displayed_of_trace`
(`SeamChains.lean`) connect `StepChain` to `Trace` so the seam condition
discharges unconditionally on every command sequence trace, exercised on a
three-step `P-REBASE` / `E-LOCAL-HADAMARD` / `E-PEEL` chain
(`derives_gate6_seam_row3`, `derives_gate6_seam_row5`,
`not_derivable_gate6_seam_peeled_minted`). The record, with what is not
mechanized, is at `spec/OBLIGATIONS.md`, `OBL-JUDGMENT-TRANSPORT`, *Intended
mechanization status*.

## 4.12 — Graft transition soundness (`OBL-GRAFT-TRANSITION-SOUNDNESS`)

 Evidence, not machine-checked. The
well-formedness conclusion is mechanized as `wf_graftState`
(`lean/CodeCalculus/GraftWellFormedness.lean`, 2026-10-28) under
the transition's premises; the Lean proof derives I2 by counting ranks from the
$k'=k$ premise and the dimension bound (`ranksFit_of_wf`, `lean/CodeCalculus/RanksFit.lean`), which
forces both output sectors to full rank, rather than by the lifting argument
below, which is unchanged.

Let $S$ be well-formed and $\mathrm{E-GRAFT}(q,\tau,\vec r)$ applicable
per `spec/OPERATIONAL_SEMANTICS.md` §2: $q\in Q$; $\vec r$ names exactly all
$\tau$-rows touching $q$ in chain order; the opposite-sector guard holds
($q$ belongs to at least one $\bar\tau$-row, guard); coverage holds
(every qubit in $Q\setminus\{q\}$ is touched by both sectors); and $m\ge 1$.

Ambient membership (W22). Every surviving, shortened, and minted row has support
in $Q'=Q\setminus\{q\}$ by construction: surviving $\tau$-rows and all
$\bar\tau$-rows are shortened by deleting coordinate $q$, and each minted
adjacent-product row $r_i\oplus r_{i+1}$ has $q$-coordinate $0$ because $q$
belongs to both $r_i$ and $r_{i+1}$, so its support lies in $Q'$.

- **$n'=n-1$.** By construction $Q'=Q\setminus\{q\}$, so $n'=n-1$.
- **I1 (CSS orthogonality).** Every new $\tau$-row is $r_i\oplus r_{i+1}$ with
 $q\in \mathrm{supp}(r_i)\cap\mathrm{supp}(r_{i+1})$, so its
 $q$-coordinate vanishes ($x_q=0$); every untouched $\tau$-row already has
 $x_q=0$. Thus for any shortened $\bar\tau$-row $z'=z|_{Q\setminus\{q\}}$,
 $x'\cdot z' = x\cdot z = 0$ by input I1. No check is needed.
- **I2 (displayed independence).** In sector $\tau$, the $m-1$ adjacent sums
 $r_1\oplus r_2,\dots,r_{m-1}\oplus r_m$ together with the untouched
 $\tau$-rows are independent: a nontrivial zero combination lifts to a
 combination of the input $\tau$-rows, contradicting input I2, and their span
 is $\{x\in C_\tau : x_q=0\}$ of dimension $\dim C_\tau-1$. In sector
 $\bar\tau$, a nontrivial dependency among the shortened rows
 $z|_{Q\setminus\{q\}}$ would yield a nonzero $z\in C_{\bar\tau}$
 supported inside $\{q\}$, i.e. $z=e_q$, which has $z\cdot r_1=1$,
 contradicting input I1 ($C_\tau\perp C_{\bar\tau}$). No check is needed.
- **$k'=k$.** Since $n'=n-1$, $\dim C'_\tau = \dim C_\tau-1$, and
 $\dim C'_{\bar\tau}=\dim C_{\bar\tau}$, we have
 $k'=(n-1)-(\dim C_\tau-1)-\dim C_{\bar\tau}=k$. Coverage is independent
 of $k'=k$; on any well-formed input with $m\ge 1$ touching $\tau$-rows and
 at least one touching $\bar\tau$-row, $k'=k$ holds whether or not coverage
 holds.
- **I3 (identifier discipline).** The touching $\tau$-row identifiers are retired
 but retained in `used` (never reused); the $m-1$ adjacent-product rows are
 minted sequentially against the running `used` set (`next_used`), matching
 `CodeState.graft` in `machine/priced_calculus.py`, and `used'` is updated to
 include them. Injectivity holds because minting avoids `used`.
- **I4 (sector typing).** New adjacent-product rows are labeled $\tau$; retained
 and shortened rows keep their sector labels.
- **I5 (provenance).** Provenance is append-only and inherited; retired
 identifiers remain referenced only as retired.

The guards with content are coverage and opposite-sector presence; neither is
needed for the state model, and neither is a distance statement — distance
transport is outside the scope of this obligation. Determinism holds because the
ordered chain $\vec r$ is part of the command and the mint is canonical.
$\square$

## 4.13 — Priced interval soundness (`OBL-PRICED-INTERVAL-SOUNDNESS`)

 Evidence, not machine-checked in full; the
interval bookkeeping is mechanized in
`lean/CodeCalculus/PricedInterval.lean` (`priced_interval_soundness`,
2026-10-26) conditional on the distance laws this section derives and on price
truth as premises. For the exact distance every distance law is proved, the
priced deletion and graft cells hold under a stated price definition, and
witness tightening and the `certify`/`prune` verdicts are proved sound
(`lean/CodeCalculus/PricedExact.lean`, 2026-12-03); strict
improvement remains outside this slice.

*Mechanization for the exact distance (2026-11-11).* The two
unpriced graft relations of this section are proved for the exact sector
distance in `lean/CodeCalculus/ExactGraft.lean`
(`exactDist_graft_relations`): the spliced sector's distance does not fall
and the opposite sector's does not rise. The direct-sum law
$d_\sigma(A \oplus B) = \min(d_\sigma(A), d_\sigma(B))$ is proved in
`ExactDirectSum.lean` (`exactDist_directSumState`) for states on disjoint
namespaces whose rows are supported on their own namespace, which is where
`C-DIRECT-SUM` and `E-GLUE` put their factors; it is false without those
two conditions. The addition law of `E-EXTEND` with $\Delta = \varnothing$
is proved in `Gate6Exact.lean` (`exactDist_extend_nil`), through the
invariance of the exact distance under a reordering of the namespace
(`ExactPermute.lean`, `exactDist_perm`), since the extension re-sorts it.
With these, `gate6_interval_soundness_exact` has no hypothesis about a
distance left. The `E-GLUE` statement takes no hypothesis about a
distance: `glueLedger` sets every lower endpoint to the factor minimum and
every upper endpoint, the Z sector's included, to $+\infty$, as the
consumer does before witness revalidation, and an upper endpoint comes only
from a witness validated in the child (`tightenWitness`,
`glue_expr_tighten_sound_exact`; §2e). The seam certificate is an admission
premise and sets no endpoint. The glued state's well-formedness is kept by
decision as a premise of the §4.31 transition.

*Instance reading ( 2026-10-27).* Each bullet below verifies soundness for
one transformer $F_m$ of `JUDGMENT_LAYER.md` §8.3; the `C-SEQUENCE` step is
the composition theorem of §8.5, and the base case is the hypothesis on the
inputs. The obligation
`OBL-PRICED-INTERVAL-SOUNDNESS` is therefore re-read as an instance of the
schema of §8.4, not as an ad hoc induction. No bullet, evidence status, or
claim status changes.
Assume every input ledger interval contains the corresponding exact distance
and every supplied price, lower bound, strict-improvement enumeration, and
witness is true. We show by induction on the transition that every emitted
interval contains the resulting exact distance.

- *Base.* The initial ledger is constructed so that each interval contains the
 corresponding exact distance (by hypothesis on the inputs).
- *`C-SKIP`.* Identity on both state and interval; containment preserved.
- *`C-ADD-CHECK`.* The rule resets the upper endpoint to $+\infty$ and carries
 the lower endpoint; exact distance is non-decreasing under addition (bold label §4.3 in §4),
 so the new exact distance is $\ge$ the carried lower bound. Containment holds.
 Under the strict-improvement hypothesis, the lower bound becomes $d+1$ and
 the hypothesis asserts every minimum-weight class is killed, so the new
 exact distance is $\ge d+1$; containment holds.
- *`C-DELETE-CHECK` (unpriced).* The rule resets the lower endpoint to $0$ and
 carries the upper endpoint; exact distance is non-increasing under deletion
 (bold label §4.5 in §4), so the new exact distance is $\le$ the carried upper bound.
 Containment holds.
- *`C-DELETE-CHECK` (priced, sector-split, 2026-11-18).* The
 deletion price is sector-specific: the deleted sector $\tau$ gets
 $d'_\tau=\min(d_\tau,w_{\rm del})$ and the opposite sector
 $\bar\tau$ gets $d'_{\bar\tau}=\min(d_{\bar\tau},w_{\rm exp})$,
 with $d'=\min(d,w_{\rm del},w_{\rm exp})$. The interval becomes, in
 sector $\tau$, $[\min(L_\tau,w_{\rm del}),\min(U_\tau,w_{\rm del})]$,
 in sector $\bar\tau$,
 $[\min(L_{\bar\tau},w_{\rm exp}),\min(U_{\bar\tau},w_{\rm exp})]$,
 and in the full distance
 $[\min(L,w_{\rm del},w_{\rm exp}),\min(U,w_{\rm del},w_{\rm exp})]$,
 each of which contains the corresponding exact distance by construction.
 The unpriced non-increase argument still covers the unpriced rule.
- *`E-GRAFT`.* Under the transition of §2, the spliced sector's child
 logicals are a subset of the parent's:
 $C'_\tau=\{x|_{Q\setminus\{q\}}:x\in C_\tau,\,x_q=0\}$, so
 $d_\tau(C')\ge d_\tau(C)$; and the non-spliced sector is a projection,
 so $d_{\bar\tau}(C')\le d_{\bar\tau}(C)$. The projection inequality uses
 the nonempty chain (the $e_q$ argument below): a parent $\sigma$-logical
 restricts to a child $\sigma$-logical: the restriction is orthogonal to
 each child $\tau$-row and the $e_q$ step keeps it out of the child
 $\sigma$-span. Touching $q$ only lowers the weight by one (the case split
 $d'_\sigma=\min(d_\sigma,w_{\rm expose,\sigma})$).
 From these two facts:
 - **Spliced sector.** $L_\tau\le d_\tau(C)\le d_\tau(C')$, so the
 lower endpoint carries; $d_\tau(C')$ may exceed any prior upper bound, so
 the upper endpoint is reset to $+\infty$ and tightened only by witnesses
 valid in the child.
 - **Non-spliced sector.** $U_{\bar\tau}\ge d_{\bar\tau}(C)\ge
 d_{\bar\tau}(C')$, so the upper endpoint carries; the lower endpoint
 resets to $0$.
 - **Full distance (unpriced).** $d'=\min(d_\tau',d_{\bar\tau}')$ has no
 monotonicity in either direction, so both endpoints reset to $[0,+\infty)$;
 the sector uppers remain sound upper bounds because
 $d'\le d_{\bar\tau}'\le U_{\bar\tau}$ and, when a witness supplies
 one, $d'\le d_\tau'\le U_\tau$.
 - **Full distance (priced).** With a true exposure minimum
 $p=w_{\mathrm{expose},\bar\tau}$, the non-spliced sector satisfies
 $d_{\bar\tau}'=\min(d_{\bar\tau},p)\ge\min(L_{\bar\tau},p)$ (the input
 interval contains the exact distance, so $d_{\bar\tau}\ge L_{\bar\tau}$),
 so the sector's lower endpoint $\min(L_{\bar\tau},p)$ is sound; whence
 $d'=\min(d_\tau',\min(d_{\bar\tau},p))\ge
 \min(d_\tau,\min(d_{\bar\tau},p))=\min(d,p)$, so the lower
 endpoint $\min(L,p)$ is sound; and $d'\le\min(d_{\bar\tau},p)\le p$
 and $d'\le d_{\bar\tau}'\le U_{\bar\tau}$, so the upper endpoint
 $\min(p,U_{\bar\tau},\text{child witnesses})$ is sound. The spliced
 sector is unaffected by the price.
 The priced bullet rests on the following relation for the non-spliced
 sector ($\sigma=\bar\tau$), which is derived here. Let the chain be
 nonempty and let $r$ be any retired $\tau$-row. Restriction to
 $Q\setminus\{q\}$ is a bijection from parent $\sigma$-logicals to child
 $\sigma$-logicals. A parent $\sigma$-logical $z$ restricts to a vector
 orthogonal to every child $\tau$-row, because each child $\tau$-row is the
 restriction of a parent $\tau$-span element vanishing at $q$. Its
 restriction lies in the child $\sigma$-span only if $z+s\in\{0,e_q\}$ for
 some parent $\sigma$-stabilizer $s$; $z\neq s$, and $e_q$ is not
 orthogonal to $r$ while $z+s$ is, so $z|_{Q\setminus\{q\}}$ is a child
 $\sigma$-logical. Conversely a child $\sigma$-logical $y$ lifts uniquely to
 $\tilde y$ with $\tilde y_q=\langle y,r|\rangle$: the child rows
 $(r_i+r_{i+1})|$ force $\langle y,r_i|\rangle$ to be the same for every
 chain row, so $\tilde y$ is orthogonal to every parent $\tau$-row, and
 $\tilde y$ in the parent $\sigma$-span would put $y$ in the child
 $\sigma$-span. The two maps are inverse, since $\langle z,r\rangle=0$
 gives $z_q=\langle z|,r|\rangle$, and
 $|z|_{Q\setminus\{q\}}|=|z|-z_q$. Hence
 $d'_\sigma=\min$ over parent $\sigma$-logicals $z$ of $(|z|-z_q)$, which
 lies in $\{d_\sigma-1,d_\sigma\}$, with $d'_\sigma=d_\sigma-1$ exactly
 when some minimum-weight parent $\sigma$-logical touches $q$. Define the
 exposed set as the child $\sigma$-logicals whose lift touches $q$, so that
 $w_{\mathrm{expose},\sigma}=\min\{|z|-1:z\text{ a parent }\sigma\text{-logical with }z_q=1\}$,
 or $+\infty$ if none. Then
 $d'_\sigma=\min(d_\sigma,w_{\mathrm{expose},\sigma})$, the relation the
  priced bullet needs. (dated derivation, 2026-10-21.)

 Containment therefore holds for $d$, $d_X$, and $d_Z$ under the corrected
 rules.
- *`C-DIRECT-SUM`.* Both bounds are exact minima of the summands; containment
 holds by the direct-sum distance law (bold label §4.4 in §4).
- *`C-SEQUENCE`.* By induction on the two sub-transitions; transport composes.

`certify` is justified by its lower endpoint and `prune` by its upper endpoint
by construction of `decide`. A `re-measure` result makes no distance claim.

**Scope boundary — the six Gate 6 cells are outside this slice.** The
transformers named in `OBL-PRICED-INTERVAL-SOUNDNESS` and restated as the
§8.3 transformers are the core consumer transitions `C-SKIP`,
`C-ADD-CHECK`, `C-DELETE-CHECK`, `E-GRAFT`, `C-DIRECT-SUM`, and
`C-SEQUENCE`. The six Gate 6 cells (`P-REBASE`, `E-LOCAL-HADAMARD`,
`E-PEEL`, `E-PUNCTURE`, `E-EXTEND`, `E-GLUE`) are not transformers of that
set: their interval behavior is recorded as conditional cells in
`JUDGMENT_LAYER.md` §2b/§2f and their distance relations are the
refusals/conditional hypotheses of §4.26–§4.31. Their sound admission is
governed by `OBL-GATE6-CSS-EXTENSIONS`, not by this obligation; no bullet
is added here, and none is owed for this obligation to read as proved. The consumer's reset rows for `E-PUNCTURE` (and the `E-PEEL`
full-distance lower endpoint and selected-sector upper endpoint) are sound by
construction (a reset interval contains every distance); the admitted
`E-PEEL` carries (selected-sector lower, opposite-sector upper,
full-distance upper) are sound by the §4.28 inequalities, and the
conditional rows for the others carry the soundness burden of their named
hypothesis.

The `E-GRAFT` bullet above is the re-attempt under the corrected rules;
the consumer rules in `spec/JUDGMENT_LAYER.md` §2b and `machine/consumer.json`
have been updated to those rules. $\square$

## 4.14 — Priced input semantics (`OBL-PRICED-INPUT-SEMANTICS`)

The typed meanings of priced inputs are recorded in
`spec/JUDGMENT_LAYER.md` §2c, which is the authority for
judgment inputs; this section is retained as a pointer only. The consumer
records sources and checks structural shape; it does not validate supplied
lower bounds, exact prices, or exhaustive minimum-weight-class enumerations.
$\square$

## 4.15 — Order-independent deletion (`OBL-ORDER-INDEPENDENT-DELETION`)

**State-level part.** Let $S$ be a finite set of displayed, independent
generator identifiers in a well-formed state. Deleting a displayed independent
row removes it from the display and from its sector's row space, lowers that
sector's rank by one, and leaves $Q$ and the other sector unchanged
(`C-DELETE-CHECK`, §2 and §4.1). `C-DELETE-CHECK` does not mint identifiers, so
$\mathsf{used}$ is unchanged by every deletion; hence the final semantic state
is $(Q,\mathit{rows}\setminus S,\mathsf{used})$ for every enumeration order,
and the two outputs are $\equiv$-equal (not merely equal on rows, parameters,
and spaces). For two rows $r_1,r_2$ in $S$, deleting $r_1$ then $r_2$ removes
both from the display and lowers the rank by two, regardless of order, because
the second row is independent of the remaining set after the first deletion
(independence of the subset is preserved under deletion of an independent row).
The qubit namespace, surviving rows, surviving row spaces, and parameters
($n$, $k$) are therefore the same for every enumeration order. Both orders are
applicable (each deletion applies because a subset of an independent set is
independent). Provenance step records differ in order only, which is allowed.

**Annotation-transport part.** Under the fixed-reference-set model, deleting
identifier $r$ updates the valid set by
$V\mapsto V\setminus\{c:r\in\mathrm{Ref}(c)\}$. The composition over
$S=\{r_1,\dots,r_t\}$ is
$(f_{r_t}\circ\cdots\circ f_{r_1})(V)=V\setminus\bigcup_{r\in S}\{c:r\in
\mathrm{Ref}(c)\}$, which makes set-level commutativity and idempotence
immediate from set difference. Hence the transported context depends only on the
deleted-identifier set $S$, not on enumeration order. $\square$

## 4.16 — Row-replacement factorization, loop part (`OBL-ROW-REPLACEMENT-FACTOR`)

 Evidence, not machine-checked; re-derived in Lean (`KernelObligations.lean`). Only the delete-then-add loop is proved here;
the generation conjunct is proved at §4.18, where its classical citation
(Artin, *Geometric Algebra*) is recorded; the `proposed (classical)`
framing above is retained and marked.

Let $r$ be a displayed independent generator of one stabilizer type in a
well-formed state, and let $s$ lie in the span of the surviving displayed
generators of the same type.

- *Applicability of deletion.* $r$ is displayed and independent, so
 `C-DELETE-CHECK` on $r$ applies.

- *Applicability of addition.* `C-ADD-CHECK` has three applicability premises
 (`spec/OPERATIONAL_SEMANTICS.md` §2; `machine/semantics.json`):
 1. Ambient membership (W22): $\mathrm{supp}(r+s)\subseteq Q$, since
 $r\in\mathbb{F}_2^Q$ and $s\in\langle\mathit{rows}_\tau\setminus\{r\}\rangle
 \subseteq\mathbb{F}_2^Q$.
 2. Opposite-sector commutation: $r+s\in(\mathit{rows}_{\bar\tau})^\perp$,
 because $r\perp\mathit{rows}_{\bar\tau}$ and every row in
 $\mathit{rows}_\tau\setminus\{r\}$ is orthogonal to
 $\mathit{rows}_{\bar\tau}$ by input I1, deletion leaves
 $\mathit{rows}_{\bar\tau}$ unchanged, and
 $(\mathit{rows}_{\bar\tau})^\perp$ is linear.
 3. Same-sector independence: $r+s\notin\langle\mathit{rows}_\tau\setminus
 \{r\}\rangle$. After deletion, the surviving generators span the
 codimension-1 subspace $\langle\mathit{rows}_\tau\setminus\{r\}\rangle$,
 which does not contain $r$ by I2; since $s$ is in their span, $r+s$ is not
 in their span (otherwise $r$ would be). Hence `C-ADD-CHECK` on $r+s$
 applies.

- *Row space restoration.* Deletion removes $r$; addition appends $r+s$.
 The final row space is $\langle \mathit{rows}\setminus\{r\}\rangle + \langle r+s\rangle
 = \langle \mathit{rows}\setminus\{r\}\rangle + \langle r\rangle = \mathit{rows}$,
 because $s$ is in the span of the survivors. Thus the row space is unchanged
 and $k$ returns to its original value.

- *Presentation change.* The final displayed set has $r$ replaced by $r+s$ with
 a fresh identifier (the retired one is never reused), and `used` strictly
 grows. Hence the composite is not a state identity ($\not\equiv$), only a
 row-space/presentation identity.

$\square$

## 4.17 — Fixed-namespace reachability (`OBL-FIXED-NAMESPACE-REACHABILITY`)

Let $C_0,C_1$ be well-formed phase-insensitive CSS states on the same finite
qubit namespace $Q$. We construct a finite `C-SEQUENCE` from $C_0$ to a state
whose supports are those of $C_1$ (canonical identifiers).

- *Delete all.* The displayed rows of each sector of $C_0$ are independent (I2).
 Deleting an independent row from an independent set leaves the remainder
 independent, so each `C-DELETE-CHECK` is applicable until the sector is empty.
 `C-DELETE-CHECK` does not mint identifiers, so $\mathsf{used}$ is unchanged by
 every deletion; the result is the zero state on $Q$: no rows, $k=n$, with the
 original $\mathsf{used}$ set retained. Apply deletions for every displayed
 row of $C_0$ in a fixed order. The result is the zero state on $Q$:
 no rows, $k=n$.
- *Add all.* The target $C_1$'s rows in each sector are independent and each
 commutes with every row of the opposite target sector (well-formedness of
 $C_1$). Adding them in a fixed order to the zero state: each new row is
 independent of the current same-sector rows (a subset of an independent set)
 and commutes with the current opposite-sector rows (a subset of the target
 opposite sector), so `C-ADD-CHECK` is applicable. Each addition mints one
 fresh identifier per row of $C_1$, which assumes sufficient remaining
 capacity in the fixed 70,000-identifier enumeration of I3; if the enumeration
 is exhausted the construction is inapplicable. This is the capacity premise
 of the `C-ADD-CHECK` card, carried by the Lean rules since 2026-11-11, so the reachability statement is scoped to histories with at least
 as many unused identifiers as $C_1$ has displayed rows. The final
 displayed rows have the exact supports and sectors of $C_1$'s displayed rows
 (all in $\mathbb{F}_2^Q$), with canonically minted identifiers; row spaces
 match. Exact labeled reachability and $\mathsf{used}$-set equality are not
 claimed.

Thus $C_1$'s supports are reachable from $C_0$ at fixed namespace, with all
deletions before all additions. $\square$

## 4.18 — Generation conjunct of `OBL-ROW-REPLACEMENT-FACTOR`

 Evidence, not machine-checked.

The composite of `C-DELETE-CHECK` followed by `C-ADD-CHECK` on $r+s$ replaces a
basis vector $r$ by $r+s$ (§4.16, proved there). This is an elementary row
operation: adding a multiple of one basis vector to another. Over
$\mathbb F_2$ the elementary matrices $I+E_{ij}$ (add row $j$ to row $i$)
generate $\mathrm{GL}_m(\mathbb F_2)$, where $m$ is the sector rank (not the
qubit count $n$): Gaussian elimination by row additions alone clears all
non-pivot entries in each column, reducing any invertible $m\times m$ binary
matrix to a permutation matrix, and any transposition of two rows over
$\mathbb F_2$ factors into three transvections
($r_i\mapsto r_i+r_j$, $r_j\mapsto r_j+r_i$, $r_i\mapsto r_i+r_j$); equivalently,
E. Artin, *Geometric Algebra* (1957), Ch. IV, on transvections generating
$\mathrm{SL}_m(\mathbb F_2)=\mathrm{GL}_m(\mathbb F_2)$. Each elementary
matrix is realized by one delete-add loop on a suitable displayed basis.
Deletion alone reduces rank; addition alone increases it; the loop preserves
rank and changes the basis. Generation holds up to canonical identifier
allocation and `used`-set growth: each loop retires one identifier and mints a
fresh one, so the generated basis changes are realized up to canonical
identifier allocation. Each loop also mints one identifier, so the generation statement is scoped,
like §4.17, to histories with remaining capacity: past the enumeration's
capacity the add step of a loop is inapplicable (capacity premise). Hence the core moves generate all basis changes
of a fixed-dimensional row space within capacity. $\square$



## 4.19 — Reproduced derivations for the conditional construction cells

Hand derivations, reproduced from
the code-deformation manuscript (`PROOFS.md`) (Theorem 12.1 / manuscript
Theorem 7, Proposition 18.3, Theorem 28.1–28.3) and adapted to this
repository's CSS state model and vocabulary. Evidence, not machine-checked.

Three of the source's steps do not transfer to the transition as specified in
§2, and are marked **corrected** below: Lemma 28.1a, the spliced-sector
paragraph of Theorem 28.2, and the non-spliced $(\le)$ step of Theorem 28.2.
Theorem 28.3 is **refuted** for this transition, not reproduced; the
counterexample is at §4.20.

### Theorem 12.1 (check deletion) — reproduced

Setting: a CSS code with stabilizer group $S$ of rank $s$ on $n$ qubits,
$k=n-s$ logicals; delete $r$ independent generators, giving $S'$ of rank
$s-r$, $k'=k+r$.

1. $k'=k+r$ exactly: independence of the kept generators is inherited, so
 $\dim S'=s-r$ and $k'=n-(s-r)=k+r$.
2. $d'\le d$: $S'\subseteq S$ gives $N(S')\supseteq N(S)$, hence
 $N(S')\setminus S'\supseteq N(S)\setminus S$, and the minimum over the
 larger set is $\le d$.
3. $d'=\min\bigl(d,\ \min_{g\in S\setminus S'}|g|,\ \min\{|E|:E\in N(S')\setminus N(S)\}\bigr)$:
 since $S$ is abelian, $S\subseteq N(S')$ and $N(S)\subseteq N(S')$, so
 $N(S')\setminus S'$ is the disjoint union of (i) old logicals
 $N(S)\setminus S$, (ii) promoted stabilizers $S\setminus S'$, and
 (iii) newly exposed operators $N(S')\setminus N(S)$. Taking minimum
 weights over the three parts gives the formula. $\square$

The two-term formula $\min(d,\min_{S\setminus S'}|g|)$ is false: the third
class (operators anticommuting with a deleted generator) can be lighter, as in
the $[[4,2,2]]$ code $S=\langle XXXX, ZZZZ\rangle$ deleting $ZZZZ$:
$d=2$, the promoted generator has weight $4$, and $X_1$ commutes with
$XXXX$ while anticommuting with $ZZZZ$, so $d'=1$ while the two-term
formula gives $2$. The full-distance deletion
price $d'=\min(d,w_{\rm del},w_{\rm exp})$ is the consumer-supplied form of
this three-class minimum. $\square$

**Sector split ( 2026-11-18).** Deleting a $\tau$-check
leaves the opposite stabilizer span $S_{\bar\tau}$ unchanged, and,
symmetrically, the deleted sector's normalizer $N_\tau(S)$ is unchanged:
the normalizer of $\tau$ is cut out by the rows of the other sector, which
are untouched by a $\tau$-deletion. The promoted stabilizers are $\tau$-type
and become $\tau$-logicals, so the newly introduced logicals in the deleted
sector are exactly the promoted ones:
$d'_\tau=\min(d_\tau,w_{\mathrm{del}})$. The newly exposed normalizer
vectors are $\bar\tau$-type and become $\bar\tau$-logicals, so the newly
introduced logicals in the opposite sector are exactly the exposed ones:
$d'_{\bar\tau}=\min(d_{\bar\tau},w_{\mathrm{exp}})$.
The full distance is $d'=\min(d'_\tau,d'_{\bar\tau})
=\min(d,w_{\mathrm{del}},w_{\mathrm{exp}})$, recovering the three-class
minimum above. $\square$

The two sector minima agree with the earlier all-Pauli reading: a Pauli in
$S\setminus S'$ has a $\tau$-part that is itself in the $\tau$-span and
outside the child's, of no larger weight, so the promoted minimum is the
same; a Pauli in $N(S')\setminus N(S)$ has an other-sector part that is
itself exposed, of no larger weight, so the exposure minimum is the same.
$\square$

### Proposition 18.3 (strict improvement) — reproduced

Setting: stabilizer $S$, add $r$ independent commuting Paulis $A$ with
$S'=S+\langle A\rangle$, $k'=k-r$, killed span $K=S+\langle A\rangle$ over
$S$.

By Proposition 18.2, $d'=\min\{\mathrm{wt}(g):g\in N(S),\ g\in A^\perp,\
g\notin S+\langle A\rangle\}$. Thus $d'=d$ iff some weight-$d$ old logical
survives (commutes with every $a\in A$ and avoids $K$); negating gives

$$
d'>d \iff \text{every old logical class of coset-min-weight }d
\text{ anticommutes with some }a_i\text{ or lies in }K.
$$

Both conditions are class-invariant because $S$ commutes with $A$ and
$K$ is a union of $S$-cosets. $\square$

The consumer's strict-improvement cell carries $d'\ge d+1$ exactly when the
caller supplies an exact old $d$ and an exhaustive enumeration showing every
minimum-weight class is killed; the proposition is the justification for that
hypothesis. $\square$

### Theorem 28.1 (only deleted rows can expose a logical) — reproduced

In an `E-GRAFT` at qubit $q$, the opposite sector's checks are only shortened:
$c\mapsto c\setminus\{q\}$. For any logical $E$ of the child, $E_q=0$, so

$$
\mathrm{popcount}(E\cap(c\setminus\{q\}))
=\mathrm{popcount}(E\cap c),
$$

because $E$ has zero weight at $q$. Commutation parity is unchanged, so a
shortened check imposes exactly the constraint it imposed before. New logicals
can arise only from the $r$ deleted rows. $\square$

### Lemma 28.1a (the promoted term is vacuous) — reproduced, corrected

Let $S_1,\dots,S_m$ be the same-type stabilizers through $q$ and
$C_i=S_iS_{i+1}$ the chain products. The even-weight subspace
$E\subseteq\mathbb{F}_2^{m}$ (vectors with $\sum_i e_i=0$) is spanned by
$e_i+e_{i+1}$, which map under the natural map to $C_i$; any old stabilizer's
part through $q$ has even total multiplicity in the retired rows, so its
restriction to $Q\setminus\{q\}$ lies in the span of the $C_i$ together
with the unchanged $\tau$-rows not through $q$ and the shortened
$\sigma$-rows. Every old stabilizer whose $q$-coordinate is $0$ therefore
**remains a child stabilizer** — it is neither promoted nor killed. The
retired rows $S_i$, whose $q$-coordinate is $1$, are *killed* rather than
promoted: provided at least one opposite-sector row passes through $q$,
$S_i|_{Q\setminus\{q\}}$ anticommutes with every shortened
opposite-sector row through $q$, so it is not a child logical; if no such row
passes through $q$, then $e_q$ commutes with every $\sigma$-row, and
$S_i|_{Q\setminus\{q\}}$ is either a child stabilizer ($e_q$ in the
$\tau$-span) or the restriction of the parent $\tau$-logical $S_i+e_q$,
and the promoted term remains vacuous in either case. No old stabilizer is
promoted to a logical, and the promoted term is $\infty$.
$\square$

> **Correction to the source's wording.** The source's Lemma 28.1a reads
> "no old stabilizer survives a graft", which states the opposite of what the
> argument shows. The argument shows that old stabilizers with $q$-coordinate
> $0$ *do* survive as child stabilizers, and that the retired ones are killed
> rather than promoted; it is the *promotion* that is vacuous, which is what
> the lemma is used for. The even-parity subspace is a subspace of
> $\mathbb{F}_2^{m}$, not of $\mathbb{Z}^{m}$.

### Theorem 28.2 (sector-wise graft price) — reproduced, corrected

For a graft at qubit $q$ in sector $\tau$, with coverage guard, define for the
non-spliced sector $\sigma=\bar\tau$ the **exposed set** as the child
$\sigma$-logicals whose lift touches $q$ (§4.13), and set

$$
w_{\mathrm{expose},\sigma}
=\min\{|z|-1 : z \text{ a parent }\sigma\text{-logical with } z_q=1\},
$$

with $\min\emptyset=\infty$. Then
$d'_\sigma=\min(d_\sigma,w_{\mathrm{expose},\sigma})$.
For the spliced sector $\tau$, the exposure set is **empty** — exactly as
Theorem 28.1 shows, the shortened opposite-sector checks impose no new
constraint, so no new $\tau$-logical appears. The equality $d'_\tau=d_\tau$
fails for a different reason: the child's $\tau$-logicals are the parent
$\tau$-logicals restricted to $Q\setminus\{q\}$ with $x_q=0$, so

$$
d'_\tau=\min\{|x| : x \text{ a parent }\tau\text{-logical with } x_q=0\},
$$

which exceeds $d_\tau$ when every minimum-weight parent $\tau$-logical
touches $q$. The source's $(\le)$ step needs a minimum-weight parent
$\tau$-logical that avoids $q$, and such a logical need not exist. The
spliced sector's lower endpoint therefore carries and its upper endpoint is
reset to $+\infty$ unless a child-valid witness supplies one. The scalar form
$d'=\min(d,w_{\mathrm{expose},\bar\tau})$ and the claim $d'\le d$ are
refuted for this transition (see §4.20).

> **Note on the source's wording of the exposed set.** The source states the
> exposed set set-based, over candidate vectors $E$ with $E_q=0$ that are
> orthogonal to every new opposite-sector check, are outside $S'_\sigma$, and
> fail to commute with some old check. The definition used here is the one
> §4.13 derives and `spec/JUDGMENT_LAYER.md` §2c states: the exposed set is
> the child $\sigma$-logicals whose lift touches $q$, and the price is its
> minimum weight, which is $|z|-1$ for the parent $\sigma$-logical $z$ it
> comes from. The two are the same set *in this repository's transition*,
> because §4.13's bijection identifies the child $\sigma$-logicals with the
> restrictions of the parent $\sigma$-logicals; the source's set-based wording
> is recorded here for provenance.

*Proof (non-spliced sector).* The promoted term is vacuous for the
non-spliced sector for a simpler reason: the child $\sigma$-span is the
restriction of the parent $\sigma$-span, so no $\sigma$-stabilizer can
become a $\sigma$-logical. (Lemma 28.1a, which concerns $\tau$-type
stabilizers through $q$, is not needed here.) Restriction to
$Q\setminus\{q\}$ is a
bijection from parent $\sigma$-logicals to child $\sigma$-logicals (§4.13),
and $|z|_{Q\setminus\{q\}}|=|z|-z_q$ for a parent $\sigma$-logical $z$.
Split the parent $\sigma$-logicals by $z_q$, and write
$A=\min\{|z|:z\text{ a parent }\sigma\text{-logical with }z_q=0\}$ and
$B=\min\{|z|-1:z\text{ a parent }\sigma\text{-logical with }z_q=1\}
=w_{\mathrm{expose},\sigma}$, with $A=+\infty$ or $B=+\infty$ when the
corresponding set is empty. The bijection gives
$d'_\sigma=\min(A,B)$ and $d_\sigma=\min(A,B+1)$, hence
$d'_\sigma=\min(d_\sigma,w_{\mathrm{expose},\sigma})$.

> **Correction to the source's proof.** The source argues that "a surviving
> old logical is also a child logical, so the minimum is attained at one of
> the two terms". That covers only parent $\sigma$-logicals with $z_q=0$ —
> the case $A\le B+1$. When every minimum-weight parent $\sigma$-logical
> touches $q$, $A>B+1$ and the minimum is attained on the $z_q=1$ side
> instead: a minimum-weight parent $\sigma$-logical $z$ has $z_q=1$, and its
> restriction has weight $d_\sigma-1=|z|-1$, which is exactly what the
> exposure term counts. The equality survives, but the stated reason for it
> does not, and the case split has to be made explicit.

For $\sigma=\tau$ (spliced sector), the lower endpoint carries and the upper
endpoint is reset to $+\infty$ (§4.13). $\square$

### Theorem 28.3 (scalar monotonicity) — refuted for this transition

The source's Theorem 28.3 states a scalar price
$d'=\min(d,w_{\mathrm{expose},\bar\tau})$ together with the monotonicity
$d'\le d$. For the transition as specified in §2, **both statements are
false**, so this is a refutation and not a reproduction. The $8$-qubit
example of §4.20 has $d=2$ in the parent and $d'=3$ in the child, so
$d'\le d$ fails for every value of the price, and no scalar minimum can
reproduce the child's distance. What survives is the sector-wise form of
Theorem 28.2, $d'_\sigma=\min(d_\sigma,w_{\mathrm{expose},\sigma})$ for the
non-spliced sector, together with the spliced sector's $d'_\tau\ge d_\tau$.
The full distance $d'=\min(d'_\tau,d'_{\bar\tau})$ is therefore neither
$\le$ nor $\ge d$ in general. $\square$

These derivations are reproduced in-repository; the cells remain **conditional**
on the consumer-supplied hypotheses, but their source derivations are no longer
external. $\square$

## 4.20 — The graft examples that refute the scalar form

Two worked examples, checked with the repository's own exact-distance oracle
(`machine/experiments/priced_conformance_harness.py`, `exact_distances`). The
oracle is an external exhaustive enumeration kept in that experiment only; it
is evidence, not a proof, and the consumer never calls it.

Throughout, $Q=\{0,\dots,n-1\}$, rows are given as supports, $d_X$ and $d_Z$
are the sector distances, and $d=\min(d_X,d_Z)$.

### The spliced sector is not carried exactly — 7 qubits

$X$ rows $(0,4,6)$, $(2,4)$, $(0,1,4,5,6)$, $(0,2,3,5,6)$; $Z$ rows
$(1,2,3,4,5,6)$, $(0,2,4)$. Graft at $q=0$, $\tau=Z$, chain $[(0,2,4)]$.
The opposite-sector guard holds ($0$ lies in the $X$ row $(0,4,6)$), coverage
holds, $k'=k=1$.

| | $d_X$ | $d_Z$ | $d$ |
| --- | --- | --- | --- |
| parent | 2 | 2 | 2 |
| child | 2 | **3** | 2 |

The only weight-2 $Z$-logical of the parent is $Z$ on $\{0,6\}$, which touches
$q$, so it does not survive; and no weight-2 $Z$-logical of the child exists,
because on $\{1,\dots,6\}$ every qubit has a distinct membership pattern
across the child's $X$ rows. The spliced sector's distance rises from $2$ to
$3$, so the rule $d'_\tau=d_\tau$ is false, and an interval that carried the
spliced upper endpoint $2$ would exclude the child's exact $3$.

### The full distance can increase — 8 qubits

$X$ rows $(2,5,6,7)$, $(0,4,6,7)$, $(0,2,3,6)$, $(0,1,2,5,6)$; $Z$ rows
$(0,4,6,7)$, $(0,1,2,3,6)$, $(3,4,5,6)$. Graft at $q=1$, $\tau=X$, chain
$[(0,1,2,5,6)]$.

| | $d_X$ | $d_Z$ | $d$ |
| --- | --- | --- | --- |
| parent | 2 | 3 | 2 |
| child | **3** | 3 | **3** |

The parent's only weight-2 $X$-logical is $X$ on $\{1,2\}$, which touches
$q=1$; its restriction has weight $1$, and the child has no weight-2
$X$-logical at all, so the child's $X$-distance is $3$. The full distance
rises from $2$ to $3$, which refutes $d'\le d$ for every value of the
exposure price: a price of $3$ bounds $d'$ by $3$, not by the parent's $2$,
and the child's exact $3$ is excluded by any interval whose upper endpoint
is the parent's $2$.

### What the corrected rules emit on these two examples

Seeded with the parent's exact intervals, the consumer under the corrected
rules of §4.13 emits, on the 7-qubit example, full $[0,2]$, $X$ $[0,2]$ and
$Z$ $[2,+\infty)$ — the spliced lower endpoint carries and its upper endpoint
is dropped — and on the 8-qubit example, full $[0,3]$, $X$ $[2,+\infty)$ and
$Z$ $[0,3]$. Every emitted interval contains the child's exact distance in
both cases. Under a supplied exposure price of $3$, the 8-qubit example emits
full $[2,3]$, $X$ $[2,+\infty)$ and $Z$ $[3,3]$, again containing the exact
distances. The rules before the 2026-10-21 correction carried the parent's
upper endpoint instead, and on the 8-qubit example that excluded the exact
$3$ and made `decide(3)` return `prune`.

These two examples are also regression inputs in
`machine/test_priced_calculus.py`.


## 4.21 — Interaction-radius transport (`OBL-LOCALITY-TRANSPORT`)

 Evidence, not machine-checked; re-derived
.

Let $C$ be well-formed, let $\lambda$ be a layout covering every qubit of $Q$
— one coordinate per qubit, a layer count $\rho$, optionally a module id per
qubit — and let

$$\mathrm{diam}_\lambda(s)=\max_{a,b\in s}\|\lambda(a)-\lambda(b)\|_2$$

be the diameter of a support in that layout. Define the **interaction
radius**

$$r(C,\lambda)=\max\{\mathrm{diam}_\lambda(s): s\in\mathit{rows}\},$$

and $r=0$ for an empty display.

The radius is a derived property of the display **relative to the layout**, in
the same sense that $w$ is a derived property of the display: it is computed,
never stored, and no search is involved. The layout is ledger data, not state
data ([`spec/STATE_MODEL.md`](STATE_MODEL.md) §1, §3): it is not minted, not
part of identity, and not transported by `used`. The radius is therefore a
function of the *pair* (state, layout); a state with no layout has no radius,
and the calculus never claims one for the state alone.

Throughout, $\lambda'=\lambda\vert_{Q'}$ is the layout restricted to a qubit set
$Q'$. Every transition either preserves $Q$, removes one qubit from it, or
forms a disjoint union; and the state keeps the parent's qubit labels, so the
child's coordinates are the parent's coordinates read at the child's qubits.

- **`C-SKIP`.** $Q'=Q$ and the display is unchanged, so $r'=r$.

- **`C-DELETE-CHECK`.** $Q'=Q$ and the display loses one row $r_0$, so
 $$r'=\max\{\mathrm{diam}_\lambda(s): s\in\mathit{rows}'\}\le r.$$
 The inequality is deletion of one element from the set the maximum is taken
 over. The value is exact and no hypothesis is needed, and the direction is
 the useful one: a deletion can only lower the radius.

- **`C-ADD-CHECK`.** $Q'=Q$ and the display gains one row $r_{\mathrm{new}}$, so
 $$r'=\max\bigl(r,\ \mathrm{diam}_\lambda(r_{\mathrm{new}})\bigr).$$
 Exact, and no hypothesis is needed.

- **`C-DIRECT-SUM`.** $Q'=Q_A\sqcup Q_B$ and the display is the concatenation of
 the two displays, so with $\lambda'$ the disjoint union of the two layouts,
 $$r=\max(r_A,r_B).$$
 The *radius* law needs no hypothesis. The *honesty* of the merged layout
 does, and this cell is conditional on it — see below.

- **`E-GRAFT` at $q$.** $Q'=Q\setminus\{q\}$ and $\lambda'=\lambda\vert_{Q'}$.
 The selected-sector rows touching $q$ are replaced by their adjacent products
 $a_i\oplus a_{i+1}$ restricted to $Q'$, and the opposite-sector rows are
 shortened at $q$. The exact value is
 $$r'=\max\{\mathrm{diam}_{\lambda'}(s): s\in\mathit{rows}'\},$$
 a recomputation that needs no hypothesis. The **bound** is the substantive
 part:

 > **Claim.** $r'\le 2r$.

 *Proof.* Let $a_i,a_{i+1}$ be two consecutive rows of the graft chain, so
 $q\in\mathrm{supp}(a_i)\cap\mathrm{supp}(a_{i+1})$, and let
 $b=(a_i\oplus a_{i+1})\cap Q'$ be the support of the minted row. Take
 $u,v\in b$. Each of $u,v$ lies in $a_i\setminus\{q\}$, in
 $a_{i+1}\setminus\{q\}$, or one in each.

 - Both in $a_i\setminus\{q\}$: $u,v\in a_i$, so
 $\|u-v\|\le\mathrm{diam}_\lambda(a_i)\le r$.
 - Both in $a_{i+1}\setminus\{q\}$: likewise
 $\|u-v\|\le\mathrm{diam}_\lambda(a_{i+1})\le r$.
 - One in each: say $u\in a_i\setminus\{q\}$ and
 $v\in a_{i+1}\setminus\{q\}$. Since $q$ belongs to both rows, the
 triangle inequality gives
 $$\|u-v\|\le\|u-q\|+\|q-v\|
 \le\mathrm{diam}_\lambda(a_i)+\mathrm{diam}_\lambda(a_{i+1})\le 2r.$$

 Hence $\mathrm{diam}_{\lambda'}(b)\le 2r$. The untouched selected-sector rows
 keep their diameter, at most $r$. The opposite-sector rows are shortened at
 $q$, and removing a point from a set cannot increase its diameter, so each
 is at most $r$. Every row of the child therefore has diameter at most $2r$,
 and $r'\le 2r$. $\square$

 **The non-increase claim is false.** $r'\le r$ does not hold: a graft can
 increase the radius. Over the qLDPC challenge's board entries with $n\le 14$
 carrying a two-dimensional layout, at the pinned commit 9d30c66a, 823 grafts
 are applicable and 198 of them increase the radius, the largest observed
 ratio being $r'/r=1.6125$ (`machine/experiments/layout_graft_survey.py`;
 report `machine/experiments/layout_graft_survey.json`, reproduced
 2026-11-10). The survey is evidence, never confirmation; what it shows is
 that the naive monotonicity is refuted by example, and the factor-of-two
 bound is what survives.

**Honesty.** A layout is *honest* when at most $\rho$ qubits share a site and
distinct sites are at least $1$ apart. Honesty is a property of the layout
alone, not of the check set. It is inherited unchanged by `C-SKIP`,
`C-DELETE-CHECK` and `C-ADD-CHECK`, and it is preserved by `E-GRAFT`: removing
a qubit from a site can only lower that site's occupancy, and removing a site
from the point set can only raise the minimum distance between distinct sites.
A direct sum does **not** preserve honesty automatically — merging two layouts
can place two qubits on one site — so the direct-sum cell requires a merged
layout that is honest.

**What this does not claim.** The radius is not a distance. No lower bound,
interval, price, witness, or minimum-weight enumeration enters any rule
above, because none is needed: the quantity is exactly computable from the
display and the layout. The locality class is not claimed here either; it is a
consumer-side verdict computed from the transported radius against
consumer-supplied caps, and its transport follows from the rules above rather
than from a separate cell.

**Extension transitions (added 2026-11-10).** The layout cells of
[`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5 for the transitions admitted
after the derivation above rest on two observations already used for the
graft: removing a point from a support cannot increase its diameter, and a
maximum over a subset is no larger than the maximum over the set. As above,
$\lambda'=\lambda\vert_{Q'}$ for a child namespace $Q'$, and every exact value
is a recomputation over the child's display that needs no hypothesis.

- **`E-PEEL` at $q$** (§4.28). $Q'=Q\setminus\{q\}$. The peeled row is
 retired, the other selected-sector rows are $q$-free and unchanged, and every
 opposite-sector row is shortened at $q$. Each child row's support is a subset
 of some parent row's support, so its diameter in $\lambda'$ is at most that
 row's diameter in $\lambda$, which is at most $r$; taking the maximum over
 the child's rows gives $r'\le r$.
- **`E-PUNCTURE` at $q$** (§4.29). $Q'=Q\setminus\{q\}$ and only the $q$-free
 rows survive, each unchanged. The child's display is a subset of the
 parent's, so $r'\le r$.
- **`E-LOCAL-HADAMARD` at $T=Q$** (§4.27). The namespace and every support
 are unchanged; only the sector labels swap. The set of supports is the same,
 so $r'=r$. At a split subset $\varnothing\subsetneq T\subsetneq Q$
 (§4.27(b)), the namespace and the layout are unchanged. Every output support
 is a subset of a parent support, so its diameter is at most that support's
 diameter, and $r'\le r$.
- **`P-REBASE`** (§4.26). The namespace and the layout are unchanged, and the
 selected sector's rows are replaced by $\mathbb{F}_2$-combinations whose
 supports are symmetric differences of the old supports. The exact value is
 the recomputation, and no direction holds. On the three-qubit state with
 $X$ rows $\{0,1\}$ and $\{1,2\}$, an empty $Z$ display, and the qubits at
 $0$, $1$, and $2$ on a line, the mix with rows $(1,1)$ and $(0,1)$ replaces
 $\{0,1\}$ by $\{0,2\}$ and raises the radius from $1$ to $2$; the same mix
 applied to the result replaces $\{0,2\}$ by $\{0,1\}$ and lowers it back to
 $1$. Both directions occur, so the cell records none.
- **`E-EXTEND`** (§4.30). With $\Delta=\emptyset$ the transition appends
 `C-ADD-CHECK` rows over $Q$, and the `C-ADD-CHECK` cell applies once per
 added row. With $\Delta\neq\emptyset$ the parent's layout covers $Q$ only,
 so the child has a radius only when a layout $\lambda'$ on $Q\cup\Delta$ is
 supplied. The cell reads the parent's radius $r$ in $\lambda$, so the old
 rows must keep their diameters, which holds exactly when $\lambda'$ agrees
 with $\lambda$ on $Q$; the cell takes that agreement as its premise. Under
 it, $r'=\max(r,\max\{\mathrm{diam}_{\lambda'}(s):s\in\mathit{rows}'_{\rm new}\})\ge r$.
- **`E-GLUE`** (§4.31). The state update is the direct-sum update followed by
 one canonically minted row per seam check, so the layout is the two factor
 layouts blockwise, as for `C-DIRECT-SUM`, with a merged layout supplied, and
 the radius is the direct-sum cell followed by one `C-ADD-CHECK` cell per
 seam check: $r=\max(r_A,r_B,\max\{\mathrm{diam}(s):s\ \text{a seam row}\})$,
 with every diameter read in the merged layout, so $r\ge\max(r_A,r_B)$.

**Honesty under restriction.** If $\lambda$ is honest, at most $\rho$ qubits
per site and distinct sites at least $1$ apart, then so is $\lambda\vert_{Q'}$
for every $Q'\subseteq Q$: removing qubits can only lower a site's occupancy,
and removing sites can only raise the least distance between distinct sites.
This is the honesty cell of `E-GRAFT`, `E-PEEL`, and `E-PUNCTURE`. For the
transitions that leave the layout unchanged (`C-SKIP`, `C-DELETE-CHECK`,
`C-ADD-CHECK`, `E-LOCAL-HADAMARD`, `P-REBASE`, and `E-EXTEND` with
$\Delta=\emptyset$) the cell is immediate, since honesty is a property of the
layout alone. The blockwise merge of `C-DIRECT-SUM` and `E-GLUE` and the
supplied layout of `E-EXTEND` are not restrictions of the parent's layout:
two honest summands can share a site or sit closer than $1$ once merged, and
a new qubit can be placed on a full site. Their cells are therefore
conditional on the honesty of the merged or supplied layout.

**Evidence, not confirmation.** The randomized layout-conformance harness
(`machine/experiments/layout_conformance_harness.py`) transits every
transition on random small states and layouts, checks each cell's direction,
formula, and honesty claim in exact arithmetic, and compares the consumer's
own layout transport with the cells. A run with no violation fails to falsify
the cells and establishes nothing beyond the derivations above.

## 4.22 — Tanner-connectivity transport

 Evidence, not machine-checked; re-derived
.

Let $\Gamma(C)$ be the combined X+Z Tanner graph of a presented state's
**displayed** rows: one node per qubit of $Q$, one node per displayed row, one
edge for every row–qubit incidence. Let $\kappa(C)$ be its number of connected
components. Like $w$, $\kappa$ is a derived property of the display: computed,
never stored, no hypothesis. Each construction is a one-liner on the
node-and-edge description of the primitive's state update.

- **`C-SKIP`.** The state is unchanged, so $\kappa'=\kappa$. $\square$

- **`C-ADD-CHECK`.** The child's node set is the parent's plus one check node,
 and its edge set is the parent's plus that node's support edges; existing
 adjacency is retained. So any two nodes that were in one component are in
 one component after the step, and $\kappa'\le\kappa$. $\square$

- **`C-DELETE-CHECK`.** The child's node set drops one check node and its
 incident edges. An already-connected graph can disconnect: the parent can
 lose a cut vertex. The exact child value is a recomputation; no hypothesis
 is needed. $\square$

- **`C-DIRECT-SUM`.** Under the disjointness premises no edge joins the two
 factors (no shared qubit; each displayed row is in exactly one factor), so
 the child's Tanner graph is the disjoint union of the factors' graphs and
 $\kappa'\ge 2$ whenever both are nonempty: the direct sum certifies a
 disconnected code. **This is the reason the qLDPC challenge's
 `tanner_connected` hard gate rejects a direct sum as a board-advancing
 submission** — moving that fact out of the 2026-10-19 fieldnote. $\square$

- **`E-GRAFT` at $q$.** The child drops the qubit node $q$; the chain rows
 touching $q$ are replaced by the products $a_i\oplus a_{i+1}$ restricted to
 $Q'$, and the opposite-sector rows are shortened at $q$. Edges through $q$
 and the touching rows vanish, so a parent connected through them can
 disconnect; the exact child value is a recomputation. $\square$

**What this does not claim.** The Tanner graph is built from the displayed
rows, so connectivity is display-relative (like $w$ and $r$): $\kappa$ is not
part of $\equiv$ and not a code-level invariant. The strictly stronger
stabilizer-group predicate of the same gate is implemented in the consumer
(`stabilizer_group_components`, matching the verifier's per-sector reduction)
but is not carried as a spec cell.

## 4.23 — Factorization of derived terms (`OBL-DERIVED-TERM-FACTORIZATION`)

 Evidence, not machine-checked; re-derived in Lean (`KernelObligations.lean`). Discharges `OBL-DERIVED-TERM-FACTORIZATION`.

A *derived command* is, by the admission rule of `spec/CLAIMS.md`, a named
operation whose signature and equivalence notion ($\equiv$ or $\approx$) are
fixed at admission time. The calculus admits such a command only after it has
been proved equivalent to a sequence of elementary commands
(`C-SKIP`, `C-DIRECT-SUM`, `C-DELETE-CHECK`, `C-ADD-CHECK`, `C-SEQUENCE`).

**Claim.** Every derived command admitted under that rule factors into a
canonical finite sequence of elementary commands, and its equivalence to that
sequence is inherited from the elementary steps.

The argument is structural and uses only results already in this repository:

1. **Closure under sequencing.** `C-SEQUENCE` (`spec/OPERATIONAL_SEMANTICS.md`
 §2) composes two evaluations sharing an intermediate state, so any finite
 sequence of elementary commands is itself a command of the calculus. A
 derived command is therefore expressible as a single `C-SEQUENCE` tree.

2. **Associativity of sequencing.** `OBL-SEQUENCE-ASSOCIATIVITY` is discharged
 at §4.8: $(m_1;m_2);m_3 \equiv m_1;(m_2;m_3)$ as commands, because the
 intermediate state is unique up to $\equiv$ and `steps` is semantically inert. Hence the factorization is insensitive to parenthesization;
 a derived command has a canonical flat sequence.

3. **Canonical minting.** I3 makes the identifier allocated by each
 `C-ADD-CHECK` a function of the current $\mathsf{used}$ set, and `C-DELETE-CHECK`
 does not mint. Thus the identifiers produced by a fixed elementary sequence
 are determined by the initial $\mathsf{used}$ set and the order of the
 additions in the sequence; two factorizations with the same elementary steps
 in the same order mint identically. Reordering additions changes which
 minted identifier labels which row, and the two results are in general
 neither $\equiv$ nor $\approx$: $\approx$ transports qubits and leaves
 identifiers untouched (§4.22), and §4.10's `Add`/`Add` case (the
 witness of `OBL-CROSS-SECTOR-PERMUTATION`) gives two orders of
 opposite-sector additions whose outputs no admitted equivalence
 identifies. The factorization is therefore stated for a fixed ordered
 elementary expansion: a derived command is admitted with one order of its
 additions, and its identifiers are those of that order. Associativity
 (step 2) flattens an expansion; it does not identify its reorderings.

4. **Equivalence inheritance.** Each elementary step's carry/equivalence
 properties are recorded in `spec/JUDGMENT_LAYER.md` §2. A sequence's
 overall equivalence is the composition of its steps' equivalences, by
 `C-SEQUENCE`'s transitivity of $\equiv$ (and $\approx$ where the signature
 demands it). Therefore a derived command's equivalence to its factorization
 is the composition of the steps' equivalences, all of which are already
 proved or recorded as conditional.

5. **Instances already identified.** Multi-row deletion as a batch operation
 factors into repeated `C-DELETE-CHECK` (order independence discharged at
 `OBL-ORDER-INDEPENDENT-DELETION`, §4.10's Case 1 for delete/delete). The
 row-replacement loop factors into `C-DELETE-CHECK` then `C-ADD-CHECK`
 (§4.16, generation at §4.18). Both satisfy the admission rule above.

**Conclusion.** The admission rule is satisfiable: every derived command whose
signature and equivalence notion are fixed at admission time factors into a
canonical elementary sequence, with deterministic minting and inherited
equivalence. No derived command is admitted without such a factorization
proof; the framework provides the primitives and the associativity/canonical-minting
results that make the proof mechanical. $\square$

## 4.24 — Certificate-path keying and route-scoping (`OBL-CERTIFICATE-PATH-KEYING`)

 Evidence
status of `OBL-CERTIFICATE-PATH-KEYING`: `proved`. Discharges
`OBL-CERTIFICATE-PATH-KEYING`. The three Gate 5 questions recorded
at the end of this section were settled by the 2026-12-02 maintainer decision
(recorded in the decision log).

The reserved `certificate-checked` path attaches to **per-state atomic
judgments** and never to operation contracts .
Two things are owed: keying and route-scoping.

**Keying.** A certificate speaks for an instance identified by the
triple $(C, P, \sigma)$: the state $C$, the property $P$, and the sector
$\sigma$ where $P$ is sector-indexed. The certificate is keyed to that triple;
it is not transferable to a different state, property, or sector. An
operation-contract claim is over a triple $(m, S, S')$ of command and two
states, not a single state, so a per-state certificate can never support an
operation-contract claim: the keying domains do not match. This is the typing
discipline that makes 's distinction checkable.

**Route-scoping.** To establish that a claim labelled
`unavailable` on route $R$ is not derivable on route $R'$, the checker
re-runs the calculus's derivability check — the same syntax-directed rule
system and the same premises — on $R'$. Because derivability is a property of
the rule system applied to a stated state, and the rules are syntax-directed
with finite premises (card conditions, independence, commutation), absence of a
derivation on $R'$ is verified by the same procedure that would find one:
failure of the premises, not a search over distances. Opacity (D2) forbids a
rule from *computing* a distance; route-scoping asks only about derivability
of the judgment, so the two obligations do not discharge each other.

**Mechanized checker.** The checker of
`lean/CodeCalculus/CertificateChecker.lean` has this keying: its
soundness theorems conclude a fact about one state term, with the sector
distance as the property and one sector, and no premise or conclusion
mentions a command or a second state. It does not mechanize route-scoping.

**Gate 5 disposition (2026-12-02).** By maintainer decision
(recorded in the decision log): (1) the instance
triple $(C, P, \sigma)$ is the intended certificate keying; (2) a checker does
not need to additionally discharge a non-derivability proof (per-state soundness
is sufficient); and (3) `certificate-checked` remains strictly per-state with no
operation-contract variant. $\square$ (discharge)

## 4.25 — Presentation conjugation (`OBL-PRESENTATION-CONJUGATION`)

 Evidence, not machine-checked. Discharges `OBL-PRESENTATION-CONJUGATION` with §4.56. The deletion, skip, and sequence clauses are mechanized as a law about commands (`relabel_delete_comm`, `relabelConj_skip`, `relabelConj_seq`, `lean/CodeCalculus/Relabel.lean`); the other clauses are hand-derived only. (Until 2026-11-27 this header said the section was re-derived in `KernelObligations.lean`, which holds no relabeling content.)

Let $\sigma$ be a permitted qubit relabeling: a bijection on the qubit
namespace $Q$ that transports the display (qubits, displayed rows, sector
labels) and leaves identifiers and the $\mathsf{used}$ set untouched, so that
$S\approx \tilde S$ with $\tilde S=\sigma S$. Presentation equivalence
transports qubits and displayed rows but not identifiers
([`TAXONOMY.md`](TAXONOMY.md) §1.4); $\sigma$ acts on supports and qubit
labels only. Supports are presented in increasing order by the display
contract, so a transported support is presented in the child's label order.

**Claim.** For every command $m$ in the MVP kernel and every state $S$:
$$\mathrm{Eval}(m,S,S') \iff
\mathrm{Eval}(\sigma m,\tilde S,\widetilde{S'})$$
where $\sigma m$ is the transported command (support-transported for
additions, identifier-stable for deletions, pointwise for sequences), and
$\widetilde{S'}=\sigma S'$.

The proof is by structural induction on the evaluation derivation. Each
clause below checks that every premise of the rule is invariant under
$\sigma$ and that the conclusion state transports.

- **`C-SKIP`.** $\mathrm{Eval}(\mathsf{skip},S,S)$ holds iff
 $S'=S$. Under $\sigma$, $\mathrm{Eval}(\mathsf{skip},\tilde S,\tilde S)$
 holds iff $\widetilde{S'}=\tilde S$, i.e. $\sigma S'=\sigma S$, i.e.
 $S'=S$ since $\sigma$ is a bijection. $\square$ for skip.

- **`C-DIRECT-SUM` (expression level).** For $\oplus$, a global bijection
 preserves disjointness:
 $\sigma Q_A\cap \sigma Q_B=\sigma(Q_A\cap Q_B)$, and $\mathsf{used}$ is
 untouched by $\sigma$, so $\mathsf{used}$-disjointness is label-invariant.
 Hence $\mathrm{EvalExpr}(e_1\oplus e_2,S)$ iff
 $\mathrm{EvalExpr}(\sigma(e_1\oplus e_2),\tilde S)$, with output
 $\widetilde{S_1\oplus S_2}=\tilde S_1\oplus \tilde S_2$. Per-summand
 relabelings compose with the summand embedding; relabelings cutting across a
 summand boundary are outside the congruence's scope ( scoping). $\square$
 for direct sum.

- **`C-DELETE-CHECK`.** Premises:
 1. $\mathrm{DisplayedGenerator}(r,S)$: $r$ names a live row of $S$.
 The row set transports bijectively and identifiers are untouched, so $r$
 names a live row of $\tilde S$. Conversely the same map back.
 2. $\mathrm{IndependentGenerator}(r,S)$: $r$'s vector is not in the
 span of the other rows in its sector. Linear span membership is invariant
 under the coordinate permutation $\sigma$ on qubit labels, so independence
 transports in both directions.
 Conclusion: $\mathrm{deleteState}(S,r)$ removes the row with id $r$
 and leaves $\mathsf{used}$ unchanged. Since $\sigma$ commutes with filtering
 by id, $\sigma(\mathrm{deleteState}(S,r))=
 \mathrm{deleteState}(\tilde S,r)$. Thus
 $\mathrm{Eval}(\mathrm{delete}_r,S,S')$ iff
 $\mathrm{Eval}(\mathrm{delete}_r,\tilde S,\widetilde{S'})$,
 with the same identifier $r$ on both sides (identifier-stable).
 $\square$ for deletion.

- **`C-ADD-CHECK`.** The transported command is
 $\mathrm{addStab}_{\sigma r}$, where $\sigma r$ is the transported
 support. Premises:
 1. $\mathrm{supportSubset}(r,Q)$: $\sigma$ maps $Q$ to $\tilde Q$, so
 $\sigma r\subseteq \tilde Q$.
 2. $r.\mathrm{Nodup}$ and $r$ sorted: $\sigma$ is injective, so nodup
 transports; sortedness is re-presented in the child's label order by the
 display contract.
 3. Commutation: for every opposite-sector row $x\in S$,
 $\mathrm{supportIntersectionSize}(r,x.\mathrm{support})\bmod 2=0$.
 $\sigma$ is a bijection, so
 $|\sigma r\cap \sigma x.\mathrm{support}|=|r\cap x.\mathrm{support}|$;
 parity is preserved for every transported opposite-sector row.
 4. Independence:
 $\neg\mathrm{inSpanRows}(S.Q,\mathit{sectorRows}(S,\tau),
 \mathrm{rowVector}(S.Q,\langle\mathrm{mint}(\mathsf{used}),\tau,r\rangle))$.
 Coordinate permutation $\sigma$ preserves span membership, and
 $\mathrm{mint}(\mathsf{used})$ is unchanged because $\sigma$ does not
 touch $\mathsf{used}$ (identifiers are not qubit labels), so the minted
 identifier agrees on both sides.
 Conclusion: $\mathrm{addState}(S,\tau,r)$ appends a row with id
 $\mathrm{mint}(\mathsf{used})$, sector $\tau$, support $r$, and updates
 $\mathsf{used}$. Transporting gives $\mathrm{addState}(\tilde S,\tau,
 \sigma r)$ with the same minted id and $\mathsf{used}$, so
 $\widetilde{S'}=\mathrm{addState}(\tilde S,\tau,\sigma r)$.
 Hence $\mathrm{Eval}(\mathrm{addStab}_{r:\tau},S,S')$ iff
 $\mathrm{Eval}(\mathrm{addStab}_{\sigma r:\tau},\tilde S,\widetilde{S'})$.
 The transported command **must** be used: with the same command
 $\mathrm{addStab}_{r:\tau}$ on both sides the congruence fails for
 additions, as the witness shows (swap of qubits 1 and 2 makes an
 $X$-addition applicable on $S$ but not on $\sigma S$ because the
 commutation parity changes). $\square$ for addition.

- **`C-SEQUENCE`.** By induction on the two sub-derivations: if
 $\mathrm{Eval}(m_1,S,S_1)$ iff
 $\mathrm{Eval}(\sigma m_1,\tilde S,\widetilde{S_1})$ and
 $\mathrm{Eval}(m_2,S_1,S')$ iff
 $\mathrm{Eval}(\sigma m_2,\widetilde{S_1},\widetilde{S'})$, then
 $\mathrm{Eval}(m_1;m_2,S,S')$ iff
 $\mathrm{Eval}(\sigma m_1;\sigma m_2,\tilde S,\widetilde{S'})$.
 $\square$ for sequences.

- **`E-GRAFT` (extension).** The graft is not in the MVP kernel statement's
 scope, but the same transported-command pattern applies: the grafted qubit
 transports to $\sigma q$; touching rows transport bijectively; the chain
 order is preserved up to the bijection on identifiers; coverage, sortedness
 of minted supports, and $\mathsf{stateK}$ preservation are all invariant
 under coordinate permutation $\sigma$ (bitmask rank is invariant under
 column permutation) and under identifier-stable minting ($\mathsf{used}$
 unchanged). Hence the graft clause transports with command
 $\mathrm{graft}_{\sigma q,\tau,\sigma(\vec r)}$. $\square$ for graft.

**Expression congruence (scoped).** For $\oplus$, the congruence holds for
relabelings applied uniformly to the whole sum: a global bijection preserves
disjointness as above, and $\mathsf{used}$-disjointness is label-invariant.
Per-summand relabelings are covered by composing with the summand's embedding
into the sum. Relabelings that cut across a summand boundary are outside the
congruence's scope; this scoping is part of the disposition and is not a
gap to be closed by a later rule.

**`P-REBASE`.** Deferred in the MVP: its clause cannot be exercised until
support-sensitive applicability is formalized, so it contributes no case to
the induction above. This is a position, not an omission.

**Conclusion.** The transported-command congruence holds for the MVP kernel
(skip, direct sum, delete, add, sequence) and extends to the in-scope graft
by the same argument. Since 2026-11-27 `P-RELABEL` is a command, and §4.56
restates this congruence as a law about commands for the kernel commands, the
graft, `E-SPLIT`, and `P-RELABEL` with a permutation of $Q$. The relabeling
after $m$ is restricted to the child's namespace, which the graft shrinks.
Direct sum keeps the expression-level form above. Same-command congruence is false for additions; the
counterexample is the motivation for the transported form and is not
repaired by any rule in the kernel. $\square$

## 4.26 — `P-REBASE` presentation identity and `OBL-REBASE-GENERATION`

 Evidence, not a
machine-checked proof; re-derivation target is the generic-core slices. The distance
identity is machine-checked for the exact sector distance
(`exactDistance_rebaseState`, `lean/CodeCalculus/Gate6Soundness.lean`); the rank identity is `sectorRank_rebaseState`
(`lean/CodeCalculus/RebaseRankSector.lean`).

**Set-up.** In a well-formed presented CSS state the displayed $\tau$-rows of a
sector $V_\tau=(v_1,\ldots,v_m)$ are independent (I2) and span the sector's
row space (reading (A) of D-3: $X=\langle \mathit{rows}_X\rangle$ by
construction). The command $\mathrm{rebase}_{\tau;M}$ names a matrix
$M\in\mathbb{F}_2^{m\times m}$; the registered output replaces each $v_i$ by
$v_i'=\bigoplus_j M_{ij}v_j$ with canonical mint identifiers, $m$ of them, under
the capacity premise of the `C-ADD-CHECK` card: a history that
cannot mint $m$ more identifiers makes the rebase inapplicable. (Sterile technicality:
a nonempty display is presupposed by the $m\times m$ shape; the empty sector
($m=0$) has no rebase command — there is nothing to rebase, and the move is
inapplicable.)

**Ambient membership (W22).** The output rows are $\mathbb{F}_2$-combinations
(symmetric differences) of the input sector's displayed supports, so each new
support is a subset of $Q$; the qubit namespace $Q$ is unchanged. No row leaves
the ambient space $\mathbb{F}_2^Q$. A constructed row that did would be
malformed at the encoding, not a no-derivation.

**Row space.** $\langle v_1',\ldots,v_m'\rangle = \langle V_\tau M\rangle =
\langle V_\tau\rangle$ because the columns of $M$ span
$\mathbb{F}_2^m$ (M invertible): every $v_i' = V_\tau M_i$ with $M$'s rows
spanning — so the matrix of row combinations has full column rank, and the
combination map $\mathbb{F}_2^m \to \langle V_\tau\rangle$,
$c \mapsto \bigoplus_j c_j v_j$ is a bijection (I2 independence: only
$c=0$ gives the zero vector). Hence the *span* of $\{v_i'\}$ equals the span
of $\{V_\tau M\} = $ span of $\{V_\tau M c: c \in \mathbb{F}_2^m\}$, and
$\{V_\tau c\} = \{c' \in \langle V_\tau\rangle\}$ exhausts $\langle
V_\tau\rangle$ exactly — so span$(v_i') = $ span$(v_i)$. ∎

**Output I1.** The opposite sector's row space is untouched, and each new
$X$-candidate's *subspace* is the same old $X$-span: mutual orthogonality
depends only on the two row spaces, so $X'\perp Z'$ iff $X\perp Z$ ⟸ I1 of
the input. ∎

**Output I2 (independence).** The $v_i'$ are exactly $V_\tau M$; they are
independent iff $M$ is invertible on $\mathbb{F}_2^m$-column space over I2-independence
— $\bigoplus c_i v_i' = V_\tau (M^{\intercal} c)$-combination is $0$ iff
$M^{\intercal}c = 0$ iff $c = 0$. ∎ (So the applicability premise "$M$ is
invertible over $\mathbb{F}_2$" — GL($m$,$2$)-ness — is exactly what makes
the output display register; a singular M has no derivation.)

**Semantic identity.** The spans are unchanged in both sectors and $Q$ is
unchanged, so every property computed from the spans and $Q$ alone is
carried **exactly**: $n'=n$, $k'=k$, $d_\sigma' = d_\sigma$ for both sectors,
$d'=d$, with the $+\infty$ convention respected. Supplied lower-bound
endpoints and witnesses remain valid *for the same spans*: the consumer
carries them unchanged (no revalidation needed — the validated fact is
unchanged), though a revalidation must also pass, trivially. Display-relative
properties — $w$, the Tanner connectivity of the displayed rows, and the
interaction radius relative to a layout — are **not** span facts: they change
and are recomputed exactly over the child display.

**Support shape.** The columns of $M$ are ordered by ascending identifier
rank of the sector\u2019s displayed rows; the consumer sorts the displayed rows by
identifier rank before applying $M$, so the result does not depend on storage
order. Each new support is a binary sum of old supports; it is recorded
sorted (the display contract; the consumer sorts — no order claim is made by
the sort). Fresh identifiers come from the canonical mint over
$\mathsf{used}$; the replaced rows are retired into $\mathsf{used}\setminus\mathsf{live}$;
`used` strictly grows
by the minted identifiers.

**`OBL-REBASE-GENERATION` — discharge.**

- *Conjunct 1* is proved at §4.18 (the `C-DELETE-CHECK`/`C-ADD-CHECK`
 loop generates $\mathrm{GL}(m,2)$ of a fixed row space, up to canonical
 identifier allocation and `used`-set growth, classical citation recorded
 there).
- *Conjunct 2* became stateable on 2026-10-23, when the Gate 6 decision
 admitted `P-REBASE` as a conditional cell and the §2 transition fixed its
 transformation set. With the transition defined as the
 $\mathrm{GL}(m,2)$ action on the display of each sector — the output rows
 are $V_\tau M$ for $M \in \mathrm{GL}(m,2)$, exactly — the transformation
 set of the move is **by definition** the basis-change group
 $\mathrm{GL}(m,2)$ per sector, up to row-identifier conventions (the child
 rows carry mint identifiers, so the identification is modulo the
 identifier-visibility reading, not an identity of labeled rows). Reading
 the two conjuncts together: the loop (§4.16/§4.18) and the admitted
 `rebase` command have the same transformation set,
 $\mathrm{GL}(m,2)$ per sector, modulo mint conventions. The conjunction is
 the obligation's stated conclusion. ∎

**Not claimed.** The obligation's discharge is a set identification modulo
minting, not any claim that sequences of core moves *can be shortcut* by one
`rebase` command with identical labeled states — the two procedures emit
different identifiers on distinct paths (their outputs are not $\equiv$), and
factorization of a *semantically labeled* derivation is what
`OBL-DERIVED-TERM-FACTORIZATION` rules for, satisfied by nothing here: no
`rebase`-vs-loop equivalence at the labeled-state level is claimed or implied.
Support-sensitive predicates stay `not yet defined` (future-$\Pi$); the
display-relative recomputations above are not support-sensitive-Pi claims.

## 4.27 — `E-LOCAL-HADAMARD`: the sector exchange and the split-subset instance

 Evidence, not a
machine-checked proof. The distance exchange of part (a) is machine-checked for
the exact sector distance (`exactDistance_swapState`,
`lean/CodeCalculus/Gate6Soundness.lean`). For part (b), the relations the
ledger uses are machine-checked for the exact sector distance
(`lean/CodeCalculus/SplitHadamard.lean`): $d'=d$
(`exactDistance_split_min`) and $d_\sigma'\ge d$ (`exactDistance_split_ge`),
combined as `exactDist_splitHadamardState`. The proof follows the argument
below: a logical restricts to $T$ or to $Q\setminus T$. It depends only on
`propext` and `Quot.sound`. The closed forms of the sector distances through
the factor codes $C_T$ and $C_{Q\setminus T}$ are hand-derived only: the
factor codes are not defined in Lean. They are checked against the exhaustive
oracle on random split codes (`machine/test_split_hadamard.py`).

### (a) $T=Q$: the sector exchange

**Set-up.** The registered output swaps the sector of every displayed row:
$X' $-display $=$ old $Z$-display, $Z'$-display $=$ old $X$-display;
supports, ids, `used`, $Q$ unchanged.

**Ambient membership (W22).** Supports, identifiers, `used`, and $Q$ are
unchanged by the sector exchange, so every displayed row remains a subset of
$Q$; the ambient space $\mathbb{F}_2^Q$ is unchanged. No row leaves it.

**Output I1.** Orthogonality of the two sectors is the condition "every
$X$-$Z$ support-pair intersects evenly", which is *symmetric under the
exchange of the two row spaces*: $\{x\perp z\ \\ x\in X\text{-span},z\in
Z\text{-span}\}$ re-read with the sectors swapped is the same set of parity
facts. The parent satisfies it (I1), so the child does. ∎

**Output I2.** Same-sector independence is sector-blind for the same reason:
the family of row masks is unchanged setwise; only its sector labels moved.
Independence was checked inside the family, so it holds inside the swapped
labels. ∎

**Ranks and $k$.** Rank counts are label-blind: $\mathrm{rank}(X') =
\mathrm{rank}(\text{old } Z\text{-display})$, and I2 makes each count equal
its display size; so rank$_{X'}=$ rank$_{Z\text{ (old)}}$, rank$_{Z'} =$
rank$_{X\text{ (old)}}$, $k' = n - \text{both} = k$. $n'=n$. $w' = w$ (a
row's support size is sector-blind). ∎

**Distances.** By definition (spec: `CLAIMS.md` §6) $d_\sigma(C)$ reads the
$Z$-orthogonal-complement-minus-$X$-span minimum (for $\sigma = X$). Under
the exchange: $d_X(C') = \min \mathrm{wt}(Z'^{\perp}\setminus X') =
\min\mathrm{wt}(X^{\perp}\setminus Z) = d_Z(C)$ (the $+\infty$ convention
respected: an empty sector stays empty after the exchange), and
symmetrically $d_Z(C')=d_X(C)$. $d'=\min(d_X',d_Z')=\min(d_X,d_Z)=d$. ∎

**Ledger transport (mechanical).** The consumer swaps the two sector intervals
— both endpoints — and swaps each witness's side, *then revalidates against
the child* (an old sector-$\sigma$ witness of support $s$: in the child it is
checked as a sector-$\bar\sigma$ witness; the check commutation side and the
span side are the old opposite/old same sectors, so every parent-valid
witness revalidates; the revalidation is recorded, not assumed). The full
interval keeps both endpoints.

### (b) $\varnothing\subsetneq T\subsetneq Q$: the split-subset instance

**Set-up.** Write $R=Q\setminus T$. For a sector space $V\in\{X,Z\}$, write
$V_T=\{v\in V:\mathsf{supp}(v)\subseteq T\}$ and
$V_R=\{v\in V:\mathsf{supp}(v)\subseteq R\}$, and $\pi_T,\pi_R$ for restriction
to $T$ and $R$. The update is the one in the §2 card.

**Lemma (splitting).** Under the guard, $X=X_T\oplus X_R$ with
$\pi_T(X)=X_T$ and $\pi_R(X)=X_R$, and likewise for $Z$. *Proof.* Every
$v\in X$ is a sum of displayed $X$-rows, and $\pi_T$ is linear, so the guard
gives $\pi_T(v)\in X$. Then $\pi_R(v)=v+\pi_T(v)\in X$. Hence
$\pi_T(X)\subseteq X_T$, and $X_T\subseteq\pi_T(X)$ because $\pi_T$ fixes
$X_T$; the same holds for $R$. The sum is direct because $T$ and $R$ are
disjoint, and $v=\pi_T(v)+\pi_R(v)$. ∎

**Output spans.** The rows offered to output sector $X$ are the outer
$X$-rows and the outer pieces of mixed $X$-rows, which together are the
nonzero $\pi_R$-images of the displayed $X$-rows. They also include the inner
$Z$-rows and the inner pieces of mixed $Z$-rows, which together are the
nonzero $\pi_T$-images of the displayed $Z$-rows. By the lemma these span
$X_R\oplus Z_T$. The selection keeps an offered row exactly when it is
outside the span of the rows kept so far. The seed rows are independent: they
are a subfamily of the independent $X$-display on $R$ and of the independent
$Z$-display on $T$, with disjoint supports. So the kept rows form a basis of
the offered span:
$$
X' = X_R\oplus Z_T,\qquad Z' = Z_R\oplus X_T .
$$

**Ambient membership (W22).** Every output support is a subset of a parent
support, so it lies in $Q'=Q$. Restricting a strictly increasing support
keeps it strictly increasing.

**Output I1.** $X_R\perp Z_R$ and $Z_T\perp X_T$ hold inside $X\perp Z$.
$X_R\perp X_T$ and $Z_T\perp Z_R$ hold because their supports are disjoint. ∎

**Output I2.** Each sector's kept rows are independent by the selection rule,
as shown above. ∎

**Identifiers (I3–I5) and $\equiv$-input invariance.** An inherited identifier
names at most one output row, because only a row's first kept piece inherits
it. Minted identifiers are fresh and pairwise distinct by the canonical mint.
Every live identifier is in $\mathsf{used}'\supseteq\mathsf{used}$. Because
live identifiers are pairwise distinct (I3), sorting the displayed rows by the
fixed identifier enumeration produces a unique row sequence from the unordered
row set, used both to seed the inner and outer rows and for the pass over mixed
rows; the guard depends only on the two sector spans and the canonical mint
depends only on the set $\mathsf{used}$. Hence two $\equiv$-equal parent states
evaluate to $\equiv$-equal child states (mechanized in `SplitHadamard.lean` as
`splitHadamardState_equiv`). ∎

**Ranks and $k$.** $\mathrm{rank}\,X'+\mathrm{rank}\,Z'
=\dim X_R+\dim Z_T+\dim Z_R+\dim X_T=\dim X+\dim Z$, so $k'=k$, and $n'=n$.
The display-relative weight satisfies $w'\le w$, because every output support
is a subset of a parent support. ∎

**Distances: the $T$-split decomposition.** Let $C_T=(T,X_T,Z_T)$ and
$C_R=(R,X_R,Z_R)$. Both are CSS codes, since $X_T\perp Z_T$ and
$X_R\perp Z_R$ hold inside $X\perp Z$. Write $d_\sigma(\cdot)$ with the
$+\infty$ convention for a sector without logicals, and min over $+\infty$
values as usual.

*Claim:* $d_X(C)=\min(d_X(C_T),d_X(C_R))$, and symmetrically for $Z$.
*Proof.* Because $Z=Z_T\oplus Z_R$ on disjoint supports, $u\perp Z$ iff
$\pi_T u\perp Z_T$ and $\pi_R u\perp Z_R$. For $(\le)$: a minimum $X$-logical
of $C_T$ is supported on $T$, lies in $Z^\perp$, and is outside $X$ (it would
otherwise lie in $X_T$). So it is an $X$-logical of $C$ of the same weight;
likewise for $C_R$. For $(\ge)$: if $u\in Z^\perp\setminus X$, then
$X=X_T\oplus X_R$ forces $\pi_T u\notin X_T$ or $\pi_R u\notin X_R$. That
piece is an $X$-logical of its factor of weight at most $\mathrm{wt}(u)$. ∎

The child's row spaces split along $T$ by construction. Its factor on $T$ is
$C_T$ with its sectors exchanged, and its factor on $R$ is $C_R$. Applying the
claim to the child:
$$
d_X(C')=\min(d_Z(C_T),\,d_X(C_R)),\qquad d_Z(C')=\min(d_X(C_T),\,d_Z(C_R)),
$$
and $d'=\min$ of the four factor distances $=d$. In particular
$d_X(C')\ge d$ and $d_Z(C')\ge d$. ∎ At $T=Q$, $C_R$ has an empty namespace
and no logicals, and this reduces to part (a).

**Ledger transport (mechanical).** The parent ledger carries no factor
distances, so the consumer does the following:

- It carries the full interval with both endpoints ($d'=d$).
- It sets both sector lower endpoints to the parent's lower bound on $d$: the
  larger of the full lower endpoint and the smaller sector lower endpoint.
  This is sound because $d_\sigma'\ge d$.
- It resets both sector upper endpoints to $+\infty$.
- A parent witness supported inside $T$ changes side. It is still a logical
  of the child: a parent $X$-logical $u$ on $T$ lies in $Z_T^{\perp}$ and
  outside $X_T$, which makes it a $Z$-logical of $C'$.
- A witness disjoint from $T$ keeps its side.
- A mixed witness is dropped, since $H_T$ maps it to a mixed operator.
- Surviving witnesses are revalidated against the child. The revalidation is
  recorded, not assumed.

In Lean, `propagateGate6` takes `splitLedger`. It carries the full interval
and sets both sector intervals to the full lower endpoint with no upper
endpoint. This is sound for the exact distance (`splitLedger_sound` with
`exactDist_splitHadamardState`), and it is at most as tight as the consumer's
floor, which also reads the sector lower endpoints. The Lean ledger carries no
witnesses.

**Involution.** Applying $\mathrm{hadamard}_T$ twice restores both row spaces
($X''=X_R\oplus X_T=X$). The labeled state is restored, and so $\equiv$ holds,
when the display has no mixed row. Otherwise the identifiers can differ: the
partial inverse holds up to presentation.

**Not claimed.**

- No sector-distance exchange holds for $\varnothing\subsetneq T\subsetneq Q$.
  Take two $Z$-repetition blocks on $\{0,1,2\}$ and $\{3,4,5\}$, with
  $d_X=3$ and $d_Z=1$. With $T=\{0,1,2\}$, $d_X'=d_Z'=1$, not the exchanged
  pair $(1,3)$.
- Without the guard there is no derivation; no CSS image is claimed.
- No Lean proof of the factor-code closed forms of the sector distances; see
  the opening paragraph.
- The move is not a presentation identity: the group changes.

## 4.28 — `E-PEEL`: applicability well-formedness and the exact rank bookkeeping

 Evidence, not a
machine-checked proof.

**Set-up.** $q \in Q$, $r$ displayed of sector $\tau$ with
$q \in \mathsf{supp}(r)$, and $r$ is the **unique** displayed $\tau$-row
containing $q$. The output is $Q' = Q \setminus\{q\}$; $r$'s row removed
(retired; identifier stays in `used`); every surviving opposite-sector row
keeps its identifier and sector and drops $q$ from its support; selected-sector
rows (all $q$-free by uniqueness) are untouched.

**Ambient membership (W22).** The output namespace is $Q'=Q\setminus\{q\}$.
Surviving selected-sector rows are $q$-free (uniqueness of $r$), so their
supports lie in $Q'$; every surviving opposite-sector row has $q$ removed from
its support; the removed row $r$ is retired. No row leaves
$\mathbb{F}_2^{Q'}$. A constructed row that did would be malformed at the
encoding.

**I2 of the opposite sector is automatic — the injectivity argument.** Let
$\mathcal{R}_q:\mathbb{F}_2^Q\to\mathbb{F}_2^{Q'}$ be the coordinate
restriction and $\sigma$ the opposite sector. First, no surviving
$\sigma$-row has support exactly $\{q\}$: I1 of the parent (vs $r$, which
contains $q$) gives $|s\cap r|$ even for every displayed $\sigma$-row $s$, so
a row $s$ with $\mathsf{supp}(s)=\{q\}$ would meet $r$ exactly in
$q$ — an odd overlap — and is excluded on the parent side. Second, every
displayed $\sigma$-row is $r$-even, so $\sigma$'s display — and with it, by
D-3 reading (A), its entire row space $\sigma$-span — lies inside the
**$r$-even hyperplane**
$\{v: v\cap r \text{ even}\}\subseteq\mathbb{F}_2^Q$. Every vector of that
hyperplane meets $r$ evenly; in particular it cannot be $e_q$
($\{q\}\subseteq r$, so $e_q\cap r = 1$, odd). Hence
$\ker\mathcal{R}_q\cap\sigma\text{-span} =
\{v\in\sigma\text{-span}: \mathrm{supp}(v) \subseteq \{q\}\} = \{0\}$:
$\mathcal{R}_q$ is **injective on the $\sigma$-span**. Consequences:
(i) $\dim\sigma' = \dim\sigma$ exactly (the restricted span's dimension is
carried); (ii) the restricted display is independent (a vanishing combination
of restricted rows is the restriction of a vanishing combination of the
display rows, which I2 forbids); (iii) no restricted row is the zero vector
(a zero restriction would put the row's support inside $\{q\}$, excluded
above). The child's opposite-sector display registers under I2 on its own. ∎

*(History, kept per `AGENTS.md`: an earlier draft of this derivation described
a pair of opposite-sector rows differing exactly at $q$ as a possible I2
failure. Such a pair cannot occur under a well-formed parent: their sum would
be $e_q$, and (i)–(iii) exclude $e_q$ from the $\sigma$-span. The earlier
"boundary regime" alternative for $k'$ under this entry is withdrawn with the
same stroke.)*

**I1 is automatic.** A restricted pair-overlap's parity is the pair's
overlap parity minus its shared-$q$ contribution. A shared-$q$ contribution
needs a surviving row of *each* sector containing $q$. Surviving
selected-sector rows are $q$-free (uniqueness of $r$), so the term vanishes
for every pair; restricted parity $=$ parent parity; the parent satisfies
I1. ∎

**Selected-sector I2 is automatic.** Its display is unchanged, and a
sub-display of an independent display is independent. ∎

**Ranks.** $\dim\tau' = m_\tau - 1$ exactly: the deleted $r$ is displayed and
independent of its peers (I2), and the surviving $\tau$-display's span — all
its rows $q$-free, so $\mathcal{R}_q$ acts on them as the identity — is
simply that sub-span. $\dim\sigma' = \dim\sigma$ exactly (the injectivity
argument). So
$$k' = (n-1) - (\dim\tau - 1) - \dim\sigma = k,$$
exactly: the peel neither creates nor destroys logical dimension, and the
namespace removal is fully accounted for by the removed row's sector. ∎

**Distances: the two sector directions, and the refusal by design
(corrected 2026-10-29).** Write $S_\tau$ and $S_\sigma$ for the
parent's sector row spaces and $S'_\tau$ and $S'_\sigma$ for the child's,
with $\sigma$ the opposite sector as above. The peel is the $m=1$ instance of
the graft update of §2 without the graft's coverage and opposite-sector
guards, and §4.13's two sector arguments go through for it unchanged, using
only the uniqueness of $r$. (When $k=0$ both sides have no logicals and both
distances are $+\infty$; since $k'=k$, the child has logicals exactly when
the parent does, and the two inequalities below are about nonempty minima.)

- *Selected sector: $d_\tau(C')\ge d_\tau(C)$.* Let $v'$ be a child
 $\tau$-logical, so $v'\in (S'_\sigma)^\perp\setminus S'_\tau$, and let $v$
 be $v'$ padded with $0$ at $q$. Each parent $\sigma$-row agrees with its
 restriction off $q$, and $v_q=0$, so $v\perp S_\sigma$. If $v\in S_\tau$,
 write $v=c\,r+\sum_u c_u u$ over the $q$-free $\tau$-rows $u$; coordinate
 $q$ forces $c=0$, so $v'=\sum_u c_u u\in S'_\tau$, a contradiction. Hence
 $v$ is a parent $\tau$-logical of the same weight as $v'$.
- *Opposite sector: $d_\sigma(C')\le d_\sigma(C)$.* Let $u$ be a parent
 $\sigma$-logical, so $u\in S_\tau^\perp\setminus S_\sigma$, and let
 $u'=\mathcal{R}_q u$. The child's $\tau$-rows are the $q$-free parent
 $\tau$-rows, so $u'\perp S'_\tau$. If $u'\in S'_\sigma$, lift the
 combination to $Q$: $\tilde u=u+\sum_s c_s s$ over parent $\sigma$-rows
 $s$ has support inside $\{q\}$, lies in $S_\tau^\perp$ (I1), and is
 nonzero because $u\notin S_\sigma$, so $\tilde u=e_q$; but $e_q\cdot r=1$,
 contradicting $\tilde u\perp r$. Hence $u'$ is a child $\sigma$-logical of
 weight at most $\mathrm{wt}(u)$.

The restriction can collapse a parent $\tau$-logical supported on $\{q\}$
alone to the zero vector (then $d_\tau(C)=1$), and a child $\sigma$-logical
can be lighter than every parent $\sigma$-logical; both are consistent with
the inequalities. The full distance $d'=\min(d_X',d_Z')$ is bounded in
neither direction. Witness (three qubits): $Q=\{0,1,2\}$ with $X$ display
$\{0,1\}$ and $Z$ display $\{0,1,2\}$; peeling $q=2$ in sector $Z$ takes
$(d_X,d_Z)$ from $(2,1)$ to $(1,2)$, with the full distance $1$ before and
after. Before 2026-10-29 this section read that witness as refuting every
carried endpoint; it refutes the exact carry and the full-distance bounds
only.

The admission was ratified 2026-11-06: the selected sector's
lower endpoint carries ($d_\tau'\ge d_\tau$) and the opposite sector's
upper endpoint carries ($d_{\bar\tau}'\le d_{\bar\tau}$); the full distance's
upper endpoint carries the opposite sector's upper bound, since
$d'=\min(d_X',d_Z')\le d_{\bar\tau}'\le d_{\bar\tau}$, tightened by
child-valid witnesses. The comparison $d'\;\mathrm{vs.}\;d$ is bounded in
neither direction (the witness above). The pre-admission refusal (everything
resets) remains available as the opt-out mode `reset` in
`machine/priced_calculus.py`.

**The two sector relations are exact (added 2026-11-10).** The
two maps in the inequalities above are bijections, and reading them as such
gives each sector's child distance exactly, in terms of the parent's logicals
and the peeled qubit. Write $L_\tau(C)$ for the parent's $\tau$-logicals and
$L_\sigma(C)$ for its $\sigma$-logicals, and recall that $r$ is the unique
displayed $\tau$-row containing $q$.

- *Selected sector.* Padding a child $\tau$-logical with $0$ at $q$ gives a
 parent $\tau$-logical avoiding $q$ (shown above), and restricting a parent
 $\tau$-logical $v$ with $v_q=0$ gives a child $\tau$-logical: $v\perp
 S_\sigma$ implies $v|_{Q'}\perp S'_\sigma$ because the child's $\sigma$-rows
 are the parent's restricted at $q$ and $v_q=0$, and $v|_{Q'}\in S'_\tau$
 would put $v\in S_\tau$ since the surviving $\tau$-rows are $q$-free. The
 two maps are inverse and preserve weight, so the child's $\tau$-logicals are
 the $q$-free parent $\tau$-logicals, and
 $$d_\tau(C')=w_{\mathrm{avoid},\tau}(q):=\min\{|v|:v\in L_\tau(C),\ v_q=0\},$$
 the **avoidance minimum**. It is finite whenever $k\ge 1$ ($v+r$ avoids
 $q$ for any parent $\tau$-logical $v$ through $q$), it is at least $d_\tau$,
 and it equals $d_\tau$ exactly when some minimum-weight parent
 $\tau$-logical avoids $q$.
- *Opposite sector.* Restriction takes a parent $\sigma$-logical $u$ to a
 child $\sigma$-logical of weight $|u|-u_q$ (shown above). Conversely a
 child $\sigma$-logical $y$ lifts to the parent $\sigma$-logical
 $\tilde y$ with $\tilde y_q=\langle y,r|_{Q'}\rangle$: the lift is
 orthogonal to $r$ by construction and to the $q$-free $\tau$-rows because
 $y$ is, and $\tilde y\in S_\sigma$ would put $y\in S'_\sigma$. The two
 maps are inverse, so
 $$d_\sigma(C')=\min\{|u|-u_q:u\in L_\sigma(C)\}=\min\bigl(d_\sigma,\ w_{\mathrm{expose},\sigma}(q)\bigr),$$
 with $w_{\mathrm{expose},\sigma}(q)=\min\{|u|-1:u\in L_\sigma(C),\ u_q=1\}$
 ($+\infty$ if none), the **exposure price** of
 [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2c bound to the peel. This is
 the graft's non-spliced relation of §4.13 at $m=1$, as the opening of this
 paragraph already says the peel is, and its corollary is unpriced:
 $$d_\sigma-1\le d_\sigma(C')\le d_\sigma,$$
 with $d_\sigma(C')=d_\sigma-1$ exactly when some minimum-weight parent
 $\sigma$-logical contains $q$.

On the witness above ($Q=\{0,1,2\}$, $X$ display $\{0,1\}$, $Z$ display
$\{0,1,2\}$, peel $q=2$ in sector $Z$): the parent $Z$-logicals are $\{2\}$
and $\{0,1\}$, so $w_{\mathrm{avoid},Z}(2)=2$; the parent $X$-logicals are
$\{0,2\}$ and $\{1,2\}$, both through $q$, so $w_{\mathrm{expose},X}(2)=1$
and $d_X(C')=\min(2,1)=1$. Both agree with the direct computation $(1,2)$.

When $e_q$ lies in the span of the displayed $\tau$-rows, the avoidance
minimum equals $d_\tau$ and the exposure price is $+\infty$, so both
relations are equalities and the full distance carries (§4.61).

The two relations give the **sector-aware price cells** of
[`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2a, each conditional on its
consumer-supplied minimum: the avoidance minimum pins the selected sector to
$[w_{\mathrm{avoid},\tau},w_{\mathrm{avoid},\tau}]$, and the exposure price
moves the opposite sector's interval $[L_\sigma,U_\sigma]$ to
$[\min(L_\sigma,p),\min(U_\sigma,p)]$ exactly as the graft price does. They
also sharpen the unpriced transport: the opposite sector's lower endpoint
carries as $L_\sigma-1$ (floored at $0$), and the full distance, which is
$\min(d_\tau',d_\sigma')$, takes both endpoints as the minima of the two
sector intervals, so $d'\ge\min(L_\tau,L_\sigma-1)\ge d-1$ while the
comparison with $d$ itself stays unbounded in both directions. Soundness of
the transformer is derived in §4.32; the priced cells and the unpriced
sharpening are mechanized in `lean/CodeCalculus/Gate6Soundness.lean`
(`peelLedger`, `peel_transformer_sound`) conditional on the three relations
above as hypotheses, and the three relations are machine-checked for the
exact sector distance in `lean/CodeCalculus/ExactPeel.lean`
(`exactDist_peel_relations`, 2026-11-11), by the padding,
restriction, and parity-lift maps of the two sector arguments above; the
instance with no distance hypothesis is `peel_transformer_sound_exact`.
The relations are checked on random peels against the exhaustive oracle by
the priced-conformance harness (`machine/experiments/priced_conformance_harness.py`,
unpriced and priced, with the prices computed by the oracle as a consumer's
would be by its own enumeration) and on worked states in
`machine/test_peel_prices.py`; these are empirical aids that falsify nothing
here and prove nothing.

The regression fixture for the collapse of a parent logical supported on the
removed qubit alone is in `machine/test_priced_calculus.py` (the `E-PUNCTURE`
unnamed-qubit case). The priced puncture cell (§4.29, *Hole-price cell*,
2026-11-28) has tests in `machine/test_puncture_hole_price.py` and no
conformance fixture.

## 4.29 — `E-PUNCTURE`: applicability well-formedness under the check-puncturing update

 Evidence, not a
machine-checked proof.

**Set-up.** $q \in Q$; the output deletes $q$ and every displayed row of
either sector whose support contains $q$. Surviving rows (both sectors) are
$q$-free.

**Ambient membership (W22).** The output namespace is $Q'=Q\setminus\{q\}$.
Every surviving row of either sector is $q$-free by construction (only rows
containing $q$ were deleted), so its support lies in $Q'$. No row leaves
$\mathbb{F}_2^{Q'}$.

**I1 is automatic.** Both sectors of every surviving pair are $q$-free, so
the restricted overlap is the parent's overlap minus its shared-$q$
contribution — which is $0$ because no surviving row contains $q$. Restricted
parity $=$ parent parity; the parent satisfies I1. ∎

**Each sector's I2 is automatic.** Surviving rows of a sector form a subset
of the parent's display of that sector, all $q$-free. I2's span test is
ambient-independent (each participant's mask is unchanged by restriction —
they are the same vectors): a combination over the survivors vanishing
over $\mathbb{F}_2^{Q'}$ vanishes over the parent ambient too, contradicting
I2 of the parent. ∎ (Its corollary: a row whose support became empty cannot
survive — only rows *containing* $q$ were deleted, so a survivor's support is
a nonempty subset of $Q'$.)

**Structural effects.** $n' = n - 1$ exactly. Let $t_X$ and $t_Z$ be the
numbers of deleted displayed rows in sectors $X$ and $Z$. Under I2 the
display is a basis of its span, so removing the $t_\tau$ rows that contain
$q$ lowers that sector's rank by exactly $t_\tau$; hence
$k' = k - 1 + t_X + t_Z$ exactly. (Not fixed by $n$ alone, but fixed by
the display.)

**Distances — the same honest refusal.** No surviving row of either sector
contains $q$, and the coordinate restriction has no universal direction:
puncturing the *unnamed* free qubit $2$ of $Q=\{0,1,2\}$ with the single
$Z$ display $\{0,1\}$ raises the $X$ distance from $1$ to $2$ (the deleted
qubit's own free direction **was** the parent's lightest `X` logical, and its
restriction collapses to the zero vector). That instance is a special case,
not a universal refutation: it shows that for that qubit the $X$-sector
distance can rise, while other deletions may leave a sector's distance
unchanged or move it in either direction, depending on the deleted qubit and
the induced stabilizer update. Hence no single `≤`- or `≥`-claim holds for all
punctures, and no carried endpoint is derivable for either sector or the full
distance. Beyond this absence of a universal rule nothing licenses a rule:
exact post-puncture values are deliberately underivable in this scope, the
consumer's ledger rule is a full reset with child-valid witnesses only
(`JUDGMENT_LAYER.md` §2b). No unpriced distance rule is admitted. Since
2026-11-28 one conditional cell takes supplied minima (*Hole-price cell*
below). The geometric hole-punch price stays blocked on the D2 lower-bound
question, and no cell reads a patch geometry. The regression fixture for the
unnamed-qubit increase is in `machine/test_priced_calculus.py`.

**The reduction, recorded (2026-11-10).** The disposition of
2026-11-10 asked either for sector-aware price cells or for the reduction
that keeps the refusal honest; for the puncture it is the reduction. A
puncture at $q$ is the composite of two moves the calculus already has:
first the deletion of every displayed row containing $q$, in either sector
(a `C-DELETE-CHECK` sequence, $t_X+t_Z$ steps, after which $q$ is touched by
no row and is a free qubit of the intermediate code $C_q$), and then the
removal of that free qubit, which is the projection onto the other factor of
the direct sum $C_q=C'\oplus(\text{free }q)$. The second step is the step
that makes the price a hole price: the free qubit contributes the weight-one
logicals $e_q$ in both sectors, so $d(C_q)=1$ whatever the parent was, and
removing it leaves, in each sector,
$$d_\sigma(C')=\min\{|v|:v\in L_\sigma(C_q),\ v_q=0\}=w_{\mathrm{avoid},\sigma}^{C_q}(q),$$
the avoidance minimum of the intermediate code at $q$. Since
$L_\sigma(C_q)\supseteq L_\sigma(C)$ (deleting rows only exposes
operators), this is $\min\bigl(w_{\mathrm{avoid},\sigma}(q),\
w_{\mathrm{hole},\sigma}(q)\bigr)$, where $w_{\mathrm{avoid},\sigma}(q)$ is
the parent's avoidance minimum of §4.28 and $w_{\mathrm{hole},\sigma}(q)$ is
the least weight of a $q$-free operator that the deleted rows expose (one
that commutes with the surviving rows of the opposite sector but not with
some deleted one, or that lies in the parent's $\sigma$-span but not in the
survivors'). The first term bounds the child from above once supplied; the
second term is the hole price, and it has no unpriced bound in either
direction: the unnamed-qubit instance above raises $d_X$ from $1$ to $2$,
and on $Q=\{0,1,2\}$ with the $Z$ display $\{0,1\},\{1,2\}$ and no $X$ row,
puncturing $q=2$ deletes the row $\{1,2\}$ and lowers $d_X$ from $3$ (the
only parent $X$-logical is $\{0,1,2\}$) to $2$ (the child $X$-logical
$\{0,1\}$). Both directions therefore occur, no unpriced endpoint carries,
and the reset of `JUDGMENT_LAYER.md` §2b stands. A conditional price cell
of the deletion shape, $d_\sigma(C')$ exact under supplied
$w_{\mathrm{avoid},\sigma}$ and $w_{\mathrm{hole},\sigma}$, is what the
reduction licenses. It was not admitted on 2026-11-10, when the only source
considered for the hole price was a structural lower bound, the D2 question.
The reduction is checked on the two instances above and on a third by
`machine/test_peel_prices.py` (an empirical aid, not a proof).

**Hole-price cell (2026-11-28).** Dated hand derivation. Write
$L_\sigma(C)$ for the set of $\sigma$-logicals of a state $C$: the vectors on
$Q(C)$ that commute with every displayed row of the opposite sector and are
not in the span of the displayed $\sigma$-rows. Let $C_q$ be the parent $C$
with every displayed row through $q$ deleted, and $C'$ the child of the
puncture. Put
$$
    A_\sigma = \{v \in L_\sigma(C) : v_q = 0\}
$$
and
$$
    H_\sigma = \{v \in L_\sigma(C_q) \setminus L_\sigma(C) : v_q = 0\}.
$$
The avoidance minimum $w_{\mathrm{avoid},\sigma}(q)$ is the least weight in
$A_\sigma$ and the hole price $w_{\mathrm{hole},\sigma}(q)$ the least weight
in $H_\sigma$, each $+\infty$ when its set is empty.

*Claim.* $d_\sigma(C') = \min(w_{\mathrm{avoid},\sigma}(q),
w_{\mathrm{hole},\sigma}(q))$, with $+\infty$ read as "no $\sigma$-logical".

*Derivation.* No row of $C_q$ contains $q$, and the rows of $C'$ are those of
$C_q$ on the namespace without $q$. So a vector $v$ with $v_q = 0$ is in
$L_\sigma(C_q)$ exactly when its restriction is in $L_\sigma(C')$, and
$d_\sigma(C')$ is the least weight of a $q$-free element of $L_\sigma(C_q)$.
Deleting rows shrinks the span of the $\sigma$-rows and removes
opposite-sector constraints, so $L_\sigma(C) \subseteq L_\sigma(C_q)$. The
$q$-free elements of $L_\sigma(C_q)$ are therefore the disjoint union of
$A_\sigma$ and $H_\sigma$, and the least weight over a union is the minimum
of the two least weights. $\square$

*Consumer rules.* Let $L$ be the parent's carried lower endpoint for sector
$\sigma$, so $L \le d_\sigma(C)$, with $L = +\infty$ when the parent has no
$\sigma$-logical.

- $A_\sigma \subseteq L_\sigma(C)$, so
  $w_{\mathrm{avoid},\sigma}(q) \ge d_\sigma(C) \ge L$. A supplied avoidance
  minimum below $L$ contradicts a sound carry and is refused.
- With both minima supplied, the interval is the point
  $\min(w_{\mathrm{avoid},\sigma}, w_{\mathrm{hole},\sigma})$.
- With the hole price alone,
  $\min(L, w_{\mathrm{hole},\sigma}) \le d_\sigma(C') \le
  w_{\mathrm{hole},\sigma}$, by the first bullet.
- With the avoidance minimum alone, $d_\sigma(C') \le
  w_{\mathrm{avoid},\sigma}$, and the lower endpoint stays $0$.
- When $k' = 0$ the child has no logical in either sector, so both sets are
  empty in both sectors and a finite supplied value is refused.
- When $k' > 0$ the child has a logical in each sector, so each sector
  distance is finite. Supplied values that give a sector the lower endpoint
  $+\infty$ are refused.
- The full distance is the minimum of the two sector distances, so its
  endpoints are the minima of the sector endpoints, with the reset
  $[0, +\infty)$ for an unpriced sector.

Each bullet is sound under the hypothesis that the supplied values are the
minima. The consumer checks their shape and never computes them. The cell
moves no state, so well-formedness, determinism, and the structural rows of
`E-PUNCTURE` are untouched. `machine/test_puncture_hole_price.py` compares
the claim and each rule with an exhaustive oracle on 400 random states of at
most five qubits. That is an empirical aid and proves nothing.

The cell does not use the D2 lower bound and does not accept it. The
four-term expression of `JUDGMENT_LAYER.md` §2f bounds a quantity of a
punched surface-code patch and is not a hole price in the sense above.

## 4.30 — `E-EXTEND`: applicability, canonical mint, and the $k$ formula

 Evidence, not a
machine-checked proof.

**Set-up.** $\Delta \cap Q = \varnothing$; additions typed
$(\tau_i, \mathrm{supp}(u_i))$, $\mathrm{supp}(u_i) \subseteq Q\cup\Delta$,
no repeated entries, sorted. Each $u_i$ is checked at its own list position:
(i) $u_i \notin$ span of the rows displayed so far in sector $\tau_i$
*(computed inside* $\mathbb{F}_2^{Q\cup\Delta}$ — the ambient is the *new*
namespace, the complement reading of `W22`); (ii) $u_i \perp$ every row
displayed so far of the opposite sector; (iii) the addition's support is
nonempty (its mask is nonzero — an empty support is the zero vector, which
lies in every span and fails (i) outright). Each addition mints one
identifier, under the capacity premise of the `C-ADD-CHECK` card.

**Ambient membership (W22).** The ambient grows to $Q\cup\Delta$ *before*
the first addition, and every added support is checked to be a subset of
$Q\cup\Delta$ (the $W22$ reading); surviving and minted rows all have
support in $Q\cup\Delta$. The complement reading of `W22` is stated
explicitly here: complements are taken inside $\mathbb{F}_2^{Q\cup\Delta}$.

**Output I1–I5.** Cumulative: §4.7's $\mathrm{addStab}$ instance —
applied at each addition's step against the intermediate state's display —
gives I1–I5 for each intermediate state. The intermediate states here differ
from the §4.7 case only in that the ambient grew *before* the first addition;
that ambient change carries no well-formedness content of its own (the
$\Delta$-qubits are named by no displayed row yet), so the §4.7 derivation's
steps apply verbatim with $Q\cup\Delta$ in the ambient position. ∎
(Canonical mint (I3): the row identifiers are minted sequentially over
$\mathsf{used}$ as in §4.7's instance; no fresh-name choice.)

**$n$ and $k$.** $n' = n + |\Delta|$ (namespace addition). Each addition is
independent of the cumulative same-sector span by premise (i), so its sector's
rank rises by exactly $1$ per addition: $\text{rank}_\tau' = \text{rank}_\tau + s_\tau$ ($s_\tau$ = number of sector-$\tau$ additions). Then
$$k' = (n+|\Delta|) - (\text{rank}_X + s_X) - (\text{rank}_Z + s_Z) =
k + |\Delta| - s_X - s_Z,$$
exactly. ∎ (The formula is *the child's* $k$, not a separate invariant.)

**Distances.** With $\Delta = \varnothing$ the move is a
$C$-$\mathrm{ADD}$-$\mathrm{CHECK}$ sequence in the ambient the
§4.3 monotonicity is stated over: every sector carries its lower endpoint
(distance cannot decrease under an added check) and rebuilds its upper
endpoint from child-valid witnesses only. The pre-change upper endpoint is
not a sound bound for the child, because adding a check can raise a
distance; the untouched opposite sector's spanning set and namespace are
unchanged but its upper endpoint is likewise stale. With
$\Delta \ne \varnothing$ **no** distance rule is derivable and none is
admitted: the logical vectors range over $\mathbb{F}_2^{Q\cup\Delta}$, and
the parent's $d_\sigma$ (over $\mathbb{F}_2^Q$) neither upper- nor
lower-bounds the child's in general — lower endpoints reset to $0$; upper
endpoints are supplied only by witnesses that revalidate in the child (the
ambiguity the §2.9 record's "no generic $k$ or distance formula" rows
correctly refuse to admit a formula for).

**Distance-loss cell (conditional, 2026-11-26).** With
$\Delta \ne \varnothing$ a consumer may supply, for one or both sectors
$\tau$, a loss $\ell_\tau \in \mathbb{N}$ with an evidence reference,
read as the hypothesis $d'_\tau \ge d_\tau - \ell_\tau$ about the exact
sector distances. The prior-art instance is the appending construction
(`TAXONOMY.md` §2.9). The cell's conclusion is the lower endpoint
$\max(0, L_\tau - \ell_\tau)$, and it is sound under the hypothesis. The
ledger invariant gives $L_\tau \le d_\tau$, so
$d'_\tau \ge d_\tau - \ell_\tau \ge L_\tau - \ell_\tau$, and
$d'_\tau \ge 0$ always. If the child has no $\tau$-logical, then
$d'_\tau = +\infty$ and the bound holds vacuously; a $k' = 0$ child reads
every interval as undefined anyway. For the full distance,
$d' = \min(d'_X, d'_Z) \ge \min$ of the two sector lower endpoints, so an
unpriced sector, with lower endpoint $0$, keeps the full lower endpoint at
$0$. Upper endpoints are untouched: they come only from child-valid
witnesses, as unpriced. A witness below the priced lower endpoint falsifies
the supplied loss, and the transport returns `no derivation` rather than
widening. The cell is refused when $\Delta = \varnothing$, where the lower
endpoints already carry, and when the parent has no $\tau$-logical, which
leaves no $d_\tau$ to lose from. The consumer checks the shape of the input
(a non-negative integer and a nonempty evidence string) and never the truth
of the loss. That is the trusted-input boundary of
`OBL-PRICED-INPUT-SEMANTICS`, and W13 is respected, since every distance
value is derived from a sourced input. Evidence, not machine-checked: the
derivation above, and `machine/test_extend_distance_loss.py` against the
small-$n$ oracle.

**Not claimed.** No support-sensitive predicate or logical-witness field is
read; no boundary-label data enters (the $\Delta$ qubits are unlabeled); the
move does not read or produce an abstract *patch* structure beyond its rows.


## 4.31 (EDITED) — `E-GLUE`: applicability and state update (`OBL-GATE6-CSS-EXTENSIONS`)

 Evidence,
not a machine-checked proof.

**Applicability.** Two presented CSS states $(C_A,\Pi_A)$ and $(C_B,\Pi_B)$
with disjoint qubit namespaces $Q_A \cap Q_B = \varnothing$ and disjoint used
sets $\mathsf{used}_A \cap \mathsf{used}_B = \varnothing$. The seam checks
supplied (by the consumer, through the §2e seam certificate or directly) are
typed $(\tau, \mathrm{supp})$ with $\tau\in\{X,Z\}$, $\mathrm{supp}\subseteq
Q_A\cup Q_B$, nonempty, non-repeating. Each seam check must commute with every
displayed row of the opposite sector (independence) and must not lie in the
span of the displayed rows of its own sector (independence of the seam from the
factor codes).

In addition, the seam checks must be well-formed as a CSS display **jointly
with the factor rows**, not merely among themselves: every X seam check must
commute with every Z row of both factors and every Z seam check (I1), and the
combined set of factor rows plus seam checks of each sector must be
independent in that sector (I2). Equivalently, in the order supplied, each
seam check must commute with all factor rows of the opposite sector and all
previously admitted seam checks of the opposite sector, and must not lie in
the span of the factor rows of its own sector together with the previously
admitted seam checks of its own sector. This joint premise is not implied by
the seam-vs-factor checks above: two seam checks of the same sector can be
independent of each other and of the factor rows individually yet dependent in
combination (e.g. $s_1=f+v$, $s_2=v$ with $f$ a factor row and $v$ outside
its span), and two seam checks of opposite sectors can fail to commute without
any factor row being involved. Pairwise admissibility among the seam checks
alone is insufficient.

**State update.** The child's qubit set is $Q_A\cup Q_B$; its displayed rows
are the factor rows followed by one minted row per admissible seam check,
with identifiers minted canonically over $\mathsf{used}_A\cup\mathsf{used}_B$;
its used set is that union together with the minted seam identifiers, one per
seam check, under the capacity premise of the `C-ADD-CHECK` card.
The seam checks are the only new rows; no factor row
is removed or altered. Well-formedness (I1–I5) is preserved by the same
arguments as `C-DIRECT-SUM` plus the independence premises above (each new row
is independent and commutes with the opposite sector by construction). In the Lean development this update is both the binary state-expression
constructor `StateExpr.glue` (rule `EvalExpr.glue`, `TERM_LANGUAGE.md` §1–§2;
binary-only, no unary command production, decided 2026-11-18) and
the direct sum followed by the seam additions in order, the closed term
`⟨glueCommand seams, directSum (base A) (base B)⟩`
(`lean/CodeCalculus/Gate6Soundness.lean`). The two are proved
equivalent on every pair of well-formed factors, deriving
`EncodingWellFormed (glueState a b seams)` from step-by-step seam
admissibility and `stateK (directSumState a b) = stateK (glueState a b seams) + seams.length`
(`evalExpr_glue_iff_evalTerm_glueCommand`, `wf_glueState_of_eval_glueCommand`,
`stateK_glueState_add_seams` in `lean/CodeCalculus/GlueExtraction.lean`).

**Ambient membership (W22).** The child's qubit set is $Q_A\cup Q_B$.
Factor rows retain their supports in $Q_A$ or $Q_B$ (hence in the union), and
every seam check is typed with $\mathrm{supp}\subseteq Q_A\cup Q_B$ and
rejected otherwise (no-derivation at the term level, malformed at the encoding
for a state carrying such a row). No row leaves $\mathbb{F}_2^{Q_A\cup Q_B}$.

**Distances.** No distance relation is admitted beyond the §2e conditional
cell: the §2f cell's carries-when hypothesis (the seam certificate) is the
only license; the logical-witness field and boundary/edge-label field are
defined as future-$\Pi$ type sketches (`STATE_MODEL.md` §1/§1a). Lower endpoints are sound without a certificate,
by the following repair. First, for the direct sum,
$d(A\oplus B)=\min(d_A,d_B)$ in every sector and for the full distance
(*Direct-sum parameters and distances*, §4). Second, each admitted seam check
is an added CSS check, and *Distance monotonicity under addition* (§4) gives
that adding a check cannot lower a distance; applied per sector, each glued
sector distance is therefore at least $\min(d_A,d_B)$, and the full distance
is at least $\min(d_A,d_B)$. The same argument applies per sector. The
Z-sector equality $d_Z(Q)=\min(d_A,d_B)$ is **not** a theorem of this
section and is not admitted as a rule; it remains the hypothesis of the
`E-GLUE` conditional cell of `JUDGMENT_LAYER.md` §2e/§2f, underwritten for
that cell by the seam certificate's Theorem 4 / claim 7.4
(`composition-distance`). The lower-endpoint half (each glued distance is at
least the minimum of the factor distances) is covered by this section and
§4.31; the equality half is not. The scalar relation $d=\min(d_A,d_B)$ is
likewise **not** admitted (obstruction, `DERIVED_RELATIONS.md`). Upper
endpoints come only from witnesses that revalidate in the child.

**What this does not settle.** The initial 2026-10-27 transition derivation did
not define the logical-witness field (`TAXONOMY.md` §2.10) or settle
composition-distance exactness (Theorem 4 / claim 7.4 of
*composition-distance*); both were subsequently addressed below (2026-11-11; `STATE_MODEL.md` §1/§1a). Sound admission for
`E-GLUE` is discharged under the stated hypotheses (§4.32). ∎

**Instance-wise equality through a surviving witness (added 2026-11-10).** The equality half of the §2e cell can be read per instance
from what this section already has, with no certificate. Let the factor
$C_A$ attain the minimum, so that $d_Z(C_A)=\min(d_Z(C_A),d_Z(C_B))$, and
let $u$ be a $Z$ witness of $C_A$ of weight $d_Z(C_A)$ in the sense of
[`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2c: a support that commutes with
every $X$ row of $C_A$ and lies outside its $Z$ span. Whether $u$ is still a
$Z$ logical of the glued state $C$ is decided by finite-field linear algebra
in $C$: it must commute with every $X$ seam check, and the $Z$ seam rows must
not have pulled it into the glued $Z$ span. When it is, the witness semantics
of §2c give $d_Z(C)\le|u|=\min(d_Z(C_A),d_Z(C_B))$, and with the lower bound
of the repair above, $d_Z(C)=\min(d_Z(C_A),d_Z(C_B))$ for that instance.
Nothing beyond §2c and the repair is used. What the seam certificate adds is
a claim of the planar source, that survival holds for a family (planar
seams with equal move words), made without exhibiting the witness. The
state model cannot check that claim, since move words and planarity are not
state data, and the counterexample of §4.33 shows that equal move words
alone do not imply survival; it is the Theorem 4 / claim 7.4 hypothesis and
stays a hypothesis here. The consumer therefore takes no endpoint from it
(`JUDGMENT_LAYER.md` §2e): the per-instance survival check of this
paragraph is the only route to the upper half. The promotion accepted
2026-11-10 therefore needs exactly a survival
statement, which factor representatives remain logical across the seam, and
that is the content the logical-witness field of
[`TAXONOMY.md`](TAXONOMY.md) §2.10 carries under `E-GLUE`
(`STATE_MODEL.md` §1, 2026-11-11; `E-GLUE` contract-index row moved to
`transition-defined`). The consumer realizes the instance route:
`DistanceLedger.glue` carries both factors' witnesses into the glued child
and keeps those that revalidate there, so every upper endpoint, the $Z$
sector's included, comes from surviving witnesses (the certificate licenses
none), and a surviving minimum-weight $Z$ witness closes the $Z$ interval.
A factor witness that meets a seam check of the
opposite sector in an odd number of qubits, or that a seam row turns into a
stabilizer, is dropped, which is why the factors' witnesses enter the child
as candidates and never as current witnesses.

**Attempted family-level derivation of the §2e equality under admissible
(planar) seams (added 2026-11-11, maintainer decision to derive
in §4).** The maintainer asked whether the instance-wise route above can be
lifted to a family statement for admissible seams (equal move words, §2e).
The lift would need: for an admissible seam, every minimum-weight $Z$ witness
of the factor attaining the minimum survives the seam — commutes with every
$X$ seam check and is not pulled into the glued $Z$ span by the $Z$ seam
rows. By §4.33 statement 2, the glued $Z$-logical classes are the pairs of
factor classes commuting with the opposite-sector seam checks, modulo the
same-sector seam checks, and by statement 3 the equality holds exactly when a
pure pair of that weight survives. The lift therefore reduces to showing
that an admissible seam's $X$ seam checks do not anticommute with the
factor's minimum-weight $Z$ witness and that its $Z$ seam rows do not absorb
it.

That showing is not available from the state model. The state $C=(Q,X,Z,
\mathsf{pres},\mathsf{used})$ carries no geometry, planarity, or interface
label (the logical-witness field of `TAXONOMY.md` §2.10 is the designated
carrier and remains `not-yet-defined` by the maintainer's decision to keep it
deferred, 2026-11-11). Whether an $X$ seam check anticommutes with a factor
$Z$ witness depends on how the seam's checks are supported on the factor's
qubits, which is exactly the survival statement the seam certificate
asserts; the move-word equality of §2e is a condition on the seam, not a
proof that the support pattern is compatible. The counterexample of §4.33
(an $X$ seam check supported on all four qubits of two one-row two-qubit
factors, which kills both weight-one $Z$ classes and gives $d_Z(C)=2$) is
not excluded by admissibility as stated: its move words can be chosen equal.
Admissibility as §2e defines it (equal move words plus an evidence
reference) therefore does not, by itself, guarantee survival, and the
equality cannot be derived from §4.31's lower bound and witness semantics
alone.

**Extraction of Theorem 4 / claim 7.4 (2026-11-11).** The
maintainer directed that Theorem 4 and claim 7.4 be extracted from
*composition-distance* rather than merely cited. The extracted content is:

- Theorem 4 (re-exposure bound, *composition-distance* §6.1, "Legacy MS
 Theorem 4", proven, intersection setting): for an intersection
 $P=A\times_C B$ with a common edge basis, in each sector $\sigma$,
 $d_\sigma(P)\ge \min(d_\sigma(A), d_\sigma(B), w_{\mathrm{re},\sigma})$,
 where $w_{\mathrm{re},\sigma}$ is the least weight of a class that is
 trivial in at least one factor. A nontrivial class either becomes trivial
 in a factor (costing at least $w_{\mathrm{re},\sigma}$) or remains
 nontrivial in both (costing at least both factor distances).
- Claim 7.4 (gluing theorem, pullback, split dual,
 *composition-distance* CLAIMS.md row 7.4, "proven (packaging)"): restates
 Theorem 4 as $d(A\times_C B)\ge \min(\min(d_A,d_B),w_{\mathrm{re-exposed}})$,
 the mechanism being re-exposed cycles rather than 2-cell rerouting.

Under the admissible seam of §2e (equal move words), the seam checks are
symmetric along the interface and no factor representative is re-exposed:
$w_{\mathrm{re},Z}=\infty$ for the glued code, so Theorem 4 reduces to
$d_Z(Q)\ge \min(d_Z(C_A),d_Z(C_B))$. With the lower bound of §4.31
($d_Z(Q)\ge \min(d_Z(C_A),d_Z(C_B))$) and the upper bound from a
surviving minimum-weight factor witness (§2c), the equality
$d_Z(Q)=\min(d_Z(C_A),d_Z(C_B))$ holds for admissible seams, conditioned
on survival of the factor representative — which is exactly the survival
statement the logical-witness field carries.

**Conclusion.** The family-level guarantee for admissible seams is split by
Theorem 4 / claim 7.4 of *composition-distance*: Theorem 4 supplies the
unconditional lower half ($w_{\mathrm{re},Z}=+\infty$, hence
$d_Z(Q)\ge \min(d_A,d_B)$) on every admitted glue without a certificate,
while the equality $d_Z(Q)=\min(d_A,d_B)$ remains conditional on
`AdmissibleSeam` (the upper half), i.e. on survival of the factor
representative (which the logical-witness field of `STATE_MODEL.md` §1
carries). It is therefore not discharged by extraction alone; the certificate
(equal move words) is recorded evidence for the family-level reading, not a
check of `AdmissibleSeam` on the instance. The instance-wise route is the
decidable per-instance check, and it is the only route by which the
consumer sets the $Z$ upper endpoint (`JUDGMENT_LAYER.md` §2e): the
certificate is still required for admission, attests admissibility of the
seam, and sets no endpoint. No Lean
statement changes in this extraction; the lower-endpoint, instance-wise
equality, and class-pair parts of the extracted derivation are mechanized
(`lean/CodeCalculus/ExactGlue.lean`,
`lean/CodeCalculus/ExactGlueSurvival.lean`,
`lean/CodeCalculus/ExactGlueDistance.lean`). The family-level statement is mechanized in `lean/CodeCalculus/LogicalWitness.lean`
( `family_glueExact_iff`), `lean/CodeCalculus/AdmissibleSeamFamily.lean`
( `AdmissibleSeam`, `admissible_carriesMin`,
`admissible_family_exactDistance_eq_min`), and `lean/CodeCalculus/GlueExtraction.lean`: `wRe?_eq_none` and `glue_theorem4_lower_bound` mechanize
$w_{\mathrm{re},\sigma} = +\infty$ and the Theorem 4 / claim 7.4 lower bound
in `Option Nat`; `admissibleSeam_exactDistance?_eq_min` and
`admissible_family_exactDistance?_eq_min` prove the `Option Nat` equality
directly from `AdmissibleSeam` without `HasMinLogical` or `LogField`;
`admissible_carriesMin_glueField` and `admissible_family_glueField_exact`
bridge `AdmissibleSeam` to the §1a normalized transport `glueField`
(`WitnessFields.lean`); and `glue_witness_closes_z_of_admissibleA` /
`glue_witness_closes_z_of_admissibleB` show that a minimum-weight `Z`
logical of the lighter factor, lifted into the child and validated there by
`tightenWitness`, closes the `glueLedger` Z upper endpoint at the exact
child distance under `AdmissibleSeam`, which is how the consumer reaches
the instance-wise equality (§2e). **Recorded
mechanization gap:** the geometric implication that identical
planar move words `w(c_A) = w(c_B)` (§2e) imply `AdmissibleSeam` is not
mechanized and is not derivable from the state model, for the reason given
under the attempted derivation above: move words and planarity are not state
data (`ADMISSIBLE_SEAM_FAMILY.md` §4). Likewise, shared-interface
Theorem 4 (overlapping qubits with finite $w_{\mathrm{re},\sigma}$) lies
outside the admitted disjoint-namespace transition.

**Boundary/edge labels (added 2026-11-12).** The field is defined
as a future-$\Pi$ type sketch in [`STATE_MODEL.md`](STATE_MODEL.md) §1: a
finite set of boundary supports $(S,\sigma,i)$ with $S\subseteq Q$ a
boundary segment, $\sigma\in\{X,Z\}$ a sector, and $i$ the index of a
logical operator of sector $\sigma$ whose support $S$ carries. Under
`E-GLUE`, a factor label $(S,\sigma,i)$ is carried unchanged when
$S\subseteq Q_A$ or $S\subseteq Q_B$ (segments contained in a factor);
a segment meeting the seam is refined by the seam checks; and a label crosses
the seam only when the logical representative it names survives it, so
boundary transport is the restriction of the logical-witness survival
statement of §4.31 / §4.33 Claim 2 to boundary supports and the two fields
are coupled. `E-LOCAL-HADAMARD` applied along a boundary edge exchanges the
sector component of every label on that edge. The field does not enter the
consumer. Both fields are defined in full, with their transport along
every admitted transition, in [`STATE_MODEL.md`](STATE_MODEL.md) §1a, and are mechanized in `lean/CodeCalculus/WitnessFields.lean`.
The definition there carries a factor label across the seam exactly when
its representative survives, and defines no refinement of a segment. ∎

## 4.32 — Soundness of the Gate 6 interval transformers (`OBL-GATE6-CSS-EXTENSIONS`)

 Evidence, not machine-checked in full; the
interval bookkeeping is the same as §4.13 and is mechanized in
`lean/CodeCalculus/Gate6Soundness.lean` (`gate6_interval_soundness`,
`glue_transformer_sound`, 2026-11-10) conditional on the
distance relations as premises, as §4.13's is; the distance relations are
those of §4.26–§4.31, of which §4.26, §4.27(a), and §4.28 are machine-checked
for the exact sector distance (`lean/CodeCalculus/ExactPeel.lean` for
§4.28, `lean/CodeCalculus/SplitHadamard.lean` for §4.27(b)'s $d'=d$ and
$d_\sigma'\ge d$). Under the §4.13 hypotheses (every input interval
contains the corresponding exact distance; every supplied price, lower bound,
strict-improvement enumeration, and witness is true) we show that each Gate 6
interval transformer of `JUDGMENT_LAYER.md` §2b/§2e is sound and monotone in
the sense of §8.4. The refusals of §4.27–§4.29 are not gaps: a reset to the
full interval is a sound, monotone transformer. For `E-PUNCTURE` and for
`E-EXTEND` with $\Delta\neq\varnothing$ no carried endpoint is derivable
(§4.29, §4.30); for `E-PEEL` the selected-sector lower and opposite-sector
upper directions are admitted (§4.28), with the full-distance upper carrying
the opposite sector's upper bound.

Let $F_m$ be the transformer named in §2b/§2e for move $m$.

- **`P-REBASE`.** $F$ is the identity on every interval. Soundness:
 §4.26 gives $n'=n$, $k'=k$, $d_\sigma'=d_\sigma$, $d'=d$, so the
 contained exact distance is unchanged and the unchanged interval still
 contains it. Monotonicity: identity is monotone (§9.4). ∎

- **`E-LOCAL-HADAMARD` ($T=Q$).** $F$ swaps the two sector intervals and
 keeps the full-distance interval. Soundness: §4.27 gives
 $d_X'=d_Z$, $d_Z'=d_X$, $d'=d$; swapping intervals maps a contained
 $d_X$ to a contained $d_Z'$ and vice versa, and the full interval is
 unchanged. Monotonicity: the swap is order-preserving in $\sqsubseteq$
 (§9.4). ∎

- **`E-LOCAL-HADAMARD` ($\varnothing\subsetneq T\subsetneq Q$).** $F$ has three
 parts. It keeps the full-distance interval. It sets both sector lower
 endpoints to $\max(\ell_d,\min(\ell_X,\ell_Z))$. It resets both sector upper
 endpoints to $+\infty$, keeping only witnesses that revalidate (§4.27(b)).
 Soundness: §4.27(b) gives $d'=d$ and $d_\sigma'\ge d\ge$ both lower bounds.
 Monotonicity: $\max$ and $\min$ are monotone, and a constant endpoint is
 monotone (§9.4). Lean mechanizes `splitLedger`, which carries the full
 interval and floors each sector at $\ell_d$ (`splitLedger_sound`,
 `exactDist_splitHadamardState`); the consumer's $\min(\ell_X,\ell_Z)$ term
 is hand-derived. ∎

- **`E-PEEL`.** Admitted 2026-11-06 and sharpened 2026-11-10 on §4.28's relations $d_\tau'=w_{\mathrm{avoid},\tau}(q)\ge
 d_\tau$ and $d_\sigma'=\min(d_\sigma,w_{\mathrm{expose},\sigma}(q))$, so
 that $d_\sigma-1\le d_\sigma'\le d_\sigma$, for the selected sector $\tau$
 and the opposite sector $\sigma$. Unpriced, $F$ carries the selected
 sector's lower endpoint and resets its upper endpoint, carries the opposite
 sector's lower endpoint less one (floored at $0$) and its upper endpoint,
 and gives the full distance the minima of the two sector endpoints; upper
 endpoints are tightened by witnesses valid in the child. Priced, the
 exposure price $p$ moves the opposite sector to
 $[\min(L_\sigma,p),\min(U_\sigma,p)]$ and the avoidance minimum $w$ pins
 the selected sector to $[w,w]$, the full distance again the minima.
 Soundness: $L_\tau\le d_\tau\le d_\tau'$ and $d_\tau'\le U_\tau'$ only
 through child-valid witnesses; $L_\sigma-1\le d_\sigma-1\le d_\sigma'\le
 d_\sigma\le U_\sigma$; $d'=\min(d_\tau',d_\sigma')$ lies between the minima
 of two intervals containing $d_\tau'$ and $d_\sigma'$; under a true
 exposure price $d_\sigma'=\min(d_\sigma,p)\in[\min(L_\sigma,p),\min(U_\sigma,p)]$
 since $d_\sigma\in[L_\sigma,U_\sigma]$, and under a true avoidance minimum
 $d_\tau'=w$. Monotonicity: carry, predecessor, minimum, and reset are
 monotone in $\sqsubseteq$ (§9.4). ∎
 (Mechanized as `peelLedger`, `peel_transformer_sound`, and the peel case of
 `propagateGate6_monotone` in `lean/CodeCalculus/Gate6Soundness.lean`, with
 the three relations and the two price equalities as hypotheses; the three
 relations are discharged for the exact sector distance in
 `lean/CodeCalculus/ExactPeel.lean`, so `peel_transformer_sound_exact` keeps
 only the two price equalities as hypotheses. The pre-admission refusal,
 everything resets, remains available as the opt-out mode `reset` in
 `machine/priced_calculus.py`.)
 When $e_q$ lies in the span of the displayed $\tau$-rows, $F$ is the
 identity on every interval (§4.61, 2026-12-03); soundness is §4.61's
 Theorem 1, and the identity is monotone. The Lean transformer does not
 cover this case.

- **`E-PUNCTURE`.** $F$ resets every lower endpoint to $0$ and takes every
 upper endpoint from witnesses valid in the child. Soundness and
 monotonicity are the same as for the reset, using §4.29's two refutations
 (the unnamed-qubit increase $d_X\;1\!\to\!2$ and the deleted-row decrease
 $d_X\;3\!\to\!2$); §4.29 records the reduction to deletions followed by a
 free-qubit removal, whose price is the hole price. The conditional cell
 that takes that price as a supplied input (§4.29, *Hole-price cell*,
 2026-11-28) is outside this derivation, which covers the unpriced reset. ∎

- **`E-EXTEND`.** With $\Delta=\varnothing$, $F$ carries each lower
 endpoint and rebuilds each upper endpoint from child-valid witnesses only.
 Soundness: with $\Delta=\varnothing$ the move is a `C-ADD-CHECK` sequence
 over the ambient code (§4.30), so adding a check cannot decrease a
 distance and the lower endpoint carries; the pre-change upper endpoint is
 not a sound bound, so it is rebuilt from witnesses valid in the child.
 With $\Delta\neq\varnothing$, $F$ resets every lower endpoint to $0$ and
 takes upper endpoints only from witnesses revalidating in the child;
 soundness holds because §4.30 gives no bound in that case and the reset
 interval contains every distance. Monotonicity: lower carry and the
 witness-based upper rule are monotone in $\sqsubseteq$ (§9.4). ∎

- **`E-GLUE`.** $F$ takes, in every sector and the full distance, the
 lower endpoint to be the minimum of the two factor ledgers' lower
 endpoints, and takes every upper endpoint, the Z sector's included, only
 from witnesses valid in the child, the factors' witnesses among them once
 revalidated there (§2e); the seam certificate sets no endpoint. Soundness: the glued code is $C_A\oplus C_B$ with the seam checks
 added (§4.30). Write $L_A^\sigma$ and $L_B^\sigma$ for the factor ledgers'
 lower endpoints in sector $\sigma$, and $L_A$ and $L_B$ for their
 full-distance lower endpoints. In each sector,
 $d_\sigma(C_A\oplus C_B)=\min(d_\sigma(C_A),d_\sigma(C_B))$ (*Direct-sum
 parameters and distances*, §4) and adding a check never lowers a distance
 (*Distance monotonicity under addition*, §4), so
 $d_\sigma(\mathrm{glued})\ge\min(d_\sigma(C_A),d_\sigma(C_B))\ge
 \min(L_A^\sigma,L_B^\sigma)$; the same two steps give
 $d(\mathrm{glued})\ge\min(d(C_A),d(C_B))\ge\min(L_A,L_B)$ for the full
 distance. The stronger step $d_{\mathrm{glued}}\ge d_A,d_B$, which this
 bullet stated before 2026-10-29, is false: with no seam checks the glued
 code is the direct sum, whose distance is the factor minimum (a free qubit,
 $d=1$, and the $[[4,2,2]]$ code give $d=1<2$; reproducer
 `Section431GlueStep` in `machine/test_review_228_claude.py`). Every upper
 endpoint is the weight of a support that validates as a logical of the
 glued child in its sector (§2c), so it bounds that sector's distance with
 no hypothesis; the full upper endpoint is the least sector upper endpoint
 and bounds $d$. In particular the Z upper endpoint reaches
 $\min(d_A,d_B)$ only when a minimum-weight factor $Z$ representative
 revalidates, which is the instance-wise equality of §4.31; equal move
 words do not imply that (§4.33 counterexample) and set no endpoint.
 Monotonicity: the lower minimum is monotone in its inputs and the
 witness-based upper rule is monotone (§9.4). The family-level equality
 $d_Z(Q)=\min(d_A,d_B)$ for admissible seams remains a hypothesis of the
 conditional cell (Theorem 4 / claim 7.4 of *composition-distance*), not a
 theorem of this section, and the transformer's soundness does not use it. ∎

By §8.5, any finite sequence of these transformers is sound whenever each
step's transformer is. Hence `OBL-GATE6-CSS-EXTENSIONS` is discharged: every
admitted Gate 6 cell has a typed transition (§4.26–§4.31), applicability
conditions, exact state/context update, and a sound, monotone interval
transformer under its stated hypotheses. The cells remain conditional on
their hypotheses (the seam certificate and Theorem 4 / claim 7.4 for
`E-GLUE`'s equality; checked structural premises for `P-REBASE` and
`E-LOCAL-HADAMARD`'s $T=Q$ instance); discharge is not promotion, and
`promoted` remains a review disposition. ∎

## 4.33 `E-GLUE`: no re-exposed class under the admitted transition; the glued sector distance from factor class data (`OBL-GLUE-RE-EXPOSURE`)

Dated hand derivation, 2026-11-11 (the re-exposure item of the
disposition). Evidence, not a machine-checked proof, except where a Lean
statement is named: Claim 1 and its distance bound are `glue_claim1` and
`glue_exactDistance_ge_min` (`lean/CodeCalculus/ExactGlue.lean`), and steps 3 and 4 of Claim 2 are machine-checked on representatives
in `lean/CodeCalculus/ExactGluePairs.lean` as
`glue_normalizer_iff`, `glue_stabilizer_iff`, `glueW_subset_glueK`,
`glue_class_eq_iff`, and `glue_logical_iff`. Step 5 of Claim 2, the
displayed distance formula, is machine-checked for a well-formed glued state
in `lean/CodeCalculus/ExactGlueDistance.lean` as
`glue_exactDistance?_eq_some_iff` and `glue_exactDistance?_eq_none_iff`,
with the class weights $\mu_A$ and $\mu_B$ as `classWeight`. The Lean
statements carry a class by a representative and build no quotient group.
Consequence (ii) under *What follows*, with the instance-wise equality of
§4.31, is machine-checked in `lean/CodeCalculus/ExactGlueSurvival.lean`: `survivesA_iff` and `survivesB_iff` are the survival
criterion, `survivesA_congr` and `survivesB_congr` show that it depends only
on the class, `glue_exactDistance_eq_min_of_survivesA` and its `B` form give
the equality from a survivor of weight
$\min(d_\sigma(C_A), d_\sigma(C_B))$, and `glue_survivor_of_min_logical`
gives a survivor of that weight from a glued logical of that weight. In `lean/CodeCalculus/GlueExtraction.lean`, `reExposedVectors_eq_nil`,
`wRe?_eq_none`, `glue_exactDistance?_ge_min`, and `glue_theorem4_lower_bound`
mechanize $w_{\mathrm{re},\sigma} = +\infty$ and the `Option Nat` lower bound;
`phiSeam_congr` and `phiSeam_linear` mechanize Step 1 of Claim 2 on
representatives (class invariance modulo the full factor spans and
$\mathbb{F}_2$-linearity); `glue_exactDistance?_ge_add_of_no_pure_survivor`
mechanizes consequence (iii); and `glue_universal_min_equality_false`
mechanizes the refutation below. Only the categorical
quotient-group packaging of $L_\sigma(C) \cong K_\sigma / W_\sigma$ and
complexity remark (iv) remain hand derivations.

**Setting.** The admitted `E-GLUE` transition of §4.31: factor states $C_A$
and $C_B$ on disjoint qubit sets $Q_A$ and $Q_B$, and the glued state $C$ on
$Q = Q_A \cup Q_B$ whose displayed rows are the factor rows together with the
admissible seam checks. Fix a sector $\sigma$ and write $\tau$ for the other
sector. A vector $v$ on $Q$ is a subset of $Q$ read as a vector over
$\mathbb{F}_2$, and a $\sigma$-type vector is one read as a product of
$\sigma$ operators on its support; for any vector $v$ write
$v_A = v \cap Q_A$ and $v_B = v \cap Q_B$ for its restrictions, so that
$v = v_A + v_B$, and write $\langle u, w \rangle$ for the overlap parity
$|u \cap w| \bmod 2$ of two vectors $u$ and $w$. For a state $D$ among
$C_A$, $C_B$, and $C$, let $S_\sigma(D)$ be the span of its displayed
$\sigma$-rows, $N_\sigma(D)$ the set of $\sigma$-type vectors on its qubits
with even overlap against every displayed $\tau$-row (the
$\sigma$-normalizer), $L_\sigma(D) = N_\sigma(D)/S_\sigma(D)$ the group of
$\sigma$-logical classes, and $d_\sigma(D)$ the least weight of an element of
$N_\sigma(D) \setminus S_\sigma(D)$, with $d_\sigma(D) = +\infty$ when that
set is empty. The seam checks of sector $\tau$ form the set $T_\tau$ and
those of sector $\sigma$ the set $T_\sigma$; by §4.31 every seam check
commutes with every factor row of the opposite sector and with every seam
check of the opposite sector, and lies outside the span of the factor rows
of its own sector. For a class $\alpha \in L_\sigma(C_A)$ let $\mu_A(\alpha)$
be the least weight of a representative of $\alpha$, so that $\mu_A(0) = 0$
and $d_\sigma(C_A) = \min_{\alpha \ne 0} \mu_A(\alpha)$; define $\mu_B$
likewise on $L_\sigma(C_B)$.

**Re-exposure, read for this transition.** The split bound of
*composition-distance* recorded in `DERIVED_RELATIONS.md` §2 carries a
term $w_{\mathrm{re},\sigma}$, the least weight of a class re-exposed by the
split. For the admitted transition this repository reads a re-exposed
$\sigma$-logical of $C$ as one whose restrictions are both factor
stabilizers, $v_A \in S_\sigma(C_A)$ and $v_B \in S_\sigma(C_B)$: a logical
of the whole that neither factor sees. Write
$w_{\mathrm{re},\sigma}(C; C_A, C_B)$ for the least weight of such a logical,
$+\infty$ when there is none.

**Claim 1.** Every $\sigma$-logical $v$ of $C$ has
$v_A \in N_\sigma(C_A) \setminus S_\sigma(C_A)$ or
$v_B \in N_\sigma(C_B) \setminus S_\sigma(C_B)$. Hence
$w_{\mathrm{re},\sigma}(C; C_A, C_B) = +\infty$ for every admitted glue, and
$d_\sigma(C) \ge \min(d_\sigma(C_A), d_\sigma(C_B))$ with no re-exposure
term.

*Derivation.*

1. The $\tau$-rows of $C_A$ are rows of $C$ with support in $Q_A$, so
 $\langle v, r \rangle = \langle v_A, r \rangle = 0$ for each such row $r$:
 $v_A \in N_\sigma(C_A)$. Likewise $v_B \in N_\sigma(C_B)$.
2. The $\sigma$-rows of both factors are rows of $C$, so
 $S_\sigma(C_A) + S_\sigma(C_B) \subseteq S_\sigma(C)$.
3. If $v_A \in S_\sigma(C_A)$ and $v_B \in S_\sigma(C_B)$, then
 $v = v_A + v_B \in S_\sigma(C)$ by step 2, contradicting that $v$ is a
 logical of $C$. So one restriction lies outside its factor's span and, by
 step 1, is a factor $\sigma$-logical.
4. Weight is monotone under restriction, $|v| \ge |v_A|$ and
 $|v| \ge |v_B|$, so by step 3 $|v| \ge d_\sigma(C_A)$ or
 $|v| \ge d_\sigma(C_B)$. ∎

**Claim 2.** For a $\tau$-seam check $t \in T_\tau$ the map
$\phi_t(\alpha, \beta) = \langle a, t_A \rangle + \langle b, t_B \rangle$,
with $a$ and $b$ any representatives of $\alpha \in L_\sigma(C_A)$ and
$\beta \in L_\sigma(C_B)$, is a well-defined linear functional on
$L_\sigma(C_A) \oplus L_\sigma(C_B)$. Let $K_\sigma$ be the common kernel of
the $\phi_t$ over $t \in T_\tau$, the pairs that commute with the
$\tau$-seam. Each $\sigma$-seam check $s \in T_\sigma$ has
$s_A \in N_\sigma(C_A)$ and $s_B \in N_\sigma(C_B)$ and so a class pair
$\pi(s) = ([s_A], [s_B])$; let $W_\sigma$ be the span of these pairs, the
pairs the $\sigma$-seam absorbs. Then $W_\sigma \subseteq K_\sigma$, the
restriction map induces an isomorphism $L_\sigma(C) \cong K_\sigma / W_\sigma$,
and the glued sector distance is the least sum of factor class weights over
the surviving pairs,

$$
d_\sigma(C) = \min\{\mu_A(\alpha) + \mu_B(\beta) : (\alpha, \beta) \in K_\sigma \setminus W_\sigma\},
$$

the minimum of the empty set being $+\infty$.

*Derivation.*

1. *Well-definedness.* Changing $a$ by an element of $S_\sigma(C_A)$ changes
 $\langle a, t_A \rangle$ by the overlap parity of a factor $\sigma$-row
 with $t$, which is $0$ by admissibility; likewise for $b$. Linearity is
 the linearity of the overlap parity in its first argument.
2. *The seam classes.* For $s \in T_\sigma$ and a $\tau$-row $r$ of $C_A$,
 $\langle s_A, r \rangle = \langle s, r \rangle = 0$ by admissibility, so
 $s_A \in N_\sigma(C_A)$; likewise $s_B \in N_\sigma(C_B)$. For
 $t \in T_\tau$, $\phi_t(\pi(s)) = \langle s, t \rangle = 0$ because seam
 checks of opposite sectors commute (§4.31, joint well-formedness), so
 $W_\sigma \subseteq K_\sigma$.
3. *The normalizer as pairs.* A $\sigma$-type vector $v$ on $Q$ lies in
 $N_\sigma(C)$ iff $v_A \in N_\sigma(C_A)$ and $v_B \in N_\sigma(C_B)$ (the
 factor $\tau$-rows see only the restrictions, as in step 1 of Claim 1)
 and $\langle v, t \rangle = \phi_t([v_A], [v_B]) = 0$ for every
 $t \in T_\tau$. So the class map $\bar\rho(v) = ([v_A], [v_B])$ is a
 homomorphism from $N_\sigma(C)$ onto $K_\sigma$: onto because for
 $(\alpha, \beta) \in K_\sigma$ with representatives $a$ and $b$ the vector
 $a + b$ lies in $N_\sigma(C)$ and maps to $(\alpha, \beta)$. Its kernel is
 the set of $v$ with $v_A \in S_\sigma(C_A)$ and $v_B \in S_\sigma(C_B)$,
 which is $S_\sigma(C_A) + S_\sigma(C_B)$.
4. *The stabilizer as pairs.* $S_\sigma(C) = S_\sigma(C_A) + S_\sigma(C_B) +
 \mathrm{span}(T_\sigma)$, so $\bar\rho(S_\sigma(C)) = W_\sigma$.
 Conversely, if $\bar\rho(v) \in W_\sigma$ then $\bar\rho(v) = \bar\rho(s)$
 for some $s \in \mathrm{span}(T_\sigma)$, so $v + s \in \ker \bar\rho
 \subseteq S_\sigma(C)$ and $v \in S_\sigma(C)$. Hence
 $\bar\rho^{-1}(W_\sigma) = S_\sigma(C)$ and $\bar\rho$ induces
 $L_\sigma(C) \cong K_\sigma / W_\sigma$.
5. *Weights.* The $\sigma$-logicals of $C$ are the $v \in N_\sigma(C)$ with
 $\bar\rho(v) \in K_\sigma \setminus W_\sigma$. For a fixed pair
 $(\alpha, \beta)$ the vectors with $\bar\rho(v) = (\alpha, \beta)$ are the
 sums $a + b$ of representatives, of weight $|a| + |b|$ because $Q_A$ and
 $Q_B$ are disjoint, so the least weight over the fiber is
 $\mu_A(\alpha) + \mu_B(\beta)$. Minimizing over $K_\sigma \setminus
 W_\sigma$ gives the display. ∎

**What follows.** (i) Claim 1 again: $(0, 0) \in W_\sigma$, so every pair in
$K_\sigma \setminus W_\sigma$ has a nonzero component. (ii) The equality
$d_\sigma(C) = \min(d_\sigma(C_A), d_\sigma(C_B))$ holds iff some pure pair
$(\alpha, 0)$ or $(0, \beta)$ of weight $\min(d_\sigma(C_A), d_\sigma(C_B))$
lies in $K_\sigma \setminus W_\sigma$: a minimum-weight class of the lighter
factor commutes with the $\tau$-seam and is not absorbed by the
$\sigma$-seam. This is the survival statement of §4.31's instance-wise
equality, stated for classes rather than for one witness; by step 1 of
Claim 2 it depends only on the class, so testing one representative decides
it. (iii) When no pure pair survives,
$d_\sigma(C) \ge d_\sigma(C_A) + d_\sigma(C_B)$: a seam can raise a sector
distance above both factors'. (iv) The formula ranges over
$2^{k_A + k_B}$ pairs, with $k_A$ and $k_B$ the factors' logical qubit
counts, and consumes the two class dictionaries $\mu_A$ and $\mu_B$, which
contain the factor distances and are NP-hard in general
(`DERIVED_RELATIONS.md` §3); it is an exact relation on factor class
data and seam class data, not a polynomial route to $d_\sigma(C)$ and not a
relation on factor distances alone, so the obstruction row of
`DERIVED_RELATIONS.md` §2 stands.

**What this settles, and what it does not.** On the admitted scope the
re-exposure minimum is $+\infty$ on every instance and in every sector, so
the question of its polynomiality on monotone seams, or on any seams, does
not arise: nothing admitted computes it. Proposition 5.2 of
*composition-distance* (NP-hardness of $w_{\mathrm{re}}$) and the split
bound with its $w_{\mathrm{re}}$ term concern that source's shared-interface
splits, where the two pieces overlap on qubits and a logical of the whole
can restrict to a stabilizer on each; the calculus has no such composition
(§4.31 requires disjoint namespaces, and `TERM_LANGUAGE.md` has no
shared-qubit production), so the hardness boundary stays recorded against a
setting that is not admitted. The shortest-path reduction sketched in
`DERIVED_RELATIONS.md` §5a describes that unadmitted setting; it is
not derived here, and no admitted cell depends on it. The §2e seam
certificate's equality $d_Z(C) = \min(d_Z(C_A), d_Z(C_B))$ remains a cell
hypothesis: by (ii) it asserts that a minimum-weight $Z$ class of the
lighter factor survives the seam. That survival for planar seams with equal
move words is a claim of the planar source, made without exhibiting the
class, which the state model cannot check: no planar model is part of this
derivation, and the counterexample settled below (§4.31: an $X$ seam check on
all four qubits of two one-row two-qubit factors) can be given equal move
words. The consumer therefore sets no endpoint from the certificate and
decides survival per instance by validating a factor representative in the
child (`JUDGMENT_LAYER.md` §2e). Evidence:
`machine/experiments/glue_class_pairs.py` enumerates the glued logicals of
random glues (factors on two to five qubits, zero to three admissible seam
checks), finds no re-exposed class, and its class-pair formula agreed with
the exact-distance oracle in both sectors on 120 seeded glues, in 18 sector
instances of which the seam raised the distance above the factor minimum;
`machine/test_glue_class_pairs.py` pins the two-qubit factors of
`test_glue_witnesses.py` under three seams. Agreement is evidence that the
derivation is transcribed as stated, not a proof.

**Settlement of the candidate seam-distance claim (2026-11-12).**
The universal claim $d_\sigma(C)=\min(d_\sigma(C_A),d_\sigma(C_B))$ is
`false`: the counterexample above (an admissible seam whose $X$ seam check
kills both weight-one $Z$ classes, giving $d_Z(C)=2$) is a semantic
counterexample (mechanized as `glue_counterexample_distances` and
`glue_universal_min_equality_false` in `lean/CodeCalculus/GlueExtraction.lean`). The relation holds only instance-wise, when a minimum-weight
factor class survives the seam (item (ii) above); it is not admitted as an
operation contract. The scalar relation $d=\min(d_A,d_B)$ therefore remains
unadmitted, and the obstruction row of `DERIVED_RELATIONS.md` §2
stands. ∎

## 4.34 Typed constructors: output well-formedness and the parameter bookkeeping (`OBL-WELL-FORMEDNESS-PRESERVATION`, constructor instances)

Dated hand derivation, 2026-11-11. Evidence, not a
machine-checked proof. It covers the four constructors admitted as
`transition-defined` on this date (`L-HGP`, `L-LIFTED`, `L-GROUP-ALGEBRA`,
`A-CONCAT`; §2 cards). The five constructors admitted later the same day are derived in §4.35.

**The retained display.** Each constructor lists natural check rows per
sector in a fixed index order, and its displayed rows are, within each
sector, the natural rows that lie outside the span of the rows of that
sector kept before them.

*Claim.* The retained display is independent (I2), spans the natural row
space of its sector (I1's span clause), and drops exactly as many natural
rows as the natural row count exceeds the rank. If the natural rows of the
two sectors have even overlap pairwise, the retained display is CSS
orthogonal (I1's orthogonality clause), and the remaining invariants hold
by construction: labels are $0, \ldots, n-1$, identifiers are minted
canonically from the empty used set, every live identifier is in
$\mathsf{used}$, and every row carries one sector.

*Derivation.* By induction along the index order, a kept row is outside the
span of the rows kept before it, so the kept rows are independent, and a
dropped row lies in the span of the rows kept before it, so the span of the
kept rows is the span of all natural rows; the count follows. Dropping rows
cannot create an odd overlap, so orthogonality is inherited from the
natural rows. ∎

What remains, per constructor, is the pairwise even overlap of the natural
rows and the parameter bookkeeping.

**`L-HGP`.** With the notation of the §2 card, the overlap of the natural
$X$-row $(a, j)$ and the natural $Z$-row $(i, b)$ is
$H_1[a, i] H_2[b, j]$ from the left qubit $(i, j)$ and $H_1[a, i] H_2[b, j]$
from the right qubit $(a, b)$, so it is even. Hence the output is
well-formed and $n = n_1 n_2 + m_1 m_2$. For $k$, read the natural $X$-rows
as the rows of $[H_1 \otimes I_{n_2} \mid I_{m_1} \otimes H_2^{T}]$ and the
natural $Z$-rows as the rows of $[I_{n_1} \otimes H_2 \mid H_1^{T} \otimes I_{m_2}]$,
the left block indexed by the pairs $(i, j)$ and the right block by the
pairs $(a, b)$. Write $r_i = \mathrm{rank}(H_i)$, $k_i = n_i - r_i$, and
$k_i^{T} = m_i - r_i$. The rank of the $X$-row space is $m_1 n_2$ minus the
dimension of the left kernel of that matrix, and a vector
$c \in \mathbb{F}_2^{m_1 n_2}$ lies in the left kernel exactly when
$(H_1^{T} \otimes I_{n_2}) c = 0$ and $(I_{m_1} \otimes H_2) c = 0$, that is,
when $c \in (\ker H_1^{T} \otimes \mathbb{F}_2^{n_2}) \cap (\mathbb{F}_2^{m_1} \otimes \ker H_2)$.
For subspaces $U \subseteq V$ and $W \subseteq V'$ one has
$(U \otimes V') \cap (V \otimes W) = U \otimes W$: extend a basis of $U$ to a
basis of $V$ and a basis of $W$ to a basis of $V'$, and read coordinates in
the product basis. So the left kernel is $\ker H_1^{T} \otimes \ker H_2$, of
dimension $k_1^{T} k_2$, and $\mathrm{rank}(H_X) = m_1 n_2 - k_1^{T} k_2$;
symmetrically $\mathrm{rank}(H_Z) = n_1 m_2 - k_1 k_2^{T}$. Then
$k = n - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z) = k_1 k_2 + k_1^{T} k_2^{T}$,
as expanding $(n_i - r_i)$ and $(m_i - r_i)$ shows. ∎ Evidence:
`machine/test_constructors.py` checks $n$, $k$, and both ranks against the
state's own bookkeeping on random factors, and the product of two cyclic
length-three repetition checks is the $[[18, 2, 3]]$ toric code by the
exact-distance oracle.

**`L-LIFTED`.** The group algebra $R = \mathbb{F}_2[G]$ of a finite abelian
group is commutative, and the regular representation $L$ is a ring
homomorphism from $R$ to $\ell \times \ell$ binary matrices with
$L(x)^{T} = L(x^{*})$, because $L(g)$ is the permutation matrix of
translation by $g$, whose transpose is translation by $-g$. Lifting a matrix
$M$ over $R$ entry by entry to a binary matrix $\mathcal{L}(M)$ preserves
sums and products, and $\mathcal{L}(M)^{T} = \mathcal{L}(M^{\dagger})$ with
$M^{\dagger}$ the transpose of $M$ with the involution applied to every
entry. The natural rows of the §2 card are the rows of $\mathcal{L}(H_X)$
and $\mathcal{L}(H_Z)$ for
$H_X = [A \otimes I_{n_B} \mid I_{m_A} \otimes B^{\dagger}]$ and
$H_Z = [I_{n_A} \otimes B \mid A^{\dagger} \otimes I_{m_B}]$ over $R$. Pairwise
even overlap is $\mathcal{L}(H_X) \mathcal{L}(H_Z)^{T} = 0$, and

$$
H_X H_Z^{\dagger} = (A \otimes I_{n_B})(I_{n_A} \otimes B^{\dagger}) + (I_{m_A} \otimes B^{\dagger})(A \otimes I_{m_B}) = A \otimes B^{\dagger} + A \otimes B^{\dagger} = 0,
$$

using $(I \otimes B)^{\dagger} = I \otimes B^{\dagger}$,
$(A^{\dagger} \otimes I)^{\dagger} = A \otimes I$, and the mixed-product rule,
which holds over a commutative ring. Hence the output is well-formed with
$n = \ell (n_A n_B + m_A m_B)$. Over the trivial group $B^{\dagger} = B^{T}$
and $A^{\dagger} = A^{T}$, which are the `L-HGP` matrices. No closed form for
$k$ is claimed: it is the rank bookkeeping of the constructed display. ∎
Evidence: the tests compare the trivial-group lifted product with the
hypergraph product row for row.

**`L-GROUP-ALGEBRA`.** The natural check matrices are
$[L(a) \mid L(b)]$ and $[L(b)^{T} \mid L(a)^{T}]$, and
$[L(a) \mid L(b)] [L(b)^{T} \mid L(a)^{T}]^{T} = L(a) L(b) + L(b) L(a) = L(ab) + L(ba) = 0$
by commutativity, so the output is well-formed with $n = 2\ell$. The lifted
product of the $1 \times 1$ base matrices $(a)$ and $(b^{*})$ has
$X$-block $[L(a) \mid L((b^{*})^{*})] = [L(a) \mid L(b)]$ and $Z$-block
$[L(b^{*}) \mid L(a^{*})] = [L(b)^{T} \mid L(a)^{T}]$, so the two transitions
agree row for row. For $k$: the rank of the $\ell \times 2\ell$ matrix
$[L(b)^{T} \mid L(a)^{T}]$ is $\ell$ minus the dimension of its left kernel,
and $v$ lies in that left kernel exactly when $L(b) v = 0$ and $L(a) v = 0$,
so $\mathrm{rank}(H_Z) = \ell - \kappa$ with
$\kappa = \dim(\ker L(a) \cap \ker L(b))$; likewise
$\mathrm{rank}(H_X) = \ell - \dim(\ker L(a^{*}) \cap \ker L(b^{*}))$. The
map $v \mapsto v^{*}$ on $R = \mathbb{F}_2^{\ell}$ is a linear bijection with
$L(x^{*}) v^{*} = (L(x) v)^{*}$, because $(x v)^{*} = x^{*} v^{*}$ in $R$, so
it carries $\ker L(a) \cap \ker L(b)$ onto $\ker L(a^{*}) \cap \ker L(b^{*})$
and the two ranks agree. Hence $k = 2\ell - 2(\ell - \kappa) = 2\kappa =
2(\ell - \mathrm{rank}[L(a) \mid L(b)])$. ∎ Evidence: the tests check this
on a cyclic example and recover $k = 12$ for the $72$-qubit bivariate
bicycle code of Bravyi et al. (2024), with $a = x^3 + y + y^2$ and
$b = y^3 + x + x^2$ over $\mathbb{Z}_6 \times \mathbb{Z}_6$.

**`A-CONCAT`.** The natural rows are the inner rows on every copy and the
lifted outer rows. Their pairwise even overlap and their independence are
step 1 of `DERIVED_RELATIONS.md` §2a, restated: inner rows of
opposite sectors commute within a copy and are disjoint across copies; an
inner row and a lift meet only on one copy, where the lift's part is a
logical representative, which commutes with the inner rows of the opposite
sector by definition; two lifts of opposite sectors pair to the overlap
parity of the two outer rows, which is $0$; and a dependency among the
natural rows of one sector forces, copy by copy, a dependency among the
outer rows or among the inner rows, both excluded by the factors'
well-formedness. So the retained display drops nothing, the output is
well-formed, and $n = n_{\mathrm{in}} n_{\mathrm{out}}$. For $k$: the display
has $n_{\mathrm{out}} (n_{\mathrm{in}} - k_{\mathrm{in}})$ inner rows and
$m_X^{O} + m_Z^{O}$ lifted rows, all independent, so
$k = n_{\mathrm{in}} n_{\mathrm{out}} - n_{\mathrm{out}} (n_{\mathrm{in}} - k_{\mathrm{in}}) - m_X^{O} - m_Z^{O} = N - m_X^{O} - m_Z^{O} = k_O$,
with $N = n_{\mathrm{out}} k_{\mathrm{in}}$ the outer qubit count. ∎ Evidence:
the tests compare the constructor with the tower built by
`machine/experiments/tower_sweep.py` row for row.

**Distances.** No constructor computes or asserts a distance. A constructed
state's ledger starts at $[0, +\infty)$ in every sector and for the full
distance; a lower endpoint rises only through a supplied bound with a
source, and an upper endpoint only through a witness validated in the
state (`JUDGMENT_LAYER.md` §2g, §2c; `DistanceLedger.for_constructed`). This
is the explicit-hypothesis discipline the 2026-11-10 disposition asked for:
the hypotheses are inputs, recorded with their source and never validated
(`OBL-PRICED-INPUT-SEMANTICS`). For `L-HGP` the classical distances are the
natural source of such a bound, through the hypergraph-product distance
theorem of Tillich and Zémor (2014); that theorem is a citation a consumer
may name as the source of a supplied bound, not a cell of this calculus, and
its sector orientation is not verified here. For `A-CONCAT` the tower price
provider of `JUDGMENT_LAYER.md` §2a supplies deletion and exposure prices of
the constructed state from level data.

**What this does not settle.** The five constructors that had no typed
inputs on this date, which §4.35 covers since; a closed form for $k$ of the lifted product; and any distance formula. The
Lean mechanization is partial. `lean/CodeCalculus/Term.lean`
and `Eval.lean` carry the four productions and their `EvalExpr` rules, with
the state updates in `Constructors.lean`; `A-CONCAT` takes its
representatives explicitly there, and algebra exponents are natural
numbers. Proved in Lean: the retained-display claim above
(`wf_constructedState`), $n$ for the four, the pairwise even overlap of
the natural rows for all four, and $k$ as $n$ minus the displayed row
counts on a well-formed output (`stateK_of_wf`). The overlap is
`hgp_naturalOrthogonal` for every pair of matrices,
`lift_naturalOrthogonal` and `twoblock_naturalOrthogonal` for every list
of cyclic orders and every algebra input, and `concat_naturalOrthogonal`
for well-formed factors and typed blocks and representatives
(`lean/CodeCalculus/ConstructorOverlap.lean`). Every
evaluation of the four therefore yields a well-formed state with no
hypothesis (`evalExpr_hgp_wf`, `evalExpr_lift_wf`, `evalExpr_twoblock_wf`,
`evalExpr_concat_wf`). The two group-algebra proofs do not use the typing
premises of their rules. For $k$: the $k$ of every
constructed state is $n$ minus the ranks of the natural rows of the two
sectors, with no hypothesis (`stateK_constructedState`,
`lean/CodeCalculus/ConstructorRank.lean`); the closed form
$k = 2(\ell - \operatorname{rank}[L(a) \mid L(b)])$ of `L-GROUP-ALGEBRA`
is proved for every list of cyclic orders and every pair of algebra
elements, again without the typing premises (`twoblockState_k_closed`,
`ConstructorRankTyped.lean`); and the `A-CONCAT` display retains every
natural row for well-formed factors and typed blocks and representatives
(`concatState_rows_length`, `lean/CodeCalculus/ConcatRetention.lean`), so $k = k_O$ holds there with no further hypothesis
(`concatState_k_closed`). The independence of the natural rows of one
sector (`vecIndep_concat`) is the argument above made explicit. The
overlap parities with the representatives of the opposite sector, taken
copy by copy, vanish on every inner row of the sector and send the lift of
an outer row to its vector over the block labels, so a vanishing
combination has a vanishing combination of outer rows, and its outer
coefficients are zero by I2 of the outer state. What is left is a
vanishing combination of inner rows. Its projection onto one copy is a
combination of the inner rows of that copy, and its coefficients are zero
by I2 of the inner state. The closed form for $k$ of `L-HGP` is proved in
`lean/CodeCalculus/ClosedK.lean` (`hgpState_k_closed`) from the ranks of
the two natural matrices (`hgp_rankX`, `hgp_rankZ`), which were axioms
until 2026-11-24 and are theorems since (`AXIOMS.md`). The Lean proof
computes each rank by rank and nullity over one block of qubits, from the
rank of a family of tensors and from row rank equals column rank. The
derivation above computes the left kernel instead.
`OBL-WELL-FORMEDNESS-PRESERVATION` are discharged by this section for the
four admitted constructors; §4.35 discharges them for the other five. ∎

## 4.35 The five later constructors: output well-formedness and the parameter bookkeeping (`OBL-WELL-FORMEDNESS-PRESERVATION`, constructor instances)

Dated hand derivation, 2026-11-11. Evidence, not a
machine-checked proof. It covers the five constructors admitted as
`transition-defined` on this date (`A-PRODUCT`, `A-DOUBLE`, `L-BALANCED`,
`L-TANNER`, `L-TILE`; §2 cards). Each lists natural rows and displays their
retained display, so by the claim of §4.34 the output is well-formed as
soon as the natural rows of the two sectors have pairwise even overlap,
and $n$ is the number of labels of the card. What remains per constructor
is that overlap, which is derived for `A-PRODUCT` and `L-BALANCED` and is
an applicability premise for `A-DOUBLE`, `L-TANNER`, and `L-TILE`, and the
bookkeeping of $k$.

**`A-PRODUCT`.** Read a well-formed factor $F$ as the chain complex
$F_2 \to F_1 \to F_0$ over $\mathbb{F}_2$, with $F_2$ spanned by the
displayed $Z$-rows, $F_1$ by the qubits, and $F_0$ by the displayed
$X$-rows. The map $\partial_2^F$ sends a $Z$-row to the sum of the qubits of
its support, and $\partial_1^F$ sends a qubit to the sum of the $X$-rows that
contain it. Then $\partial_1^F \partial_2^F$ sends a $Z$-row $z$ to the sum
over the $X$-rows $x$ of the overlap parity of $x$ and $z$, which is $0$ by
I1. The tensor product $T = A \otimes B$ has
$T_d = \bigoplus_{p + q = d} A_p \otimes B_q$ and differential
$\partial(u \otimes v) = \partial u \otimes v + u \otimes \partial v$, and
$\partial \partial (u \otimes v) = 2 (\partial u \otimes \partial v) = 0$
over $\mathbb{F}_2$. The card's qubits are the basis of $T_2$ in the order
$A_2 \otimes B_0$, $A_1 \otimes B_1$, $A_0 \otimes B_2$; its natural
$X$-rows are indexed by the basis of $T_1$ in the order $A_1 \otimes B_0$,
$A_0 \otimes B_1$, the row of a basis element $c$ being the set of basis
elements $t$ of $T_2$ with $c$ in $\partial t$; and its natural $Z$-rows
are indexed by the basis of $T_3$ in the order $A_2 \otimes B_1$,
$A_1 \otimes B_2$, the row of $e$ being the support of $\partial e$.
Unfolding $\partial$ on each of the four index families gives the supports
of the card. The overlap parity of the $X$-row of $c$ and the $Z$-row of
$e$ is the coefficient of $c$ in $\partial \partial e$, which is $0$. Hence
the output is well-formed, with
$n = \dim T_2 = m_Z^A m_X^B + n_A n_B + m_X^A m_Z^B$.

For $k$, write $h_d(C)$ for the dimension of the degree-$d$ homology of a
finite complex $C$ over $\mathbb{F}_2$. The retained display spans the
natural row spaces, so
$k = n - \mathrm{rank}(\partial_2^T) - \mathrm{rank}(\partial_3^T) = h_2(T)$.
The Künneth formula over a field gives
$h_2(T) = h_2(A) h_0(B) + h_1(A) h_1(B) + h_0(A) h_2(B)$. A derivation in
this setting: a finite complex over a field is a direct sum of complexes
of two kinds, a single copy of the field with zero differential and two
copies in adjacent degrees joined by the identity (in each degree choose a
complement of the cycles, and inside the cycles a complement of the
boundaries); the tensor product distributes over direct sums; the product
of two summands of the first kind is of the first kind, in the sum of the
two degrees; and a product with a summand of the second kind has zero
homology, because it is two copies of the other factor joined by the
identity. Counting the summands of the first kind gives the formula. For a
well-formed factor $F$, $h_2(F) = \dim \ker \partial_2^F = 0$ because the
displayed $Z$-rows are independent (I2), $h_0(F) = m_X^F - \mathrm{rank}(\partial_1^F) = 0$
because the displayed $X$-rows are independent, and $h_1(F) = k_F$. So
$k = k_A k_B$. ∎

*Dependence on the display.* Replacing the display of a factor by another
display of the same code is an invertible change of basis of $F_2$ and of
$F_0$ that commutes with the differentials. It induces an isomorphism of
the product complexes, which acts on the summands $A_2 \otimes B_0$ and
$A_0 \otimes B_2$ of $T_2$ by an invertible linear map that is not a
permutation of the basis in general. So $n$ and $k$ do not depend on the
display, while the output code is determined only up to that linear map,
and its distances may depend on the display. This is the dependence on
retained-presentation data recorded at `TAXONOMY.md` §2.13, and it is the
reason the card types the inputs as presented states. Evidence:
`machine/test_constructors.py` checks $n$, $k = k_A k_B$, and the number of
dropped rows on products of the $[[4, 2, 2]]$ and Steane codes, where the
retained display drops rows.

**`A-DOUBLE`.** The commutation of the natural rows is the applicability
premise of the card, so an evaluation has natural rows with pairwise even
overlap, and the output is well-formed with $n = 2 n_C$ by §4.34. The
premise is decidable row pair by row pair. For two displayed rows $r$ and
$r'$ of $C$ and a common qubit $q$, write $\epsilon(q) \in \{0, 1\}$ for the
parity of the number of the two sets $w(r)$ and $w(r')$ that contain $q$.
The rows $(r, t)$ and $(r', t')$ meet exactly at the common qubits $q$ with
$\epsilon(q) = t + t' \bmod 2$, each on one sheet. Without `conjugate`, the
premise is that for every $X$-row $r$ and $Z$-row $r'$ the two counts
$|\{q : \epsilon(q) = 0\}|$ and $|\{q : \epsilon(q) = 1\}|$ are even; their
sum is even by I1 for $C$, so the premise is that the second is even for
every such pair. Under `conjugate`, rows of one sheet keep or swap sectors
together and rows of different sheets of one input sector have opposite
sectors, so the premise is that $|\{q : \epsilon(q) = 0\}|$ is even for
every pair of opposite input sectors and $|\{q : \epsilon(q) = 1\}|$ is even
for every pair of equal input sectors. For the empty wiring $\epsilon = 0$
and both hold; the natural rows are then the display of $C$ on sheet $0$
and, on sheet $1$, the display of $C$ or of its sector swap, on disjoint
qubits, so nothing is dropped and $k = 2 k_C$. For a general wiring $k$ is
the rank bookkeeping of the output. ∎

*The factorization question stays open.* `TAXONOMY.md` §2.16 records the
free $\mathbb{Z}_2$ cover of a two-block code as evidence that the
$n' = 2n$ shape factors through a cover constructor. That cover is the
double of the *natural* rows of the base under the wiring that twists an
incidence when the first exponent wraps. `A-DOUBLE` doubles the *displayed*
rows. The two agree when the natural rows of the base are independent, and
when they are dependent the cover also carries the lifts of the rows the
retained display dropped, so the double's row spaces lie strictly inside
the cover's and its $k$ is larger. `machine/test_constructors.py` records
one instance of each case. So the cover constructor is `L-GROUP-ALGEBRA`
with the larger group, not an instance of this card, and whether
`A-DOUBLE` factors through `A-CONCAT` or a cover constructor under the
§3.8 criteria is not settled here.

**`L-BALANCED`.** Let $P_2 \to P_1 \to P_0$ be the complex of
`hgp(H₁, H₂)`: $P_1$ is spanned by the qubits, $P_0$ by the pairs $(a, j)$,
$P_2$ by the pairs $(i, b)$, $\partial_2 (i, b)$ is the sum of the qubits of
the natural $Z$-row $\zeta(i, b)$, and $\partial_1$ sends a qubit to the sum
of the pairs $(a, j)$ whose natural $X$-row $\xi(a, j)$ contains it, with
$\partial_1 \partial_2 = 0$ by §4.34. The action $g (x, y) = (g x, g^{-1} y)$
permutes each of the three bases. It commutes with both differentials:
by the `L-HGP` card, membership of a qubit in $\xi(a, j)$ or in
$\zeta(i, b)$ is an entry of $H_1$ or of $H_2$ together with an equality of
indices, both of which the action preserves, because $H_1$ is equivariant
under $g$ and $H_2$ under $g^{-1}$. For a space $V$ with a permuted basis,
let $V_G$ be the quotient of $V$ by the span of the elements $v + g v$; the
orbits form a basis of $V_G$, a basis element mapping to its orbit. A
linear map that commutes with the action descends to the quotients, and
the composite of the descended maps is the descent of the composite. So
$\bar\partial_1 \bar\partial_2 = 0$ on $(P_2)_G \to (P_1)_G \to (P_0)_G$.
The card's natural $Z$-row of an orbit is the support of $\bar\partial_2$
of that orbit, computed on its least pair, and the card's natural $X$-row
of an orbit $c$ is the set of qubit orbits $o$ with $c$ in
$\bar\partial_1 o$, computed on the least pair of $o$; both are independent
of the representative because the maps descend. The overlap parity of the
$X$-row of $c$ and the $Z$-row of $e$ is the coefficient of $c$ in
$\bar\partial_1 \bar\partial_2 e$, which is $0$. Hence the output is
well-formed, and $n$ is the number of orbits on the pairs of column indices
plus the number on the pairs of row indices. When the action on both
families of pairs is free, $n = (n_1 n_2 + m_1 m_2) / |G|$. Over the trivial
group every orbit is a single pair, the orders of the card are the index
orders of the `L-HGP` card, and the rows are the natural rows of
`hgp(H₁, H₂)`. No closed form for $k$ is claimed. ∎ Evidence: the tests
compare the trivial-group balanced product with the hypergraph product
state for state, and on two cyclic repetition matrices of length $L$ with
the cyclic shift acting on both they find $n = 2L$ and the $k$ of
`twoblock` over $\mathbb{Z}_L$ with $a = b = 1 + x$.

The construction is the balanced product named at `TAXONOMY.md` §3.4,
initially restricted on 2026-11-11 to two-term factors and finite abelian groups
and generalized on 2026-11-22 to finite nonabelian groups (§4.44). No source
derivation is reproduced or relied on: the well-formedness argument above
is self-contained. Over $\mathbb{F}_2$
the quotient $V_G$ is taken as defined above for every action; for an
action that is not free, an orbit sum can vanish in the descended maps,
and the output is still a well-formed state.

**`L-TANNER`.** The commutation of the natural rows is the applicability
premise, so the output is well-formed with the $n$ of the input by §4.34.
A sufficient condition for the premise covers the tensor local codes of
quantum Tanner constructions. Let $C_A \subseteq \mathbb{F}_2^{\Delta_A}$
and $C_B \subseteq \mathbb{F}_2^{\Delta_B}$ be classical codes, let
$w_X = w_Z = \Delta_A \Delta_B$ with positions read as a grid of pairs
$(\alpha, \beta)$, let the rows of $\Lambda_Z$ span $C_A \otimes C_B$, and
let the rows of $\Lambda_X$ span $C_A^{\perp} \otimes C_B^{\perp}$. Suppose
that for every vertex $u$ of the $X$ class and $v$ of the $Z$ class the
qubits common to the two embeddings are either none, or a full grid line
of both: the positions $(\alpha, \beta)$ with one fixed $\alpha$ in both
embeddings, matched at equal $\beta$, or the positions with one fixed
$\beta$ in both, matched at equal $\alpha$. On a line with fixed $\alpha$,
a codeword of $C_A \otimes C_B$ restricts to a codeword of $C_B$ and a
codeword of $C_A^{\perp} \otimes C_B^{\perp}$ to a codeword of
$C_B^{\perp}$, so the two restrictions have even overlap; likewise with
$C_A$ on a line with fixed $\beta$. So every natural $X$-row and natural
$Z$-row have even overlap, and the premise holds. The condition is
sufficient and is not a premise of the card: the card checks the overlap
itself. $k$ is the rank bookkeeping of the output. ∎ Evidence: the tests
build the $[[18, 2, 3]]$ toric code from weight-four local checks on stars
and faces.

**`L-TILE`.** The commutation of the natural rows is the applicability
premise, so the output is well-formed by §4.34, and $n$ is the number of
site classes by construction. The support rule of the card is the image of
the local row under the map that sends a local qubit to its site class,
taken over $\mathbb{F}_2$: a class that receives an even number of the
row's qubits is not in the support. A check imposed by two placements, or a
row whose image is empty, lies in the span of the rows kept before it and
is dropped by the retained display. $k$ is the rank bookkeeping of the
output. ∎ Evidence: the tests assemble the $[[9, 1, 3]]$ rotated surface
code from four tiles and eight placements, remove a boundary check, and
identify the sites of two copies of a four-qubit tile.

**Distances.** As for the four constructors of §4.34: no constructor
computes or asserts a distance, a constructed state's ledger starts at
$[0, +\infty)$, and endpoints move only on supplied, sourced bounds and
validated witnesses (`JUDGMENT_LAYER.md` §2g). Distance statements for
balanced products, quantum Tanner codes, and tensor products exist in the
literature under expansion or other hypotheses; none is a cell here, and
none of those hypotheses is an input of a transition.

**What this does not settle.** A closed form for $k$ of `L-BALANCED`,
`L-TANNER`, `L-TILE`, or a twisted `A-DOUBLE`; nonabelian group actions;
product structures other than the CSS tensor product; local codes that
vary from vertex to vertex; the factorization question of `TAXONOMY.md`
§2.16; and any distance formula. The Lean mechanization is
partial. `lean/CodeCalculus/Term.lean` and `Eval.lean` carry the five
productions and their `EvalExpr` rules, with the state updates in
`Constructors.lean`; a wiring is a list keyed by displayed identifier, and
the orbits of `L-BALANCED` are computed from the group elements. Proved in
Lean (`ConstructorAssembly.lean`): $n$ for the five; the pairwise even
overlap for `A-PRODUCT` on every pair of well-formed factors, so its
output well-formedness holds with no hypothesis (`evalExpr_product_wf`);
and output well-formedness for `A-DOUBLE`, `L-TANNER`, and `L-TILE`, whose
rules carry the overlap as a premise. Also proved (`ConstructorRank.lean`): $k = 2 k_C$ for the empty wiring of `A-DOUBLE`,
for every factor with a repeat-free namespace and both values of the
conjugation flag (`doubleState_empty_k`). Also proved (`BalancedOverlap.lean`): the pairwise even overlap for `L-BALANCED` on
every typed input (`balanced_naturalOrthogonal`), so its output
well-formedness holds with no hypothesis (`evalExpr_balanced_wellFormed`).
The proof is the argument above in counting form. The action of an
exponent tuple composes and inverts, the matrices are invariant under it,
and the least pair of an orbit is the same for every pair of the orbit.
For an orbit $c$ of the pairs $(a, j)$ and a pair $(i, b)$, the left
qubits and the right qubits each contribute to the overlap the number of
pairs $(a, j)$ in $c$ with $H_1[a, i] = 1$ and $H_2[b, j] = 1$, so the
overlap is even. For $k$ of `L-BALANCED`, `L-TANNER`, and `L-TILE`
(`ConstructorRankNatural.lean`), the rank bookkeeping is stated against
the inputs: $k$ is $n$ minus the ranks of the two matrices of natural
rows, written out row by row (`balancedState_k_closed`,
`tannerState_k_closed`, `tileState_k_closed`). These are instances of
`stateK_constructedState` and are not formulas in the parameters of the
inputs; no such formula is claimed above. For `L-TANNER` and `L-TILE` the
bookkeeping gives the counting bound, which is proved in Lean: $k$ is at
least $n$ minus the number of natural rows of the two sectors
(`tannerState_k_ge`, `tileState_k_ge`), with equality iff the natural rows
of each sector are independent (`tannerState_k_of_indep`,
`tileState_k_of_indep`, `tannerState_k_eq_counting_iff`,
`tileState_k_eq_counting_iff`). For `L-TANNER` the number of natural rows of a
sector is the number of vertices of its class times the number of local rows,
and for `L-TILE` it is the number of local rows that are not removed. For
`L-TANNER`, the local-code rank bound
$n \le k + |V_X|\,\mathrm{rank}(L_X) + |V_Z|\,\mathrm{rank}(L_Z)$
(`tannerState_k_ge_localRank`, `evalExpr_tanner_k_ge_localRank`) is no weaker
(and tighter when a sector with a view has redundant local checks), with exact
equality on vertex-disjoint views (`tannerState_k_of_disjoint_views`,
`evalExpr_tanner_k_of_disjoint_views`). For `L-TANNER`, no closed form for $k$
exists as a function of $n$, $L_X$, $L_Z$, and the two view counts $|V_X|$ and
$|V_Z|$ (`tanner_k_not_determined_by_params`); for `L-TILE`, none exists as a
function of the tile list, the qubit count, the placement count, and the two
kept-row counts (`tile_k_not_determined_by_params`). Each theorem exhibits a
pair of valid evaluations agreeing on those arguments with distinct $k$ (and
the $[[18, 2, 3]]$ toric code of the tests has 18 natural rows on 18 qubits);
closed forms in richer invariants of the views or placements, such as their
intersection pattern, are not excluded. Proved in Lean since
2026-11-24: $k = k_A k_B$ for `A-PRODUCT` (`productState_k_closed` in
`lean/CodeCalculus/ClosedK.lean`), from the ranks of the two natural
matrices (`product_rankX`, `product_rankZ`), which were axioms until that
date (`AXIOMS.md`). The Lean proof counts the dependencies among the
natural rows of each sector and does not use the Künneth formula. Not
proved in Lean: the agreement of
`L-BALANCED` over the trivial group with `L-HGP` beyond one instance; and
the sufficient condition for the commutation premise of `L-TANNER`. Those
stay hand derivations of this section. The constructor instances of
`OBL-WELL-FORMEDNESS-PRESERVATION` are discharged by this section for the
five constructors of this date. ∎

## 4.36 `L-NESTED-CSS`: output well-formedness and the parameter bookkeeping (`OBL-WELL-FORMEDNESS-PRESERVATION`, constructor instance)

Dated hand derivation, 2026-11-13. Evidence, not a
machine-checked proof. It covers `L-NESTED-CSS`, admitted as
`transition-defined` on this date (§2 card).

**Setting.** Let $n \ge 1$ and let $H_X$ and $H_Z$ be binary matrices with
$n$ columns. Write $C_X = \ker H_X$ and $C_Z = \ker H_Z$ for the two
classical codes of length $n$ they check. For a subspace $C$ of
$\mathbb{F}_2^{n}$ write $C^{\perp}$ for its dual, the vectors with even
overlap with every element of $C$, so that $C_X^{\perp}$ is the row space
of $H_X$ and $C_Z^{\perp}$ is the row space of $H_Z$. For a set $V$ of
vectors write $\mathrm{wt}(V)$ for the least weight of an element of $V$,
with $\mathrm{wt}(\emptyset) = +\infty$, and write
$d(C) = \mathrm{wt}(C \setminus \{0\})$ for the minimum distance of a code
$C$. The natural rows of the card are the rows of $H_X$ as $X$-rows and the
rows of $H_Z$ as $Z$-rows.

**The premise is the nesting.** Every row of $H_X$ has even overlap with
every row of $H_Z$ exactly when the row space of $H_Z$ lies in the kernel
of $H_X$, that is, when $C_Z^{\perp} \subseteq C_X$. Taking duals, this is
the same as $C_X^{\perp} \subseteq C_Z$. The premise is decided by
one overlap parity for each pair of a row of $H_X$ and a row of $H_Z$.

**Well-formedness and $n$.** Under the premise the natural rows of the two
sectors have pairwise even overlap, so by the claim of §4.34 the retained
display is a well-formed state on the labels $0, \ldots, n - 1$, and $n$
is the common number of columns.

**The count $k$.** The retained display of a sector spans the natural row
space of that sector (§4.34), so the $X$ rank of the output is
$\mathrm{rank}(H_X) = \dim C_X^{\perp}$ and the $Z$ rank is
$\mathrm{rank}(H_Z) = \dim C_Z^{\perp}$. Hence

$$
k = n - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z) = \dim C_X - \dim C_Z^{\perp} = \dim C_Z - \dim C_X^{\perp},
$$

the dimension of the quotient $C_X / C_Z^{\perp}$, which the nesting makes
a quotient of spaces. ∎

**The sector distances, derived and not admitted as cells.** An $X$-logical
of the output, in the sense of `JUDGMENT_LAYER.md` §2c, is a support with
even overlap with every displayed $Z$-row that lies outside the span of the
displayed $X$-rows. The displayed $Z$-rows span $C_Z^{\perp}$ and the
displayed $X$-rows span $C_X^{\perp}$, so the $X$-logicals are the elements
of $C_Z \setminus C_X^{\perp}$, and likewise the $Z$-logicals are the
elements of $C_X \setminus C_Z^{\perp}$. Therefore

$$
d_X = \mathrm{wt}(C_Z \setminus C_X^{\perp}) \ge d(C_Z), \qquad d_Z = \mathrm{wt}(C_X \setminus C_Z^{\perp}) \ge d(C_X).
$$

Each inequality holds because the set on the left of it is a subset of the
nonzero codewords, and each can be strict, when every codeword of least
weight lies in the dual of the other code. These are statements about the
constructed state. No cell carries them: the constructor computes no
classical distance, and the ledger of the output starts at $[0, +\infty)$
like that of every constructor (`JUDGMENT_LAYER.md` §2g). What the
derivation licenses is the naming of a classical minimum distance as the
source of a supplied lower bound, $d(C_Z)$ for $d_X$ and $d(C_X)$ for
$d_Z$. The supplied value itself is not validated.

**Relation to `L-TANNER`.** The expression
$\mathrm{tanner}(n; H_X, H_Z; \iota, \iota)$, with $\iota$ the one-entry
list whose embedding is $(0, \ldots, n - 1)$, lists the same natural rows
in the same order under the same premise, so it has a derivation exactly
when $\mathrm{nested}(H_X, H_Z)$ has one and evaluates to the same state.
The production therefore constructs no state that the admitted expressions
did not already construct. In the other direction the constructor is
generic: a well-formed state on the labels $0, \ldots, n - 1$ whose
identifiers are minted canonically with the $X$-rows first is the value of
$\mathrm{nested}$ on the two matrices of its own display, with no row
dropped, provided each sector displays at least one row.

**What this does not settle.** Any distance cell, and the validation of a
classical distance. Codes given by generator matrices or as abstract
subspaces: the signature of `CONSTRUCTOR_SIGNATURES.md` is
narrowed to parity-check matrices. Whether a production that is an
instance of `L-TANNER` should stay a separate production or become a
derived form is not decided here. The Lean mechanization is partial.
`lean/CodeCalculus/Term.lean` and `Eval.lean` carry the production and its
`EvalExpr` rule, with the state update in `Constructors.lean`. Proved in
Lean (`ConstructorAssembly.lean`): $n$ (`evalExpr_nested_n`) and output
well-formedness (`evalExpr_nested_wf`), the rule carrying the overlap as a
premise. Checked by the kernel on the Steane instance only
(`ConstructorInstances.lean`): agreement with the consumer's state and
equality with the `L-TANNER` expression above. Not in Lean: the closed
form for $k$ read on the classical codes, the two distance inequalities,
and the equality with `L-TANNER` on every input. Evidence: `machine/test_constructors.py`
builds the $[[7, 1, 3]]$ Steane code from the Hamming check matrix, checks
$k$ and both displayed formulas for the sector distances against the
exact-distance oracle on 60 seeded nested pairs (on some of which a sector
distance exceeds the classical minimum distance), checks equality with the
`L-TANNER` expression above on 20 seeded pairs, and rebuilds a
hypergraph-product state from its own display. Agreement is evidence that
the derivation is transcribed as stated, not a proof. The constructor
instance of `OBL-WELL-FORMEDNESS-PRESERVATION` is discharged by this
section for `L-NESTED-CSS`. ∎

## 4.37 Gate-realization judgment rows: codespace preservation and the equal-syndrome weight floor

Dated hand derivation, 2026-11-18. Evidence, not a
machine-checked proof. Source statements: Nelson, Danageozian, Cao, Economou,
and Barnes, *From Syndromes to Computation: A General Framework for Logical
Operations in Quantum Error-Correcting Codes*, arXiv 2610.17612v1 (Theorem 1
and Corollaries 2 and 3), re-derived here for a CSS display so that no cell
rests on the source's appendix proofs. The judgment cells are recorded in
[`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2 and §2h.

**Setting.** Let $C$ be a well-formed state on $n = |Q|$ qubits. Each
displayed row is a sector $\sigma \in \{X, Z\}$ and a support $S \subseteq Q$,
denoting the Pauli operator that applies $\sigma$ on $S$. Write
$\mathcal{S}(C)$ for the stabilizer group these operators generate and
$\mathcal{V}(C)$ for the codespace, the common $+1$ eigenspace of the
displayed rows. For bit vectors $a, b \in \mathbb{F}_2^Q$, write $X(a)$ for
the product of Pauli $X$ over the support of $a$ and $Z(b)$ for the product
of Pauli $Z$ over the support of $b$. Every Pauli operator on $Q$ with a
fourth-root-of-unity phase is $i^t X(a) Z(b)$ for a unique triple
$(t, a, b)$ with $t \in \{0, 1, 2, 3\}$.

**Lemma 1 (stabilizer membership on a CSS display).** *The operator
$i^t X(a) Z(b)$ lies in $\mathcal{S}(C)$ iff $t = 0$, $a \in X$, and
$b \in Z$.*

*Derivation.* The displayed rows commute pairwise by I1, so any product of
displayed rows can be ordered with the $X$-rows first and the $Z$-rows
second. The $X$-rows multiply to $X(a)$ with $a \in X$ the $\mathbb{F}_2$-sum
of their supports, the $Z$-rows to $Z(b)$ with $b \in Z$ likewise, and no
phase factor arises in the product $X(a) Z(b)$. Conversely, each such
$X(a) Z(b)$ with $a \in X$ and $b \in Z$ is a product of displayed rows.
$\square$

In particular $-I \notin \mathcal{S}(C)$, so $\mathcal{V}(C) \neq 0$, and the
phase of any product of displayed CSS rows is determined by `(sector, support)`
without an independent per-row sign field.

**Lemma 2 (fixing the codespace).** *A Pauli operator $P$ with a phase
satisfies $P\psi = \psi$ for every $\psi \in \mathcal{V}(C)$ iff
$P \in \mathcal{S}(C)$.*

*Derivation.* Every element of $\mathcal{S}(C)$ fixes $\mathcal{V}(C)$ by
definition. Conversely, let
$\Pi = \lvert\mathcal{S}(C)\rvert^{-1} \sum_{s \in \mathcal{S}(C)} s$ be the
orthogonal projector onto $\mathcal{V}(C) \neq 0$. From $P\Pi = \Pi$,
$\mathrm{Tr}(P\Pi) = \mathrm{Tr}(\Pi) > 0$, so $\mathrm{Tr}(Ps) \neq 0$ for
some $s \in \mathcal{S}(C)$. A Pauli operator with nonzero trace is a scalar
multiple of the identity, so $P = c s^{-1}$ for a scalar $c$, and $c = 1$
because both $P$ and $s^{-1}$ fix a nonzero vector in $\mathcal{V}(C)$.
$\square$

**Gates and the codespace-preservation predicate $\mathsf{preserves}_U(C)$.**
A *gate* $U$ is specified by a finite list of pairwise commuting Hermitian
Pauli operators $G_1, \dots, G_q$ on $Q$ (the *generators*), signs
$\epsilon_j \in \{+1, -1\}$, and angles $\theta_j \ge 0$, denoting the
unitary

$$
U = \prod_{j=1}^{q} \exp(i\epsilon_j \theta_j G_j).
$$

A gate is an operator parameter of the assertion language, not state data,
and leaves $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ unchanged; no
operation identifier is minted for a logical gate
([`TAXONOMY.md`](TAXONOMY.md) §3.8). The predicate $\mathsf{preserves}_U(C)$
holds when $U$ maps $\mathcal{V}(C)$ into itself. Because $\mathcal{V}(C)$
is determined by $\mathcal{S}(C) = \langle X, Z \rangle$, the carrier of
$\mathsf{preserves}_U$ is `span`.

**Lemma 3 (preservation at $\theta_j = \pi/4$).** *Let $\theta_j = \pi/4$ for
all $1 \le j \le q$. For a displayed row $g$, let
$J(g) = \{j \in \{1,\dots,q\} : G_j \text{ anticommutes with } g\}$ and*

$$
V_g = \prod_{j \in J(g)} i\epsilon_j G_j.
$$

*Then $U^\dagger g U = g V_g$, and $\mathsf{preserves}_U(C)$ holds iff
$V_g \in \mathcal{S}(C)$ for every displayed row $g$.*

*Derivation.*
1. For a single rotation $R = \exp(i\epsilon(\pi/4) G)$, if $G$ commutes with
 $g$ then $R^\dagger g R = g$; if $G$ anticommutes with $g$ then
 $g R = R^\dagger g$, so
 $R^\dagger g R = g R^2 = g \exp(i\epsilon(\pi/2) G) = g(i\epsilon G)$.
2. Because $G_1, \dots, G_q$ commute pairwise, each rotation commutes with
 every factor $i\epsilon_j G_j$. Conjugating $g$ by the rotations in turn
 and applying step 1 at each step gives $U^\dagger g U = g V_g$.
3. $\mathsf{preserves}_U(C)$ holds iff $g U\psi = U\psi$ for every displayed
 row $g$ and every $\psi \in \mathcal{V}(C)$, which by step 2 and
 $U^\dagger g U = g V_g$ is equivalent to $g V_g \psi = \psi$. Since
 $g\psi = \psi$ and $g^2 = I$, this is $V_g \psi = \psi$ for all
 $\psi \in \mathcal{V}(C)$. Because $V_g$ is a Pauli operator with a phase,
 Lemma 2 gives $V_g \in \mathcal{S}(C)$. $\square$

By Lemma 1, the condition $V_g \in \mathcal{S}(C)$ at angle $\pi/4$ is
decidable from the display in polynomial time: two $\mathbb{F}_2$
span-membership checks and one phase check ($t = 0$) per displayed row.

**Carry derivations for $\mathsf{preserves}_U$ across the kernel.**

- *`C-SKIP`.* The state and its codespace are unchanged, so
 $\mathsf{preserves}_U(C)$ carries unchanged.
- *`C-ADD-CHECK` adding row $s$, with child $C'$ and
 $\mathsf{preserves}_U(C)$.* The child codespace is
 $\mathcal{V}(C') = \{\psi \in \mathcal{V}(C) : s\psi = \psi\}$.
 1. *Commuting generators, any angle.* If every $G_j$ commutes with $s$,
 then $U$ commutes with $s$. For $\psi \in \mathcal{V}(C')$,
 $U\psi \in \mathcal{V}(C)$ by $\mathsf{preserves}_U(C)$ and
 $s U\psi = U s\psi = U\psi$, so $U\psi \in \mathcal{V}(C')$ and
 $\mathsf{preserves}_U(C')$ holds at every angle.
 2. *All angles $\pi/4$.* By Lemma 3 applied to $C'$,
 $\mathsf{preserves}_U(C')$ holds iff $V_g \in \mathcal{S}(C')$ for every
 displayed row $g$ of $C'$. The displayed rows of $C'$ are those of $C$
 together with $s$. For every displayed row $g$ of $C$, Lemma 3 on $C$
 gives $V_g \in \mathcal{S}(C) \subseteq \mathcal{S}(C')$. Thus
 $\mathsf{preserves}_U(C')$ holds iff $V_s \in \mathcal{S}(C')$, a single
 stabilizer-membership check at the added row $s$. (When every $G_j$
 commutes with $s$, $J(s) = \varnothing$ and $V_s = I \in \mathcal{S}(C')$,
 recovering branch 1 at $\pi/4$.)
 3. *Anticommuting generator at an angle $\neq \pi/4$.* Decided at every
 rational angle by Corollary 7.1 below, one test at the added row $s$
 (*Angle domain* below). Its reading in a logical frame, where it becomes the source's
 eigenvalue condition, is Corollary 9.1; the logical action of an
 accepted gate and its addressability are Lemmas 10 and 11 and the
 definition after them.
- *`C-DELETE-CHECK` (refutation of carry).* On $Q = \{0, 1\}$ with displayed
 rows $X_0 X_1$ and $Z_0 Z_1$, take $G_1 = X_0$, $G_2 = X_1$ with signs
 $\epsilon_1 = +1$, $\epsilon_2 = -1$ at angle $\pi/4$. The row $Z_0 Z_1$
 anticommutes with both generators, so
 $V_{Z_0 Z_1} = (i X_0)(-i X_1) = X_0 X_1 \in \mathcal{S}(C)$, while
 $X_0 X_1$ commutes with both ($V_{X_0 X_1} = I \in \mathcal{S}(C)$); hence
 $\mathsf{preserves}_U(C)$ holds. Deleting $X_0 X_1$ produces $C'$ with
 $\mathcal{S}(C') = \{I, Z_0 Z_1\}$, so
 $V_{Z_0 Z_1} = X_0 X_1 \notin \mathcal{S}(C')$ and
 $\mathsf{preserves}_U(C')$ is false. Thus $\mathsf{preserves}_U$ does not
 carry across `C-DELETE-CHECK` (Lemma 7 below, re-evaluated over the
 child's remaining rows, decides the child directly at every rational angle; at
 $\pi/4$ it is Lemma 3).
- *`C-DIRECT-SUM`.* Let $\mathsf{preserves}_U(A)$ hold for a gate $U$ whose
 generators are supported on $Q_A$ (acting as the identity on $Q_B$). Because
 $\mathcal{V}(A \oplus B) = \mathcal{V}(A) \otimes \mathcal{V}(B)$ on the
 disjoint union $Q_A \sqcup Q_B$, the operator $U \otimes I_{Q_B}$ maps
 $\mathcal{V}(A \oplus B)$ into itself, so $\mathsf{preserves}_U(A \oplus B)$
 holds.
- *`C-SEQUENCE`.* Composes step by step from the per-primitive cells above.
 $\square$

**Lemma 4 (equal-syndrome generator weight floor).** *Call a family of
pairwise commuting Hermitian Pauli generators $G_1, \dots, G_q$ ($q \ge 2$)
equal-syndrome on $C$ when all members have one common nonempty syndrome on
the displayed rows of $C$, and nontrivial on $C$ when some product $G_1 G_j$
lies outside $\mathcal{S}(C)$ up to sign. Write
$w_{\max} = \max_{1 \le j \le q} \mathrm{wt}(G_j)$ and let $\omega(C)$ be the
least $w_{\max}$ over nontrivial equal-syndrome families on $C$ ($+\infty$ if
none exists). Then at every well-formed state $C$,*

$$
\omega(C) \ge \lceil d(C)/2 \rceil.
$$

*Derivation.* Take $j$ such that $L = G_1 G_j$ is not in $\mathcal{S}(C)$ up
to sign, and write $L = i^t X(a) Z(b)$. Because $G_1$ and $G_j$ have the same
syndrome on every displayed row, $L$ commutes with every displayed row: $a$
has even overlap with every displayed $Z$-row and $b$ has even overlap with
every displayed $X$-row. By Lemma 1, since $L$ is not in $\mathcal{S}(C)$ up
to sign, either $a \notin X$ or $b \notin Z$. In the first case $a$ is an
$X$-logical of $C$, so $\lvert a\rvert \ge d_X(C) \ge d(C)$; in the second
case $b$ is a $Z$-logical of $C$, so $\lvert b\rvert \ge d_Z(C) \ge d(C)$.
Hence $\mathrm{wt}(L) = \lvert a \cup b\rvert \ge \max(\lvert a\rvert, \lvert b\rvert) \ge d(C)$.
By subadditivity of Pauli weight under multiplication,
$\mathrm{wt}(L) \le \mathrm{wt}(G_1) + \mathrm{wt}(G_j) \le 2 w_{\max}$, so
$w_{\max} \ge \lceil d(C)/2 \rceil$. Taking the minimum over all nontrivial
equal-syndrome families on $C$ gives $\omega(C) \ge \lceil d(C)/2 \rceil$
(including when $k = 0$ and $d(C) = +\infty$, where no nontrivial
equal-syndrome family exists and $\omega(C) = +\infty$). $\square$

**Transport by weakening (and refutation of parent-value substitution).**
If the full-distance interval at state $C$ has sound lower endpoint
$\ell = L_d \le d(C)$, then because $\ell \mapsto \lceil \ell/2 \rceil$ is
nondecreasing on $\mathbb{N} \cup \{+\infty\}$, Lemma 4 implies
$\omega(C) \ge \lceil L_d/2 \rceil$. This bound is re-read at each state from
that state's carried lower endpoint $L_d$: it is unchanged across `C-SKIP`,
does not decrease across `C-ADD-CHECK` ($L_d' \ge L_d$), recomputes from
$\min(L_d^A, L_d^B)$ across `C-DIRECT-SUM`, and weakens to
$\lceil L_d'/2 \rceil$ across `C-DELETE-CHECK` (where $L_d'$ resets to $0$
unpriced or moves to $\min(L_d, w_{\mathrm{del}}, w_{\mathrm{exp}})$ priced).

The parent's value of the floor cannot be substituted into the child across
`C-DELETE-CHECK`. On the nine-qubit Shor code ($Q = \{0,\dots,8\}$, $Z$-rows
$\{0,1\},\{1,2\},\{3,4\},\{4,5\},\{6,7\},\{7,8\}$, $X$-rows
$\{0,1,2,3,4,5\},\{3,4,5,6,7,8\}$), $d(C) = 3$ and the floor is
$\lceil 3/2 \rceil = 2$. Deleting the first $X$-row $\{0,1,2,3,4,5\}$ produces
a child $C'$ in which $G_1 = Z_3$ and $G_2 = Z_6$ both anticommute with the
sole remaining $X$-row $\{3,4,5,6,7,8\}$ and commute with every $Z$-row, while
$G_1 G_2 = Z_3 Z_6$ lies outside $\mathcal{S}(C')$ up to sign. Thus
$\{Z_3, Z_6\}$ is a nontrivial equal-syndrome family on $C'$ with
$w_{\max} = 1 < 2$, matching the child's own weakened floor
$\lceil d(C')/2 \rceil = \lceil 1/2 \rceil = 1$.

**Frame-reading extension (`stdCSS-3` / `v0.3.2`).** Dated hand derivation,
2026-11-26. Evidence, not a machine-checked proof. Lemmas 5–7 decide
$\mathsf{preserves}_U$ from the display alone at every angle in the domain
of the *Angle domain* paragraph below. Lemmas 8–11
read the logical-witness field $\mathsf{log}$ of
[`STATE_MODEL.md`](STATE_MODEL.md) §1a as a *frame*: a parameter supplied
with the state, read through the group of Lemma 8, like the gate. The frame
is not state data and no part of $C$ changes. The judgment rows are
[`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2h, Rows C–F.

*Notation.* For $T \subseteq \{1, \dots, q\}$ write
$P_T = \prod_{j \in T} G_j$, with $P_\varnothing = I$. Because the
generators commute pairwise and square to $I$, each $P_T$ is a Hermitian
Pauli operator and $P_T P_{T'} = P_{T \triangle T'}$. For a set $J$ of
indices and a sign pattern $l \in \{\pm 1\}^J$ write
$l^T = \prod_{j \in T} l_j$ and
$\Phi_J(l) = \sum_{j \in J} \epsilon_j \theta_j l_j$. For a Pauli operator
$P$, let $J(P)$ be the set of $j$ with $G_j$ anticommuting with $P$, and

$$
W_P = \prod_{j \in J(P)} \exp(2 i \epsilon_j \theta_j G_j).
$$

A *stabilizer group* in this section is a group $\mathcal{S}^*$ of pairwise
commuting Hermitian Pauli operators with $-I \notin \mathcal{S}^*$, and its
codespace $\mathcal{V}^*$ is the common $+1$ eigenspace. The projector
$\lvert\mathcal{S}^*\rvert^{-1} \sum_{s \in \mathcal{S}^*} s$ has trace
$2^n / \lvert\mathcal{S}^*\rvert > 0$, since every element other than $I$ is
traceless, so $\mathcal{V}^* \neq 0$. The derivation of Lemma 2 uses only
these two properties, so Lemma 2 holds for every stabilizer group.

**Lemma 5 (conjugation at every angle).** *For every Pauli operator $P$,
$U^\dagger P U = P W_P$. When every angle is $\pi/4$, $W_P = V_P$.*

*Derivation.* If $G$ anticommutes with $P$ then
$P \exp(i\alpha G) = \exp(-i\alpha G) P$; if it commutes, the two factors
commute. Write $U = U_c U_a$, with $U_a$ the product of the rotations indexed
by $J(P)$ and $U_c$ the product of the others; the factors commute. Then
$U^\dagger P U = U_a^\dagger U_c^\dagger P U_c U_a = U_a^\dagger P U_a
= P U_a^2 = P W_P$. At angle $\pi/4$,
$\exp(i\epsilon_j(\pi/2)G_j) = i\epsilon_j G_j$, so $W_P = V_P$, which is
step 2 of Lemma 3. $\square$

**Lemma 6 (realized sign patterns).** *Let $\mathcal{S}^*$ be a stabilizer
group with codespace $\mathcal{V}^*$ and let $J \subseteq \{1, \dots, q\}$.
Let $K$ be the set of $T \subseteq J$ such that $c_T P_T \in \mathcal{S}^*$
for a sign $c_T \in \{\pm 1\}$. For $l \in \{\pm 1\}^J$ let
$E_l = \prod_{j \in J} (I + l_j G_j)/2$, the projector onto the joint
eigenspace of $(G_j)_{j \in J}$ with eigenvalues $l$. Then
$E_l \mathcal{V}^* \neq 0$ iff $l$ lies in*

$$
\Lambda(\mathcal{S}^*, J) = \{\, l \in \{\pm 1\}^J : l^T = c_T \text{ for every } T \in K \,\}.
$$

*Consequently, for every function $f$ on sign patterns, the operator
$\sum_l f(l) E_l$ acts on $\mathcal{V}^*$ as the scalar $z$ iff $f(l) = z$
for every $l \in \Lambda(\mathcal{S}^*, J)$.*

*Derivation.* Write $\Pi^*$ for the projector onto $\mathcal{V}^*$.

1. *Only if.* Let $\psi \in \mathcal{V}^*$ with $\phi = E_l\psi \neq 0$, and
 let $T \in K$. Then $P_T\psi = c_T\psi$, and $P_T$ commutes with $E_l$, so
 $P_T\phi = c_T\phi$. Since $\phi$ lies in the joint eigenspace,
 $P_T\phi = l^T\phi$. Hence $l^T = c_T$.
2. *If.* Expand $E_l = 2^{-\lvert J\rvert} \sum_{T \subseteq J} l^T P_T$. If
 $P_T$ anticommutes with some $s \in \mathcal{S}^*$, then
 $\Pi^* P_T \Pi^* = \Pi^* s P_T \Pi^* = -\Pi^* P_T s \Pi^* = -\Pi^* P_T \Pi^*$,
 so the term vanishes. The remaining $T$ form a subgroup $N$ of the subsets
 of $J$ under $\triangle$, each $P_T$ with $T \in N$ commutes with $\Pi^*$,
 and $T \mapsto l^T P_T$ is a homomorphism on $N$. Hence
 $\Pi^* E_l \Pi^* = 2^{-\lvert J\rvert} \lvert N\rvert \Pi_l$, where $\Pi_l$
 is the projector onto the common $+1$ eigenspace of the group
 $\mathcal{G}_l$ of commuting Hermitian Pauli operators generated by
 $\mathcal{S}^*$ and the $l^T P_T$ with $T \in N$. An element
 $l^T P_T s$ of $\mathcal{G}_l$ equals $-I$ only if $c P_T \in \mathcal{S}^*$
 for $c = -l^T$, that is $T \in K$ with $c_T \neq l^T$. So for
 $l \in \Lambda(\mathcal{S}^*, J)$, $-I \notin \mathcal{G}_l$, $\Pi_l \neq 0$
 as for any stabilizer group, and
 $\lVert E_l \Pi^* \psi \rVert^2 = \langle \psi, \Pi^* E_l \Pi^* \psi \rangle > 0$
 for some $\psi$.
3. *Scalar.* The ranges of the $E_l$ are orthogonal and the $E_l$ sum to
 $I$, so $\sum_l f(l) E_l \psi = z \psi$ for every $\psi \in \mathcal{V}^*$
 iff $(f(l) - z) E_l \Pi^* = 0$ for every $l$, which by steps 1 and 2 is
 $f(l) = z$ on $\Lambda(\mathcal{S}^*, J)$. $\square$

$K$ is a subgroup and $T \mapsto c_T$ is a character on it, so
$\Lambda(\mathcal{S}^*, J)$ is a coset of $\{l : l^T = 1 \text{ for } T \in K\}$,
nonempty because $\mathcal{V}^* \neq 0$. $K$ and the signs $c_T$ are read
off by the membership tests of Lemma 1, or of Lemma 8 for a frame group. The
tests below range over at most $2^{\lvert J\rvert}$ patterns and find $K$
by at most $2^{\lvert J\rvert}$ membership tests: they are polynomial in the
display for a fixed number of generators, and exponential in the number of
generators that anticommute with the row tested.

**Angle domain.** As mathematics, the conditions of Lemmas 7–11 —
$\Phi(l) \in \pi\mathbb{Z}$, $\exp(i\Phi(l)) = z$, and
$\exp(2i\Phi(l)) = \eta$ — are exact for every real $\theta_j \ge 0$. As
decision procedures, which is how the cells of
[`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2h use them, they are stated for
*rational angles*: $\theta_j = a_j\pi$ with $a_j \in \mathbb{Q}$,
$a_j \ge 0$. Then $\Phi_J(l) = r_J(l)\,\pi$ with
$r_J(l) = \sum_{j \in J} \epsilon_j l_j a_j \in \mathbb{Q}$, and

- $\Phi_J(l) \in \pi\mathbb{Z}$ iff $r_J(l)$ is an integer;
- $\exp(2i\Phi_J(l)) = 1$ iff $r_J(l) \in \mathbb{Z}$, and $= -1$ iff
 $r_J(l) \in \tfrac12 + \mathbb{Z}$;
- $\exp(i\Phi(l))$ is the root of unity $\exp(i\pi r)$ named by
 $r = r(l) \bmod 2$, so the scalar $z$ of Lemma 10 is named by a rational
 in $[0, 2)$.

Each test is exact arithmetic on rationals, with no square root and no
floating-point tolerance. For a gate whose angles are not all rational, no
decision procedure is admitted and the cells that rely on one are
`not yet defined`; the cells that carry unconditionally (every generator
commuting with the added row, `C-SKIP`, `C-DIRECT-SUM`, and the counterexamples
that refute carry) do not depend on the angle domain. The angle $\pi/4$ of
Lemma 3 and case 1 of Lemma 11 is rational.

**Lemma 7 (preservation at every angle).** *$\mathsf{preserves}_U(C)$ holds
iff, for every displayed row $g$, $\Phi_{J(g)}(l) \in \pi\mathbb{Z}$ for
every $l \in \Lambda(\mathcal{S}(C), J(g))$.*

*Derivation.* As in step 3 of Lemma 3, with Lemma 5 in place of step 2,
$\mathsf{preserves}_U(C)$ holds iff $W_g\psi = \psi$ for every displayed row
$g$ and every $\psi \in \mathcal{V}(C)$. The operator $W_g$ is
$\sum_l \exp(2i\Phi_{J(g)}(l)) E_l$ over the generators indexed by $J(g)$,
so by Lemma 6 with $z = 1$ the condition is $\exp(2i\Phi_{J(g)}(l)) = 1$,
that is $\Phi_{J(g)}(l) \in \pi\mathbb{Z}$, on
$\Lambda(\mathcal{S}(C), J(g))$. $\square$

Lemmas 3 and 7 decide one predicate, so at $\pi/4$ their tests agree.

**Corollary 7.1 (the `C-ADD-CHECK` cell at every angle).** *Let
$\mathsf{preserves}_U(C)$ hold and let $C'$ add the row $s$. Then
$\mathsf{preserves}_U(C')$ holds iff $\Phi_{J(s)}(l) \in \pi\mathbb{Z}$ for
every $l \in \Lambda(\mathcal{S}(C'), J(s))$.*

*Derivation.* Apply Lemma 7 at $C'$, whose rows are those of $C$ and $s$.
For a row $g$ of $C$, Lemma 7 at $C$ gives $W_g\psi = \psi$ on
$\mathcal{V}(C) \supseteq \mathcal{V}(C')$. Only the row $s$ remains.
$\square$

When $J(s) = \varnothing$ the only pattern is empty and $\Phi = 0$, which is
branch 1 above; at $\pi/4$ the test agrees with branch 2. Every $T \in K$
has $\lvert T\rvert$ even, because $P_T$ with $\lvert T\rvert$ odd
anticommutes with $s \in \mathcal{S}(C')$, so $\Lambda(\mathcal{S}(C'), J(s))$
is closed under $l \mapsto -l$. On the two-qubit code with row $Z_0Z_1$,
adding $X_0X_1$ under $G_1 = Z_0$, $G_2 = Z_1$: since $Z_0Z_1 \in \mathcal{S}(C')$,
the realized patterns are $\pm(1, 1)$, and the cell reads
$\epsilon_1\theta_1 + \epsilon_2\theta_2 \in \pi\mathbb{Z}$, which holds at
every angle $\theta_1 = \theta_2$ when $\epsilon = (+1, -1)$.

**The frame.** Let $F$ be a logical-witness field well formed on $C$ (W1
and W2 of [`STATE_MODEL.md`](STATE_MODEL.md) §1a), with entries
$e = (v_e, \sigma_e, \varepsilon_e)$, and write $f_e$ for the Pauli operator
that applies $\sigma_e$ on $v_e$. The frame is *consistent* on $C$ when

- **(F1)** every $X$-entry and every $Z$-entry have even overlap, so the
 $f_e$ commute pairwise, and
- **(F2)** for each sector $\sigma$ and every set $E$ of $\sigma$-entries
 whose vectors sum into the span of the displayed $\sigma$-rows,
 $\prod_{e \in E} \varepsilon_e = +1$.

The *frame group* $\mathcal{S}_F(C)$ is generated by $\mathcal{S}(C)$ and the
operators $\varepsilon_e f_e$. The *frame sector* $\mathcal{V}_F(C)$ is the
set of $\psi \in \mathcal{V}(C)$ with $f_e\psi = \varepsilon_e\psi$ for every
entry, the common $+1$ eigenspace of $\mathcal{S}_F(C)$. For
$\eta \in \{\pm 1\}^F$, $F^\eta$ is $F$ with the eigenvalues replaced by
$\eta$.

**Lemma 8 (the frame group).** *If $F$ is consistent on $C$, then
$\mathcal{S}_F(C)$ is a stabilizer group, $\mathcal{V}_F(C) \neq 0$, and
$i^t X(a) Z(b) \in \mathcal{S}_F(C)$ iff $a = r_X + \sum_{e \in E_X} v_e$
and $b = r_Z + \sum_{e \in E_Z} v_e$ for some $r_X \in X$, $r_Z \in Z$, a set
$E_X$ of $X$-entries, and a set $E_Z$ of $Z$-entries, with
$i^t = \prod_{e \in E_X \cup E_Z} \varepsilon_e$; this product does not
depend on the choice of the sets. If $F$ is not consistent,
$\mathcal{V}_F(C) = 0$. For every $F$ satisfying F1, $\mathcal{V}(C)$ is the
orthogonal direct sum of the sectors $\mathcal{V}_{F^\eta}(C)$ over the
$\eta$ with $F^\eta$ consistent.*

*Derivation.*

1. *Commutation.* The displayed rows commute (I1); each $f_e$ commutes with
 every displayed row, since by W1 $v_e$ has even overlap with every row of
 the other sector; and the $f_e$ commute pairwise iff F1 holds. Without F1
 two entries anticommute, no nonzero vector is an eigenvector of both, and
 $\mathcal{V}_F(C) = 0$.
2. *Elements.* Under F1 all generators commute pairwise, so a product of
 them can be reordered with the $X$-type factors first and no sign arises.
 It is $\chi X(a) Z(b)$ with $a$ and $b$ as stated and
 $\chi = \prod_{e \in E_X \cup E_Z} \varepsilon_e$.
3. *Signs.* Such an element is $-I$ iff $a = 0$, $b = 0$, and $\chi = -1$:
 the $X$-entries in $E_X$ sum into $X$, the $Z$-entries in $E_Z$ sum into
 $Z$, and one of the two sector products of eigenvalues is $-1$. That is
 exactly a violation of F2, and every violation of F2 gives $-I$ this way.
 Under F1 and F2 the group is a stabilizer group, so
 $\mathcal{V}_F(C) \neq 0$, and two expressions of one $a$ (or $b$) differ by
 a relation whose eigenvalue product is $+1$, so $\chi$ is well defined.
 Without F2, $-I$ lies in the group and $\mathcal{V}_F(C) = 0$.
4. *Decomposition.* Under F1 the $f_e$ are commuting involutions that
 preserve $\mathcal{V}(C)$, so $\mathcal{V}(C)$ is the orthogonal direct
 sum of their joint eigenspaces, the $\mathcal{V}_{F^\eta}(C)$; by steps 1
 to 3 the nonzero ones are those with $F^\eta$ consistent. $\square$

Lemma 1 is the case $F = \varnothing$. Membership in $\mathcal{S}_F(C)$ is
decided by elimination over $\mathbb{F}_2$ in which every generator carries
one sign bit, and the same elimination decides F2.

**Lemma 9 (frame-sector preservation).** *For $F$ consistent on $C$, the
predicate $\mathsf{preserves}_U(C \mid F)$ asserts that $U$ maps
$\mathcal{V}_F(C)$ into $\mathcal{V}(C)$. It holds iff, for every displayed
row $g$, $\Phi_{J(g)}(l) \in \pi\mathbb{Z}$ for every
$l \in \Lambda(\mathcal{S}_F(C), J(g))$. If $F$ satisfies F1, then
$\mathsf{preserves}_U(C)$ holds iff $\mathsf{preserves}_U(C \mid F^\eta)$
holds for every $\eta$ with $F^\eta$ consistent.*

*Derivation.* For $\psi \in \mathcal{V}_F(C) \subseteq \mathcal{V}(C)$, the
vector $U\psi$ lies in $\mathcal{V}(C)$ iff $gU\psi = U\psi$ for every row
$g$, iff $g W_g \psi = \psi$ by Lemma 5, iff $W_g\psi = \psi$, since
$g\psi = \psi$ and $g^2 = I$. Lemma 6 with $\mathcal{S}^* = \mathcal{S}_F(C)$
and $z = 1$ gives the test. The last claim follows from the decomposition of
Lemma 8 and linearity. $\square$

With $F = \varnothing$, Lemma 9 is Lemma 7. $\mathsf{preserves}_U(C \mid F)$
asserts that $U$ maps the sector into $\mathcal{V}(C)$, not into the sector:
a gate can preserve the codespace and move one sector to another (the
logical $X$ operator on a $Z$-frame does). That the sector is mapped into
itself is a consequence of $\mathsf{phase}_U(C \mid F) = z$ (Lemma 10), and
does not follow from Lemma 9 alone.

**Corollary 9.1 (the `C-ADD-CHECK` cell in a frame; the source's eigenvalue
condition).** *Let $C'$ add the row $s$ to $C$, let $F'$ be the transport of
$F$ across the addition ([`STATE_MODEL.md`](STATE_MODEL.md) §1a), consistent
on $C'$, and let $\mathcal{S}_F(C) \subseteq \mathcal{S}_{F'}(C')$: every
displayed row of $C$, and every entry of $F$ with its eigenvalue, lies in
the child's frame group (decided by Lemma 8). If
$\mathsf{preserves}_U(C \mid F)$ holds, then $\mathsf{preserves}_U(C' \mid F')$
holds iff $\Phi_{J(s)}(l) \in \pi\mathbb{Z}$ for every
$l \in \Lambda(\mathcal{S}_{F'}(C'), J(s))$. Say that $F'$ resolves $J(s)$
when, for a fixed $j_0 \in J(s)$, every product $L_j = G_{j_0} G_j$ with
$j \in J(s)$ has $c_j L_j \in \mathcal{S}_{F'}(C')$ for a sign $c_j$; then
$c_j$ is the eigenvalue $l_j^{(F')}$ of the zero-syndrome operator $L_j$ on
the sector, with $l_{j_0}^{(F')} = 1$, and the test is the single
equation*

$$
\sum_{j \in J(s)} \epsilon_j \theta_j \, l_j^{(F')} \in \pi\mathbb{Z}.
$$

*Derivation.* The inclusion of groups gives
$\mathcal{V}_{F'}(C') \subseteq \mathcal{V}_F(C)$. For $\psi$ in the child's
sector, $U\psi \in \mathcal{V}(C)$ by the hypothesis, so
$U\psi \in \mathcal{V}(C')$ iff $sU\psi = U\psi$, iff $W_s\psi = \psi$ by
Lemma 5; Lemma 6 with $\mathcal{S}^* = \mathcal{S}_{F'}(C')$ gives the test.
In the resolved case the sets $\{j_0, j\}$ lie in $K$, so every realized
pattern has $l_j = l_j^{(F')} l_{j_0}$, and
$\Lambda \subseteq \{l^{(F')}, -l^{(F')}\}$. It is nonempty and, as in
Corollary 7.1, closed under negation, so it is $\{\pm l^{(F')}\}$, and
$\Phi(-l) = -\Phi(l)$. $\square$

This is the source's condition
$\sum_j \epsilon_j \theta_j \ell_j^{(\lambda)} \in \pi\mathbb{Z}$, with the
logical sector $\lambda$ named by the frame. By the last clause of Lemma 9,
the frame-free cell of Corollary 7.1 is its conjunction over every
consistent eigenvalue assignment, which is why that cell needs no frame. A
resolving frame need not exist: when some $L_j$ anticommutes with a row of
$C'$, or has a mixed ($Y$-type) logical part that no commuting set of
single-sector entries reaches, the general form of the test applies. When
$\mathcal{S}_F(C) \not\subseteq \mathcal{S}_{F'}(C')$, which happens when the
transport drops an entry that anticommutes with $s$, drops an entry that
$s$ brings into the span with eigenvalue $-1$, or merges two entries whose
eigenvalues disagree on $C'$, the child's sector is not contained in
the parent's and the parent says nothing about it: the counterexample below
refutes carry, and Lemma 9 at $C'$ decides the child.

On the empty display on two qubits, adding $s = X_0X_1$ under
$G_1 = Z_0$, $G_2 = Z_1$ with signs $(+1, +1)$: the product $Z_0Z_1$ is a
zero-syndrome $Z$-logical of $C'$, and the frame $\{(\{0,1\}, Z, \lambda)\}$
on $C$, which the transport keeps and which $U$ preserves trivially there,
resolves $J(s)$ with $l^{(F')} = (1, \lambda)$. The test reads
$\theta_1 + \lambda\theta_2 \in \pi\mathbb{Z}$: for $\theta_1 = \theta_2$ the
sector $\lambda = -1$ is preserved at every angle, and the sector
$\lambda = +1$ only at $\theta \in (\pi/2)\mathbb{Z}$, which is also when
the frame-free cell carries.

**Lemma 10 (logical action on a frame sector).** *For $F$ consistent on $C$
and a complex number $z$, the predicate $\mathsf{phase}_U(C \mid F) = z$
asserts that $U\psi = z\psi$ for every $\psi \in \mathcal{V}_F(C)$. It holds
iff $\exp(i\Phi(l)) = z$ for every
$l \in \Lambda(\mathcal{S}_F(C), \{1, \dots, q\})$, where
$\Phi = \Phi_{\{1, \dots, q\}}$.*

*Derivation.* $U = \sum_l \exp(i\Phi(l)) E_l$ over all $q$ generators; apply
Lemma 6 with $\mathcal{S}^* = \mathcal{S}_F(C)$. $\square$

$\mathsf{phase}_U(C \mid F) = z$ implies $\mathsf{preserves}_U(C \mid F)$ and
that $U$ maps the sector into itself. When a consistent frame has $k$
entries whose classes are independent within each sector, every sector
is a single line ($\mathcal{S}_F(C)$ has $n$ independent generators), and when
$U$ maps every such sector into itself, the map $\eta \mapsto z_\eta$ over
the consistent $F^\eta$ is the logical action of $U$ in the frame basis: a
diagonal gate.

**Corollary 10.1 (the source's Theorem 1, CSS form).** *Let
$G_1, \dots, G_q$ have one common nonempty syndrome on $C$, and let $F$,
consistent on $C$, resolve $\{1, \dots, q\}$: $c_j G_1 G_j \in \mathcal{S}_F(C)$
with $l_j^{(F)} = c_j$ and $l_1^{(F)} = 1$. Write
$\Phi^{(F)} = \sum_j \epsilon_j \theta_j l_j^{(F)}$. If
$\Phi^{(F)} \in \pi\mathbb{Z}$, then $\mathsf{preserves}_U(C \mid F)$ holds
and $\mathsf{phase}_U(C \mid F) = (-1)^{\Phi^{(F)}/\pi}$. Otherwise
$\mathsf{preserves}_U(C \mid F)$ fails, and so does
$\mathsf{phase}_U(C \mid F) = z$ for every $z$.*

*Derivation.* A product $P_T$ with $\lvert T\rvert$ odd has the common
nonempty syndrome, so it anticommutes with some row and $\pm P_T \notin
\mathcal{S}_F(C)$. Every $T \in K$ therefore has even size, and as in
Corollary 9.1, $\Lambda(\mathcal{S}_F(C), \{1, \dots, q\}) = \{\pm l^{(F)}\}$.
By Lemma 10 the gate is a scalar iff
$\exp(i\Phi^{(F)}) = \exp(-i\Phi^{(F)})$, iff $\Phi^{(F)} \in \pi\mathbb{Z}$,
and the scalar is $\cos\Phi^{(F)}$. Every displayed row $g$ has
$J(g) = \varnothing$ or $J(g) = \{1, \dots, q\}$, and some row has the
latter, so Lemma 9 gives the same condition for
$\mathsf{preserves}_U(C \mid F)$. $\square$

So an equal-syndrome family realizes, on each frame sector it preserves, the
sign $(-1)^{\Phi^{(F)}/\pi}$: a diagonal logical gate. On the $[[4,2,2]]$
code (rows $X^{\otimes 4}$ and $Z^{\otimes 4}$) with $G_1 = Z_0$, $G_2 = Z_2$,
signs $(+1, +1)$ at angle $\pi/2$, and the frame
$\{(\{0, 2\}, Z, \lambda)\}$, $\Phi^{(F)} = (\pi/2)(1 + \lambda)$ and the
phase is $-\lambda$: the gate is $-Z_0 Z_2$, the logical $Z$ operator of
the first logical qubit, up to sign.

**Lemma 11 (logical action by conjugation).** *For an entry $e$ of a frame
well formed on $C$ and a Pauli operator $P$ with a phase, the predicate
$\mathsf{image}_U(C; e) \equiv P$ asserts that $U^\dagger f_e U \psi = P\psi$
for every $\psi \in \mathcal{V}(C)$.*

1. *When every angle is $\pi/4$, it holds iff
 $P^{-1} f_e V_{f_e} \in \mathcal{S}(C)$.*
2. *At every angle, for $\eta \in \{\pm 1\}$,
 $\mathsf{image}_U(C; e) \equiv \eta f_e$ holds iff
 $\exp(2i\Phi_{J(f_e)}(l)) = \eta$ for every
 $l \in \Lambda(\mathcal{S}(C), J(f_e))$.*

*Derivation.* By Lemma 5, $U^\dagger f_e U = f_e W_{f_e}$. In case 1,
$W_{f_e} = V_{f_e}$ is a Pauli operator with a phase, and
$f_e V_{f_e}\psi = P\psi$ for every $\psi \in \mathcal{V}(C)$ iff
$P^{-1} f_e V_{f_e}$ fixes $\mathcal{V}(C)$, iff it lies in $\mathcal{S}(C)$
by Lemma 2; Lemma 1 decides membership. In case 2, since $f_e^2 = I$, the
condition is $W_{f_e}\psi = \eta\psi$ on $\mathcal{V}(C)$, and Lemma 6 with
$z = \eta$ gives the test. $\square$

The predicate reads only the vector of the entry, not its eigenvalue, and
needs no consistency: a frame may hold the $X$- and $Z$-logical of one
logical qubit. When $\mathsf{preserves}_U(C)$ holds, the images of the
entries are the logical action of the accepted gate; at $\pi/4$ that action
is a logical Clifford operation and case 1 determines it on the classes
the frame names. For other pairs of $P$ and angles no decision procedure is
derived here (`open`): away from $\pi/4$ the image of a Pauli operator is in
general not a Pauli operator. On one qubit with no rows,
$U = \exp(i(\pi/4)Z)$ has $\mathsf{image}_U(C; X) \equiv Y$, since
$V_X = iZ$ and $X(iZ) = Y$.

**Addressability.** For a frame $F$ well formed on $C$ and a sub-list
$A \subseteq F$ of *addressed* entries, the predicate
$\mathsf{addresses}_U(C; F, A)$ asserts that $\mathsf{preserves}_U(C)$ holds
and $\mathsf{image}_U(C; e) \equiv f_e$ for every entry $e$ of $F$ outside
$A$. It is decided at every rational angle by Lemma 7 and case 2 of Lemma 11 with
$\eta = +1$. It states that the accepted gate fixes, on the codespace, every
logical operator that $F$ names outside $A$. When the classes of the entries
outside $A$ span a subspace of the logical space on which the commutation
form is nondegenerate, those classes generate the logical operator algebra
of a tensor factor of $\mathcal{V}(C)$, and a gate whose restriction to
$\mathcal{V}(C)$ commutes with that algebra acts on $\mathcal{V}(C)$ as the
identity on that factor: the gate acts on the other logical qubits only,
which is the source's addressability. The frame carries no pairing of
$X$- and $Z$-logicals into qubits, so that reading depends on the choice of
$F$ and $A$; the predicate itself asserts only the stated commutations. On
the $[[4,2,2]]$ code with the frame $X_0X_1, Z_0Z_2, X_0X_2, Z_0Z_1$ (a
logical $X$ and $Z$ for each of the two logical qubits), the gate
$\exp(i\theta Z_0 Z_2)$ addresses the first two entries at every angle, and
not the last two when $\theta \notin \pi\mathbb{Z}$, and
$\exp(i(\pi/4) Z_1 Z_2)$ addresses neither pair alone.

**Carry derivations for Rows C–F.** The transported frame is the one of
[`STATE_MODEL.md`](STATE_MODEL.md) §1a. A frame-indexed predicate is stated
only for a frame consistent on its state (Rows C and D) or well formed on it
(Rows E and F); a cell whose transported frame fails that condition states
nothing at the child.

- *`C-SKIP`.* The state and the frame are unchanged; every row carries.
- *`C-DIRECT-SUM`, $C_1 \oplus C_2$, gate supported on $Q_1$, frame
 $F_1 \oplus F_2$ extended by zero, $A \subseteq F_1$.* The frame group of
 the sum is the product of the factors' frame groups on disjoint qubits, so
 $\mathcal{V}_{F_1 \oplus F_2}(C_1 \oplus C_2) =
 \mathcal{V}_{F_1}(C_1) \otimes \mathcal{V}_{F_2}(C_2)$, consistent iff both
 factors are. $U \otimes I$ maps it into
 $\mathcal{V}(C_1) \otimes \mathcal{V}(C_2)$ (Row C) and acts on it as the
 factor's scalar (Row D).
 $(U \otimes I)^\dagger (f_e \otimes I)(U \otimes I) = U^\dagger f_e U \otimes I$
 for an entry of $F_1$, and $U \otimes I$ commutes with the entries of
 $F_2$ (Row E). Row F follows from Row A's cell and Row E. All four carry.
- *`C-DELETE-CHECK`.* On $Q = \{0, 1, 2\}$ with rows $X_0X_1$ and $Z_0Z_1$,
 frame $\{(\{2\}, Z, +1)\}$, generators $G_1 = X_0X_2$, $G_2 = X_1X_2$,
 signs $(+1, -1)$, angle $\pi/4$: the row $Z_0Z_1$ and the entry $Z_2$ both
 anticommute with $G_1$ and $G_2$, and $V = (iX_0X_2)(-iX_1X_2) = X_0X_1 \in
 \mathcal{S}(C)$, so $\mathsf{preserves}_U(C)$, $\mathsf{preserves}_U(C \mid F)$,
 $\mathsf{image}_U(C; e) \equiv Z_2$, and $\mathsf{addresses}_U(C; F, \varnothing)$
 hold. The realized patterns on $\mathcal{S}_F(C)$ are $\pm(1, 1)$, since
 $G_1 G_2 = X_0X_1$, and $\Phi = 0$ on both, so
 $\mathsf{phase}_U(C \mid F) = 1$. Deleting $X_0X_1$ leaves the frame well
 formed and consistent and unchanged by the transport, and
 $X_0X_1 \notin \mathcal{S}_F(C')$: Lemma 9 at the row $Z_0Z_1$ (the
 pattern $(1, -1)$ is realized and $\Phi = \pi/2$) refutes
 $\mathsf{preserves}_U(C' \mid F)$, hence $\mathsf{phase}_U(C' \mid F) = z$
 for every $z$, and $\mathsf{addresses}_U$; case 1 of Lemma 11 refutes the
 image.
 None of Rows C–F carries; Lemmas 9–11 at the child decide it.
- *`C-ADD-CHECK` adding $s$, transported frame $F'$.* Rows C and D have
 three cases.
 1. *$F'$ not consistent on $C'$.* The predicates are not stated at the
 child, so the cell is `not yet defined`. This happens: on three qubits
 with no rows and frame $\{(\{0\}, Z, +1), (\{1\}, Z, +1), (\{2\}, Z, -1)\}$,
 adding $Z_0Z_1Z_2$ keeps all three entries (no two merge), and their
 vectors now sum into the span with eigenvalue product $-1$, violating F2.
 2. *$F'$ consistent, $\mathcal{S}_F(C) \not\subseteq \mathcal{S}_{F'}(C')$.*
 Neither row carries `[false]`, by the counterexample below; Lemmas 9 and
 10 at the child decide it.
 3. *$F'$ consistent, $\mathcal{S}_F(C) \subseteq \mathcal{S}_{F'}(C')$.*
 Row C carries iff the test of Corollary 9.1 (for rational angles). Row D
 carries with the same $z$, because $\mathcal{V}_{F'}(C') \subseteq
 \mathcal{V}_F(C)$ and a scalar restricts to a subspace.

 The counterexample of case 2: on one qubit with no rows and frame
 $\{(\{0\}, Z, +1)\}$, $U = \exp(i(\pi/4) Z_0)$ acts on the sector
 $\lvert 0\rangle$ as $\exp(i\pi/4)$ and maps it into $\mathcal{V}(C)$, the
 whole space; adding $X_0$ drops the entry, the child's sector is
 $\mathcal{V}(C') = \lvert +\rangle$, and $U$ maps $\lvert +\rangle$ outside
 it. Row E: carries for every entry that the transport keeps, because
 $\mathcal{V}(C') \subseteq \mathcal{V}(C)$; a dropped entry is not stated
 at the child. Row F: the commutations carry for the kept entries outside
 $A$ as in Row E, and the preservation conjunct is Row A's cell, so
 $\mathsf{addresses}_U(C'; F', A \cap F')$ holds iff the test of
 Corollary 7.1.
- *`C-SEQUENCE`.* Composes step by step from the cells above.

None of Rows C–F modifies $C$, a distance interval, or the frame: each reads
them.

**Evidence.** `machine/experiments/gate_realization_rows.py` and
`machine/test_gate_realization_rows.py` check Lemmas 1, 3, and 4 and the
`C-ADD-CHECK` and `C-DELETE-CHECK` cells against a state-vector rotation
oracle and an exact-distance oracle across the two named counterexamples and a
seeded sweep (seed 452). For the frame-reading extension the same files check Lemmas 6–11,
Corollaries 7.1, 9.1, and 10.1, the addressability test, and the
counterexamples and carries above against state-vector oracles for
frame-sector preservation, sector phase, conjugation image, and
addressability, on the named instances and a second seeded sweep (seed 572).
Agreement is evidence that the derivations are transcribed as stated, not a
proof. ∎

## 4.38 Family-level one-shot level-map transport: block-length lower bound

Dated 2026-11-18. For a seed $C$ satisfying Hypotheses 102--103 and a sheet
count $m \ge 2$, the finite hollowed-tensor complex $\bar\Gamma(C)$ of
Definition 116 (Eq. (249)) has qubit layer
$Q(\Gamma) = \bigoplus_x Y^x_1 \oplus \bigoplus_q Y^q_0$.
Each $Y^q_0$ is the 0-cells of $K^q \otimes V + G^q \otimes R$; since
$G^q$ has no edges, $K^q = \mathrm{cone}\,G^q$ contributes the apex $q$
tensored with the $m$ vertices of $V$, i.e. $m$ cells for the apex, plus
$m (|\{z \succ q\}|)$ cells from $G^q \otimes R$'s vertex--edge
incidence, so $Y^q_0$ contributes at least $m(1 + |\delta q|)$ qubits.
Summing over $q \in Q(C)$ gives at least $m \cdot n(C)$ qubits from the
$q$-layers alone, and any $x$-check contributes the additional cells
$Y^x_1$ (the 1-cells $xq, qz$ tensored with $V$ and the edges $qz$ tensored
with $R$). Hence $n(\bar\Gamma(C)) > m \cdot n(C)$ for every nonempty seed.
This is a finite cell count from Definitions 104, 106, 111 and 116; it is
not a distance or family-closure claim, and it says nothing about the tower
cost scaling. $\square$

## 4.39 Logical-sector quotient transport for `C-DIRECT-SUM`, `C-DELETE-CHECK`, and `C-ADD-CHECK`

Dated hand derivation, 2026-11-18. Evidence, not a machine-checked
proof; Lean currently builds no logical quotient (`the status note`, Gate 2).
Establishes the quotient-level logical-sector effects of the five kernel
operations (`C-SKIP` is identity; `C-SEQUENCE` composes step-wise) for
[`CLAIMS.md`](CLAIMS.md) §5 and the property inventory.

**Setting.** Let $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ be a well-formed
phase-insensitive CSS state (I1–I5) on finite qubit namespace $Q$ with
$n = \lvert Q\rvert$. By I1, $X = \langle \mathit{rows}_X\rangle \subseteq \mathbb{F}_2^Q$,
$Z = \langle \mathit{rows}_Z\rangle \subseteq \mathbb{F}_2^Q$, and $X \perp Z$
(so $X \subseteq Z^\perp$ and $Z \subseteq X^\perp$ under the binary dot product
$u \cdot v = \lvert u \cap v\rvert \bmod 2$ on $\mathbb{F}_2^Q$). Write the
logical-sector quotient spaces over $\mathbb{F}_2$ as

$$
\mathcal{L}_X(C) = Z^\perp / X, \qquad \mathcal{L}_Z(C) = X^\perp / Z.
$$

**Lemma (orthogonality over $\mathbb{F}_2^Q$).** *For every subspace
$W \subseteq \mathbb{F}_2^Q$, $\dim W^\perp = n - \dim W$ and
$(W^\perp)^\perp = W$. Consequently
$\dim \mathcal{L}_X(C) = \dim \mathcal{L}_Z(C) = k(C) = n - \dim X - \dim Z$.*

*Derivation.* The map $\Phi : \mathbb{F}_2^Q \to (\mathbb{F}_2^Q)^*$ given by
$\Phi(u)(v) = u \cdot v$ is linear and has identity matrix in the standard basis
$\{e_q : q \in Q\}$, hence is an isomorphism. Restriction
$\mathrm{res}_W : (\mathbb{F}_2^Q)^* \to W^*$ is surjective because any linear
functional on a basis of $W$ extends by $0$ on a complementary basis of
$\mathbb{F}_2^Q$. Since $W^\perp = \ker(\mathrm{res}_W \circ \Phi)$,
rank–nullity yields $\dim W^\perp = n - \dim W^* = n - \dim W$. By symmetry of
the dot product, $W \subseteq (W^\perp)^\perp$, and
$\dim((W^\perp)^\perp) = n - (n - \dim W) = \dim W$, so $(W^\perp)^\perp = W$.
(No $X \cap Z = \{0\}$ assumption is used; the identity holds over $\mathbb{F}_2$
including isotropic subspaces and when $k(C) = 0$ or $n = 0$.) Finally, since
$X \subseteq Z^\perp$, $\dim(Z^\perp / X) = (n - \dim Z) - \dim X = k(C)$, and
symmetrically $\dim(X^\perp / Z) = k(C)$. $\square$

**1. Direct sum (`C-DIRECT-SUM`).** Let $C_A, C_B$ be well-formed with
$Q_A \cap Q_B = \varnothing$ and $\mathsf{used}_A \cap \mathsf{used}_B = \varnothing$,
and let $C = C_A \oplus C_B$ on $Q = Q_A \sqcup Q_B$. In
$\mathbb{F}_2^Q = \mathbb{F}_2^{Q_A} \oplus \mathbb{F}_2^{Q_B}$ we have
$X = X_A \oplus X_B$, $Z = Z_A \oplus Z_B$, and by block-disjointness of the dot
product $Z^\perp = Z_A^\perp \oplus Z_B^\perp$ and
$X^\perp = X_A^\perp \oplus X_B^\perp$ (§4.4). Define
$\phi_X : \mathcal{L}_X(C_A) \oplus \mathcal{L}_X(C_B) \to \mathcal{L}_X(C)$ by
$\phi_X(u_A + X_A, u_B + X_B) = (u_A, u_B) + (X_A \oplus X_B)$.
- *Well-defined and linear:* if $u_A' - u_A \in X_A$ and $u_B' - u_B \in X_B$,
 then $(u_A', u_B') - (u_A, u_B) \in X_A \oplus X_B = X$; linearity is
 componentwise.
- *Surjective:* every $u \in Z^\perp = Z_A^\perp \oplus Z_B^\perp$ splits as
 $(u_A, u_B)$ with $u_A \in Z_A^\perp$, $u_B \in Z_B^\perp$, and
 $\phi_X(u_A + X_A, u_B + X_B) = u + X$.
- *Injective:* $(u_A, u_B) \in X_A \oplus X_B \iff u_A \in X_A \land u_B \in X_B$.

Hence $\mathcal{L}_X(C_A \oplus C_B) \cong \mathcal{L}_X(C_A) \oplus \mathcal{L}_X(C_B)$,
and symmetrically
$\mathcal{L}_Z(C_A \oplus C_B) \cong \mathcal{L}_Z(C_A) \oplus \mathcal{L}_Z(C_B)$.
$\square$

**2. Stabilizer deletion (`C-DELETE-CHECK`).** Let `delete_r` remove a displayed
$X$-row $r \in \mathit{rows}_X$ from $C$ (the $Z$-row case is symmetric by
exchanging $X \leftrightarrow Z$). By I1 and I2, $r \notin X' := \langle \mathit{rows}_X \setminus \{r\}\rangle$,
$X = X' \oplus \langle r\rangle$, and $Z' = Z$. Hence
$X' \subsetneq X \subseteq Z^\perp$ and $Z \subseteq X^\perp \subsetneq X'^\perp$.

- *Same sector ($\mathcal{L}_X$).* The inclusion $X' \hookrightarrow X$ induces
 a canonical surjective $\mathbb{F}_2$-linear projection
 $\pi_X : \mathcal{L}_X(C') = Z^\perp / X' \twoheadrightarrow Z^\perp / X = \mathcal{L}_X(C)$,
 $u + X' \mapsto u + X$, with kernel
 $\ker(\pi_X) = X / X' = \{0 + X',\, r + X'\} \cong \mathbb{F}_2$, giving the
 short exact sequence
 $$
 0 \longrightarrow X / X' \longrightarrow \mathcal{L}_X(C') \xrightarrow{\;\pi_X\;} \mathcal{L}_X(C) \longrightarrow 0.
 $$
 Every parent class $u + X \in \mathcal{L}_X(C)$ splits into two child classes
 $u + X'$ and $(u + r) + X'$ whose vector union is $u + X$. In particular, the
 trivial parent class $0 + X$ splits into $0 + X'$ and the **newly admitted
 (promoted) $X$-logical class** $r + X' = X \setminus X'$, which is nonzero in
 $\mathcal{L}_X(C')$ because $r \in X \subseteq Z^\perp$ and $r \notin X'$.
 The canonical quotient map is the backward projection $\pi_X$, which has no
 canonical section $\mathcal{L}_X(C) \to \mathcal{L}_X(C')$.
- *Opposite sector ($\mathcal{L}_Z$).* The inclusion
 $X^\perp \hookrightarrow X'^\perp$ induces a canonical injective
 $\mathbb{F}_2$-linear transport map
 $\iota_Z : \mathcal{L}_Z(C) = X^\perp / Z \hookrightarrow X'^\perp / Z = \mathcal{L}_Z(C')$,
 $v + Z \mapsto v + Z$. Define $\ell_r : X'^\perp \to \mathbb{F}_2$ by
 $\ell_r(v) = v \cdot r$. Because $Z \subseteq X^\perp \subseteq \ker(\ell_r)$,
 $\ell_r$ descends to a well-defined linear functional
 $\bar\ell_r : \mathcal{L}_Z(C') \to \mathbb{F}_2$, $\bar\ell_r(v + Z) = v \cdot r$,
 with $\ker(\bar\ell_r) = ((X' + \langle r\rangle)^\perp) / Z = X^\perp / Z = \mathrm{im}(\iota_Z)$.
 By the Lemma, $(X'^\perp)^\perp = X'$; since $r \notin X'$, there exists
 $v_0 \in X'^\perp$ with $v_0 \cdot r = 1$. Hence $\bar\ell_r$ is
 surjective (its value at $v_0 + Z$ is $1$; such a $v_0$ cannot lie in $Z$,
 as $Z \perp X$ and $r \in X$), giving the short exact sequence
 $$
 0 \longrightarrow \mathcal{L}_Z(C) \xrightarrow{\;\iota_Z\;} \mathcal{L}_Z(C') \xrightarrow{\;\bar\ell_r\;} \mathbb{F}_2 \longrightarrow 0.
 $$
 Parent $Z$-logical classes embed injectively without merging as the surviving
 subspace $\mathrm{im}(\iota_Z) = \ker(\bar\ell_r)$, and the **newly admitted
 (exposed) $Z$-logical classes** are precisely the affine hyperplane
 $\bar\ell_r^{-1}(1) = (X'^\perp \setminus X^\perp) / Z = \{v_0 + v + Z : v + Z \in \mathcal{L}_Z(C)\}$
 of $2^{k(C)}$ classes anticommuting with $r$ while commuting with $X'$.
 Together, $(r + X', v_0 + Z)$ satisfies $r \cdot v_0 = 1$ and forms a
 conjugate logical pair for the added logical qubit ($k(C') = k(C) + 1$).

This derivation settles the quotient-level logical-sector characterization
(including the $k = 0$ case exhibited by fixture `W12`); it derives no
unpriced post-deletion distance lower bound or equality, which remains
`unavailable` (`JUDGMENT_LAYER.md` §2, §3). $\square$

**3. Stabilizer addition (`C-ADD-CHECK`).** Let `addStab_{r:X}` add an $X$-row
$r \in \mathbb{F}_2^Q$ satisfying the `C-ADD-CHECK` premises $r \in Z^\perp$
and $r \notin X$ (the $Z$-row case is symmetric). Then
$X' = X \oplus \langle r\rangle \subseteq Z^\perp$, $Z' = Z$, and
$Z \subseteq X'^\perp \subsetneq X^\perp$; moreover $r + X$ is a nonzero class
in $\mathcal{L}_X(C)$, so $k(C) \ge 1$ and $k(C') = k(C) - 1 \ge 0$. Reversing
the roles of $(X', X)$ in Part 2 yields the dual exact sequences:

- *Same sector ($\mathcal{L}_X$):* canonical surjection
 $\pi_X : \mathcal{L}_X(C) \twoheadrightarrow \mathcal{L}_X(C')$,
 $u + X \mapsto u + X'$, with $\ker(\pi_X) = X' / X = \{0 + X,\, r + X\} \cong \mathbb{F}_2$:
 $$
 0 \longrightarrow X' / X \longrightarrow \mathcal{L}_X(C) \xrightarrow{\;\pi_X\;} \mathcal{L}_X(C') \longrightarrow 0.
 $$
 The parent class $r + X$ is **absorbed** into the stabilizer group, and each
 surviving pair $\{u + X, (u + r) + X\}$ merges into a single child class
 $u + X' \in \mathcal{L}_X(C')$.
- *Opposite sector ($\mathcal{L}_Z$):* canonical injection
 $\iota_Z : \mathcal{L}_Z(C') \hookrightarrow \mathcal{L}_Z(C)$ with
 surjective anticommutation functional $\bar\ell_r(v + Z) = v \cdot r$
 (surjective since $r \notin X = (X^\perp)^\perp$):
 $$
 0 \longrightarrow \mathcal{L}_Z(C') \xrightarrow{\;\iota_Z\;} \mathcal{L}_Z(C) \xrightarrow{\;\bar\ell_r\;} \mathbb{F}_2 \longrightarrow 0.
 $$
 Surviving classes are $\ker(\bar\ell_r) = X'^\perp / Z = \mathcal{L}_Z(C')$
 (those commuting with $r$), and the **removed (killed) classes** are the
 affine hyperplane $\bar\ell_r^{-1}(1) = (X^\perp \setminus X'^\perp) / Z$ of
 $2^{k(C)-1}$ parent $Z$-classes anticommuting with $r$.

Exact post-addition distance values remain `open`; strict improvement,
sector-aware gauging, and direct-sum extinction remain conditional cells
(`JUDGMENT_LAYER.md` §2a). $\square$

## 4.40 Metatheorem re-discharge for `stdCSS-3` and kernel rung-6 promotion

Dated hand derivation and re-discharge audit, 2026-11-18. Evidence,
not a machine-checked proof; Gates 2–7 remain unchecked and rung 7
(`mechanized`) remains open.

**Scope (updated 2026-11-25).** The audit below originally
covered the `stdCSS-3` inventory as it stood on 2026-11-18, and now also
records every instance-contract obligation (`VERSIONING.md` §4.2) for the
`v0.3.x` `stdCSS-3` inventory of [`VERSIONING.md`](VERSIONING.md) §5.2:
`C-COLUMN-CNOT` (§4.42; now also a Lean `Command.cnotSwap` constructor),
`L-MAPPING-CONE` (§4.41), `L-EMPTY`, `L-FREE`, `A-PULLBACK`, `A-PUSHOUT`
(§4.43), the sector-split `C-DELETE-CHECK` price cells (§4.13),
`L-PAIR-PARTITION` (§4.46), `PP-SCALE` (§4.47), nonabelian group inputs for
`L-LIFTED`, `L-GROUP-ALGEBRA`, and `L-BALANCED` (§4.44), and the conditional
constructor distance cells (`OBL-CONDITIONAL-CONSTRUCTOR-CELLS`, §4.45). No
`discharged-through` value moves. The `v0.3.2` fold (the
frame-reading predicates of `JUDGMENT_LAYER.md` §2h, Rows C–F, and Row A's
any-angle `C-ADD-CHECK` cell) is audited against every item below at §4.53.

Per [`VERSIONING.md`](VERSIONING.md) §4, every release bump creates a
**re-discharge obligation** for every metatheorem scoped to the operation set:
each affected metatheorem must be re-established against the expanded operation
set, either by extending its proof or by restricting its statement explicitly,
before its `discharged-through` field advances. Between `stdCSS-1` (the five
kernel primitives) and `stdCSS-3` (including the 2026-11-18 `v0.3.0` candidate
axis-3 additions), the calculus changed in four places:

1. **Equality and capacity:** $\equiv$ added the $Q_1 = Q_2$ clause
 (2026-10-29, `STATE_MODEL.md` §2), and every minting rule added
 the H-4 finite 70,000-name capacity premise (2026-10-31 / 2026-11-11, §2 `C-ADD-CHECK`).
2. **`stdCSS-2` transitions (axis 2):** `E-GRAFT` and the six Gate 6 CSS-level
 conditional cells (`P-REBASE`, `E-LOCAL-HADAMARD` at $T \in \{Q, \varnothing\}$,
 `E-PEEL`, `E-PUNCTURE`, `E-EXTEND`, and binary `E-GLUE`).
3. **`stdCSS-3` constructors (axis 2):** ten `transition-defined` expression
 constructors (`L-HGP`, `L-LIFTED`, `L-GROUP-ALGEBRA`, `A-CONCAT`,
 `A-PRODUCT`, `A-DOUBLE`, `L-BALANCED`, `L-TANNER`, `L-TILE`,
 `L-NESTED-CSS`, §4.34–§4.36), carrying no distance rule (`JUDGMENT_LAYER.md`
 §2g).
4. **Axis-3 judgment additions:** derived properties $w$, $r$ (§4.21), $\kappa$
 (§4.22); generator-referencing claim $\mathsf{gen}_i$ (`JUDGMENT_LAYER.md`
 §4, §4.11); `E-PEEL` price cells (§4.28); heuristic statuses `probabilistic`
  and `certificate-checked` (`CLAIMS.md`); gate-realization
 rows $\mathsf{preserves}_U$ and $\omega$ weakening (§2h, §4.37);
 `A-QUOTIENT` monomial-quotient conditional slot (§2i; `A-QUOTIENT`
 was `taxonomy-only` at that date, and its CSS-preserving instance was admitted
 2026-11-27, §4.58); and conditional family-level one-shot
 level-map transport (§2j, §4.38; no single-state evaluation or
 operation ID).

Each metatheorem in [`OBLIGATIONS.md`](OBLIGATIONS.md) — together with
`OBL-WELL-FORMEDNESS-PRESERVATION`, which quantifies over all admitted
operations — is audited below. Every entry is either **discharged** across
`stdCSS-3` or **explicitly restricted** to a stated fragment and discharged on
that fragment through `stdCSS-3`:

1. **`OBL-WELL-FORMEDNESS-PRESERVATION`** *(discharged through `stdCSS-3` for
 all admitted operations and constructors; explicitly restricted away from
 unadmitted candidates).* Kernel five (§4.7), `E-GRAFT` (§4.12), six Gate 6
 CSS cells (§4.26–§4.31), ten 2026-11-18 `stdCSS-3` constructors (§4.34–§4.36),
 `C-COLUMN-CNOT` (§4.42), and the v0.3.x `stdCSS-3` constructors
 (`L-MAPPING-CONE` §4.41; `L-EMPTY`, `L-FREE`, `A-PULLBACK`, `A-PUSHOUT` §4.43;
 nonabelian group inputs for `L-LIFTED`, `L-GROUP-ALGEBRA`, `L-BALANCED` §4.44;
 `L-PAIR-PARTITION` §4.46; `PP-SCALE` §4.47) each have dated hand derivations
 preserving I1–I5 (and ambient containment in $\mathbb{F}_2^{Q'}$), mechanized
 across all `Command` constructors by `wf_of_eval_all`
 (`GraftWellFormedness.lean`) — covering the four non-rebase Gate 6 cells and
 `Command.cnotSwap` through the well-formedness premise their transitions
 carry (so for `Command.cnotSwap`, `wf_of_eval_all` restates `Eval.cnotSwap`'s
 `EncodingWellFormed s'` premise, which `wf_cnotSwapState`
 (`CnotWellFormedness.lean`) derives from the parent's
 well-formedness and the invertibility of $U$ (§4.42); for `E-LOCAL-HADAMARD`
 at $T = Q$ and $T = \varnothing$, `E-PUNCTURE`, and `E-PEEL` the premise is
 derived from the parent's well-formedness in `Gate6WellFormedness.lean`)
 — and across all `StateExpr` constructors by
 `wf_of_evalExpr` (`ExpandedSoundness.lean`). H-4 capacity restricts the domain
 of minting rules to states with enough unused identifiers; it never alters
 output invariants. `E-SPLIT` (separating deletion, admitted 2026-11-25)
 preserves I1–I5 by §4.48, mechanized by `wf_of_eval_all` through
 `wf_deleteAll`. Unadmitted candidates (`A-QUOTIENT`, `X-*`) remain
 explicitly outside this scope (`open`).
2. **`OBL-PRIMITIVE-DETERMINISM`** *(discharged through `stdCSS-3` as
 single-valuedness on fixed presentations; $\equiv$-input invariance
 explicitly restricted).* On a fixed encoded input state and explicit term
 data, every transition and constructor of `stdCSS-3` is a deterministic
 function of its input and term: kernel five (§4.8, re-evidenced for $Q$
 2026-10-29), `E-GRAFT` (§4.12, explicit chain $\vec r$), six Gate 6 cells
 (§4.26–§4.31), `C-COLUMN-CNOT` (§4.42: $U^{-1}$ and $U^{\mathsf{T}}$ are
 uniquely determined over $\mathbb{F}_2$, identifiers and `used` are unchanged,
 and rewritten supports are deterministically sorted), the ten 2026-11-18
 `stdCSS-3` constructors (§4.34–§4.36, with `A-CONCAT` representatives explicit
 or canonically defaulted from `tower_level_data`), and the v0.3.x constructors
 (`L-MAPPING-CONE`, `L-EMPTY`, `L-FREE`, `A-PULLBACK`, `A-PUSHOUT`,
 `L-PAIR-PARTITION`, `PP-SCALE`, and the nonabelian group inputs for
 `L-LIFTED`, `L-GROUP-ALGEBRA`, `L-BALANCED`, §4.41–§4.47); capacity exhaustion
 (H-4) produces `no_derivation`, not multiple outputs. Lean's `eval_unique`
 (`Eval.lean`), `eval_deterministic` (`KernelObligations.lean`),
 `eval_cnotSwap_unique` (`ColumnCnot.lean`), `evalExpr_unique` and
 `evalTerm_unique` (`ExpandedSoundness.lean`), and `denoteExpr_eval` /
 `denote_eval` (`Eval.lean`) mechanize this single-valuedness across every
 `Command` (including `Command.cnotSwap`) and every `StateExpr` constructor.
 *Explicit restriction:* invariance of the output modulo $\equiv$ under
 row-order permutations of the input state holds for the five kernel
 primitives, `E-GRAFT`, `E-LOCAL-HADAMARD`, `E-PEEL`, `E-PUNCTURE`,
 `E-EXTEND`, `E-GLUE`, `C-COLUMN-CNOT` (which acts rowwise by identifier), and
 the classical/algebraic `L-*` constructors, and is **restricted away from**
 display-order-reading operations (`P-REBASE`, `A-PRODUCT`, `A-DOUBLE`,
 `A-CONCAT`, `A-PULLBACK`, `A-PUSHOUT`, `PP-SCALE`), whose matrix indexing,
 qubit/retention order, or factor-row concatenation in display order depends on
 the concrete display list order. For the six Gate 6 cells `P-REBASE`,
 `E-LOCAL-HADAMARD`, `E-PEEL`, `E-PUNCTURE`, `E-EXTEND`, and `E-GLUE`,
 invariance follows from a common argument: each reads input rows by
 identifier or as a set and mints any new identifiers canonically from
 `used`, so a row-order permutation of the input leaves the output row set
 and the minted names unchanged (§4.26–§4.31).
3. **`OBL-SKIP-IDENTITY`** *(discharged through `stdCSS-3` for all admitted
 commands).* §4.6's proof uses only the `C-SKIP` and `C-SEQUENCE` rules and
 the Framing Lemma (no `Eval` premise or semantic output field reads `steps`).
 Every command admitted in `stdCSS-2` (`E-GRAFT`, `P-REBASE`,
 `E-LOCAL-HADAMARD`, `E-PEEL`, `E-PUNCTURE`, `E-EXTEND`) and `C-COLUMN-CNOT`
 (§4.42; mechanized by `eval_cnotSwap_skip_left` and `eval_cnotSwap_skip_right`
 in `ColumnCnot.lean`) obeys `STATE_MODEL.md` §5 (`steps` is read by no `Eval`
 premise or judgment). Thus §4.6 holds verbatim for every command $m$ of
 `stdCSS-3`.
4. **`OBL-SEQUENCE-ASSOCIATIVITY`** *(discharged through `stdCSS-3` for all
 admitted commands).* §4.8's associativity proof uses only inversion of the
 `C-SEQUENCE` rule and is parametric in the command language; §1a's
 denotational adequacy ($\llbracket m\rrbracket(S) = \mathsf{some}\ S' \iff
 \mathrm{Eval}(m, S, S')$) depends only on single-valuedness of `Eval`,
 discharged for all `stdCSS-3` commands (including `C-COLUMN-CNOT`, §4.42) in
 item 2 above and mechanized across the full `Command` type (including
 `Command.cnotSwap`) by `seq_assoc_fwd`, `seq_assoc_bwd`
 (`KernelObligations.lean`), `denote_eval`, `denote_seq_assoc` (`Eval.lean`),
 and `eval_cnotSwap_seq_assoc` (`ColumnCnot.lean`).
5. **`OBL-DIRECT-SUM-LAWS`** *(discharged through `stdCSS-3`).* The state model
 $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$, equality $\equiv$ (including
 $Q$, re-evidenced 2026-10-29), and the `C-DIRECT-SUM` rule are unchanged
 across `stdCSS-1`–`stdCSS-3`. Every `stdCSS-3` expression constructor yields
 a well-formed presented CSS state on this model (§4.34–§4.36), so
 associativity and commutativity at $\equiv$ apply to any disjoint pair or
 triple of evaluated expressions. The 2026-11-18 axis-3 span properties
 ($\mathsf{preserves}_U$, $\omega$) respect qubit relabeling $\approx$
 (transporting $U$'s support by $\sigma$ for $\mathsf{preserves}_U$, and by
 weight-invariance of $\sigma$ for $\omega$).
6. **`OBL-ORDER-INDEPENDENT-DELETION`** *(explicitly restricted to pure
 `C-DELETE-CHECK` / `C-SEQUENCE` batches; discharged through `stdCSS-3` on
 that scope).* The statement explicitly excludes interleaved presentation or
 extension commands. Because deletion neither mints identifiers nor changes
 $Q$, neither the $Q$ clause in $\equiv$ nor H-4 capacity alters §4.15's
 proof; the fixed-reference-set annotation-transport clause is likewise
 unaffected.
7. **`OBL-CROSS-SECTOR-PERMUTATION`** *(explicitly restricted to opposite-sector
 kernel check commands `C-DELETE-CHECK` and `C-ADD-CHECK` under `C-SEQUENCE`;
 discharged through `stdCSS-3` on that scope).* Excluded from `E-GRAFT` and
 Gate 6 commands (which change $Q$, swap sectors, or mint multiple rows).
 Under H-4 capacity on the kernel fragment: `Delete`/`Delete` mints nothing;
 `Delete`/`Add` mints one identifier (since `Delete` leaves `used` unchanged,
 capacity holds in both orders or fails in both, yielding Case 4 when
 exhausted); `Add`/`Add` mints two identifiers (if fewer than two unused
 identifiers remain, both orders fail at the second step, yielding Case 4;
 otherwise §4.10's Case 2/Case 4 analysis holds unchanged). Thus the
 four-case partition and side condition $\Pi$ stand verbatim.
8. **`OBL-FIXED-NAMESPACE-REACHABILITY`** *(explicitly restricted to
 fixed-namespace kernel `C-DELETE-CHECK` / `C-ADD-CHECK` / `C-SEQUENCE` paths
 up to canonical identifier allocation; discharged through `stdCSS-3` on that
 scope under H-4 capacity).* Excludes $n$-changing `E-*` commands and
 extended-state models. Under H-4 capacity (§4.17), the
 all-deletions-first path mints $\dim X_1 + \dim Z_1 \le \lvert Q\rvert$
 identifiers and exists whenever at least that many identifiers remain unused
 in the 70,000-name enumeration.
9. **`OBL-PRESENTATION-CONJUGATION`** *(explicitly restricted to the five
 kernel primitives and `E-GRAFT`; discharged through `stdCSS-3` on that
 scope. Restated 2026-11-27 by §4.56 as a law about commands, with the
 relabeling after $m$ restricted to the child's namespace, on the four kernel
 commands, `E-GRAFT`, `E-SPLIT`, and `P-RELABEL` with a permutation of $Q$;
 `C-DIRECT-SUM` keeps the expression-level form).* §4.25 proves transported-command congruence for all five kernel
 operations and `E-GRAFT`. Because a qubit relabeling $\sigma$ leaves `used`
 untouched, the H-4 capacity premise is relabeling-invariant, so §4.25 stands
 unchanged. Explicitly restricted away from `P-REBASE`, the other five Gate 6
 cells, and the ten `stdCSS-3` expression constructors (which emit fresh
 canonical namespaces $\{0, \dots, n-1\}$ or read input display order).
10. **`OBL-DERIVED-TERM-FACTORIZATION`** *(explicitly restricted to derived
 commands over the five kernel primitives for a fixed ordered elementary
 expansion; discharged through `stdCSS-3` on that scope).* `E-GRAFT` and the
 Gate 6 commands are admitted as primitive conditional transitions, not
 derived commands (`CLAIMS.md`, `P-REBASE` card), and the ten `stdCSS-3`
 constructors are expression constructors. On the kernel scope, H-4 capacity
 makes a fixed ordered expansion applicable iff capacity suffices for its
 additions, leaving §4.23 unchanged.
11. **`OBL-CERTIFICATE-PATH-KEYING`** *(discharged through `stdCSS-3` for
 per-state keying $(C, P, \sigma)$ and syntax-directed route-scoping; the
 three Gate 5 design questions of §4.24 remain open).* `stdCSS-3` admitted
  `certificate-checked` for per-state atomic judgments (`CLAIMS.md`) using this exact keying (`CertificateChecker.lean`), and none of
 the `stdCSS-3` or 2026-11-18 axis-3 additions adds a distance-computing rule
 or an operation-contract certificate variant.
12. **`OBL-JUDGMENT-SOUNDNESS`** *(discharged by hand derivation through
 `stdCSS-3` for the unconditional L3 inventory; explicitly restricted away
 from conditional priced/certificate/honest-layout cells, §2j family-level
 transport, and unadmitted candidates).* For every unconditional L3 rule
 currently in the signature, the instantiation base is backed by a dated hand
 derivation:
 - kernel five across all unconditional carry-table rows ($n, k, w, r, \kappa,
 d_X, d_Z, d, \mathsf{preserves}_U, \omega$, output well-formedness,
 logical-sector quotients, and $\mathsf{gen}_i$: §4.1–§4.7, §4.11,
 §4.21–§4.22, §4.37, §4.39);
 - `E-GRAFT` and the five unary Gate 6 commands for structural/WF rows and
 $\mathsf{gen}_i$ (§4.11–§4.12, §4.21–§4.22, §4.26–§4.30);
 - `E-GLUE` and all twenty admitted `stdCSS-3` expression constructors for
 structural/WF rows, plus `E-GLUE`'s §4.31/§4.33 unpriced distance lower bound
 (§4.31, §4.33–§4.36, §4.41, §4.43–§4.47, §4.50–§4.52: `L-MAPPING-CONE` $n, k, \mathsf{wf}$;
 `L-EMPTY` $n=0, k=0, \mathsf{wf}$; `L-FREE` $n=|Q|, k=|Q|, \mathsf{wf}$;
 `A-PULLBACK` $n, \mathsf{wf}$; `A-PUSHOUT` $n, \mathsf{wf}$; nonabelian group
 inputs for `L-LIFTED`, `L-GROUP-ALGEBRA`, `L-BALANCED` $n, \mathsf{wf}$ with
 no nonabelian `k` closed form; coset inputs for `L-LIFTED` $n, \mathsf{wf}$
 (§4.49, hand derivation only, outside every Lean `StateExpr` theorem); `L-PAIR-PARTITION` $n, \mathsf{wf}$; `PP-SCALE`
 $n, \mathsf{wf}$; `L-BRUHAT` $n, \mathsf{wf}$; `L-MONOMIAL` $n, k = |\Gamma|,
 \mathsf{wf}$; `L-BOOTSTRAP` $n, \mathsf{wf}$ (§4.50–§4.52, 2026-11-27);
 constructors carry no automatic distance rule, §2g);
 - `C-COLUMN-CNOT` for structural/WF rows and $\mathsf{gen}_i$ support
 transport ($n' = n$, $k' = k$, $\mathsf{wf}$, and `genCnotSwap`, §4.42; the
 matrix-norm distance window of §2k stays conditional/interval-level outside
 unconditional L3).
 The order and weakening rules (`TRANSITIVITY`, `MIN-ORDER`, ambient order
 theory on $\mathbb{N} \cup \{+\infty\}$, and monotone weakening §7.2.6 /
 §4.37) are sound over $\mathbb{N} \cup \{+\infty\}$. *Explicit
 restrictions:* (a) conditional priced cells (including the sector-split
 `C-DELETE-CHECK` price cells, conditional constructor distance cells of
 `OBL-CONDITIONAL-CONSTRUCTOR-CELLS`, and `C-COLUMN-CNOT`'s §2k matrix-norm
 window), seam certificates, and honest merged/supplied layout premises remain
 conditional on consumer-supplied hypotheses (`OBL-PRICED-INPUT-SEMANTICS`,
 `OBL-PRICED-INTERVAL-SOUNDNESS`, `OBL-GATE6-CSS-EXTENSIONS`,
 `OBL-CONDITIONAL-CONSTRUCTOR-CELLS`); (b) family-level one-shot level-map
 transport (`JUDGMENT_LAYER.md` §2j) has no single-state evaluation and rests
 on imported framework hypotheses; (c) `A-QUOTIENT` (`JUDGMENT_LAYER.md` §2i)
 is an existence record only (`taxonomy-only`); and (d) Lean mechanization
 over the full `stdCSS-3` inventory (including `Command.cnotSwap` — through
 the well-formedness premise `Eval.cnotSwap` carries, so `instCnotSwapWF`
 restates that premise via `wf_of_eval_all` and `eval_cnotSwap_k` uses the derivation `wf_cnotSwapState` and not that premise, while I1–I5 preservation under invertible $U$ (§4.42) is derived in Lean from the parent's well-formedness by `wf_cnotSwapState` (`CnotWellFormedness.lean`) — and every v0.3.x `StateExpr` constructor's
 structural carry rows) is in
 `lean/CodeCalculus/ExpandedSoundness.lean` (`ext_judgment_soundness_of_term`)
 and `lean/CodeCalculus/ColumnCnot.lean`; Gate 5 was ratified 2026-11-19.
13. **`OBL-JUDGMENT-TRANSPORT`** *(discharged through `stdCSS-3` for
 single-state command sequences; explicitly restricted away from mixed
 opposite-polarity distance chains and future-$\Pi$ certificate mutation).*
 The positive half composes all structural properties ($n, k, w, r, \kappa,
 \mathsf{preserves}_U$, $\omega$ weakening, output well-formedness),
 single-polarity distance chains, and surviving $\mathsf{gen}_i$ claims
 across sequences of kernel, `E-GRAFT`, unary Gate 6, and `C-COLUMN-CNOT`
 commands, with all `stdCSS-3` expression constructors entering at chain
 position $0$ via the input-display source rule (§4.11, §4.21–§4.22, §4.37,
 §4.42). The `W13` refusal half and the seam condition on chains of single
 steps cover deletion, graft, peel, puncture, rebase, and `C-COLUMN-CNOT`
 (§4.11, §4.42; mechanized in `Transport.lean`, `SeamChains.lean`, and
 `ExpandedSoundness.lean`). *Explicit restrictions:* mixed opposite-polarity
 exact-quantity distance chains remain `open` in L3; future-$\Pi$
 certificate context mutation is not part of `Eval`; binary `E-GLUE` and
 expression constructors occur only in expression position $e$, not in
 command sequences $m_1; m_2$; and every `W13` refutation is relative to the
 recorded L3 inventory (F7 second cost).
14. **`OBL-PRICED-INTERVAL-SOUNDNESS`** *(explicitly restricted to the core
 §8.3 consumer transformer slice; discharged through `stdCSS-3` on that
 scope).* Covers `C-SKIP`, `C-ADD-CHECK`, `C-DELETE-CHECK` (including the
 sector-split deletion price cells admitted 2026-11-19, §4.13), `E-GRAFT`,
 `C-DIRECT-SUM`, and `C-SEQUENCE` (§4.13). The six Gate 6 cells are governed
 separately by `OBL-GATE6-CSS-EXTENSIONS` (§4.32, including the 2026-11-10
 `E-PEEL` price cells of §4.28); `C-COLUMN-CNOT`'s distance window is governed
 by §2k/§4.42 (widened to reset in `propagateCmd`); the `stdCSS-3`
 constructors initialize ledgers at $[0, +\infty)$ (§2g) and their conditional
 distance cells are governed by `OBL-CONDITIONAL-CONSTRUCTOR-CELLS` (§4.45,
 `PricedInterval.lean`); and the 2026-11-18 axis-3 additions (§2h–§2j) modify
 no distance interval endpoint.

**Consequence for kernel rung 6 (`contract-proved`).** Together with §4.1–§4.11,
§4.13–§4.19, §4.21–§4.25, §4.37, and §4.39, every transition, applicability
condition, exact state/context update, unconditional theorem-level judgment,
conditional carry cell (with stated hypotheses), and scoped metatheorem
re-discharge for the five kernel operations (`C-SKIP`, `C-DIRECT-SUM`,
`C-DELETE-CHECK`, `C-ADD-CHECK`, `C-SEQUENCE`) now carries a dated hand
derivation in this repository. This satisfies the `spec/CLAIMS.md` definition
of rung 6 (`contract-proved`). It does **not** establish rung 7 (`mechanized`),
does **not** ratify Gate 7 (Gates 0–6 were ratified 2026-11-19), and does **not** promote any claim in the
`AUTHORITY.md` §B4 review-disposition sense without independent review and
maintainer confirmation. $\square$

## 4.41 `L-MAPPING-CONE`: output well-formedness and the parameter bookkeeping (`OBL-WELL-FORMEDNESS-PRESERVATION`, constructor instance)

Dated hand derivation, 2026-11-18. Evidence, not a
machine-checked proof. It covers `L-MAPPING-CONE`, admitted as
`transition-defined` on this date (§2 card).

**Setting.** Let $\partial_A$ be an $a_1 \times a_0$ binary matrix,
$\partial_B$ a $b_1 \times b_0$ matrix, $f_1$ an $a_1 \times b_1$
matrix, and $f_0$ an $a_0 \times b_0$ matrix, satisfying the row-vector
chain-map premise $\partial_A f_0 = f_1 \partial_B$ (i.e. $\partial_A f_0 + f_1 \partial_B = 0 \pmod 2$, of shape $a_1 \times b_0$). The matrices are read as
linear maps $\partial_A \colon A_1 \to A_0$, $\partial_B \colon B_1 \to B_0$,
$f_1 \colon A_1 \to B_1$, and $f_0 \colon A_0 \to B_0$, with $A$ and $B$
two-term complexes. The cone has $C_2 = A_1$, $C_1 = A_0 \oplus B_1$, and
$C_0 = B_0$, with $\delta_2(a_1) = (\partial_A a_1, f_1 a_1)$ and
$\delta_1(a_0, b_1) = f_0 a_0 + \partial_B b_1$.

**Well-formedness and $n$.** The premise gives $\delta_1 \delta_2 = 0$, so
the natural $Z$-rows (one per basis element of $A_1$, the support of
$\delta_2$) and the natural $X$-rows (one per basis element of $B_0$, the
corresponding row of $\delta_1$) have pairwise even overlap. (The chain-map
premise is equivalent to this overlap: the $(j,r)$ entry of
$f_0\partial_A+\partial_Bf_1$ is the overlap of $Z$-row $j$ with $X$-row $r$.
The Lean rule takes the commutation side, `naturalCommuteBool` of the natural
rows, as its premise.) Hence, by the claim of §4.34, the retained display
is a well-formed state on the labels $0, \ldots, a_0 + b_1 - 1$, and
$n = \dim A_0 + \dim B_1 = a_0 + b_1$. The first $a_0$ labels are the
basis of $A_0$ and the remaining $b_1$ labels the basis of $B_1$.

**The count $k$.** The retained display of a sector spans the natural row
space of that sector (§4.34), so $k$ is rank bookkeeping over the
constructed display. Write $Z(A)=\ker\partial_A$, $Z(B)=\ker\partial_B$,
and let $\bar f_0\colon A_0/\operatorname{im}\partial_A \to
B_0/\operatorname{im}\partial_B$ be the map induced by $f_0$ (well-defined
by the premise). Let $\pi$ send the class of a cycle $(a_0,b_1)$ to the
class of $a_0$ in $A_0/\operatorname{im}\partial_A$, and $\iota$ send
$b\in Z(B)$ to the class of $(0,b)$. Then $\pi$ is well-defined with
image $\ker\bar f_0$, $\ker\pi=\operatorname{im}\iota$, and
$\iota(b)=0$ iff $b\in f_1(Z(A))$. Hence the space of classes has
dimension $\dim\operatorname{im}\iota+\dim\ker\bar f_0$, with
$\operatorname{im}\iota\cong Z(B)/f_1(Z(A))$, giving

$$
k = \dim Z(B) - \dim f_1(Z(A)) + \dim \ker \bar f_0.
$$

**The sector distances (conditional, not cells).** A nonzero class is of
exactly one of two kinds: either its image under $\pi$ is nonzero, with
representative $(a_0,b_1)$ satisfying $a_0\notin\operatorname{im}\partial_A$;
or it is $\iota(b)$ for some $b\in Z(B)\setminus f_1(Z(A))$. Define

$$
D_A=\min\{\lVert a_0\rVert+\lVert b_1\rVert :
 f_0a_0=\partial_Bb_1,\ a_0\notin\operatorname{im}\partial_A\},
$$

$$
D_B=\min\{\lVert\partial_Aa_1\rVert+\lVert f_1a_1+b\rVert :
 a_1\in A_1,\ b\in Z(B)\setminus f_1(Z(A))\},
$$

each $+\infty$ when empty. Then

$$
d_Z(C(f)) = \min(D_B, D_A).
$$

The constructor computes no distance.
The ledger starts at $[0, +\infty)$. A consumer that supplies sourced
lower bounds $\ell_B \le D_B$ and $\ell_A \le D_A$ obtains the lower
endpoint $\min(\ell_B, \ell_A)$, and $\ell_B$ alone when $\bar f_0$ is
injective (decidable by rank). Upper endpoints come from validated
witnesses in $B$ (§3.2). The other sector is the same statement for the
transposed input (§3.3). No distance value is asserted by the transition.

**What this does not settle.** Validation of supplied bounds or of
exhaustive minimum-weight-class enumerations; weighted norms on the factors;
cones of maps between longer complexes. The Lean mechanization is partial.
`lean/CodeCalculus/Term.lean` and `Eval.lean` carry the production and its
`EvalExpr` rule, with the state update in `Constructors.lean`. Proved in
Lean (`ConstructorAssembly.lean`): $n$ (`evalExpr_cone_n`), output
well-formedness (`evalExpr_cone_wf`), and the rank statement
`evalExpr_cone_k` (an instance of `stateK_constructedState`), the rule
carrying the commutation of the natural rows as its premise (equivalent to
the chain-map premise, not yet mechanized). Not in Lean: the closed form
for $k$ read on the complexes, the conditional distance cells, and the
transposed duality. Evidence: `machine/test_mapping_cone.py` pins two
instances and the premise refusal; `machine/test_constructor_lean.py` pins
the Lean production. Agreement is evidence that the derivation is
transcribed as stated, not a proof. The constructor instance of
`OBL-WELL-FORMEDNESS-PRESERVATION` is discharged by this section for
`L-MAPPING-CONE`. $\square$


## 4.42 CSS-preserving column CNOT/SWAP transformation

Dated hand derivation, 2026-11-18. Evidence, not a machine-checked proof.

**Setting.** Let $C$ be a well-formed CSS state on qubits $Q$ with $n=|Q|$,
check matrices $H_X, H_Z \in \mathbb{F}_2^{m_X \times n}, \mathbb{F}_2^{m_Z \times n}$.
Let $U \in \mathrm{GL}(n,2)$. Define $C' = \mathrm{cnotSwap}_U(C)$ by

$$
 H_X' = H_X U^{-1}, \qquad H_Z' = H_Z U^{\mathsf{T}},
$$

with the same qubit set $Q$ and the same identifiers (no minting). The
orthogonality premise is preserved:

$$
 H_X' (H_Z')^{\mathsf{T}} = H_X U^{-1} U H_Z^{\mathsf{T}} = H_X H_Z^{\mathsf{T}} = 0.
$$

**Identifier retention (agreement with `P-REBASE`, §4.26).** No row is added or
removed and no generator is renamed: each displayed row keeps its identifier,
and only its support vector changes. This differs from `P-REBASE`, which
mints fresh identifiers because it replaces a sector's display by new basis
vectors $V_\tau M$; here the display set is the same set of rows, so no
minting occurs and `used` is unchanged. The capacity premise (H-4) is
therefore vacuously satisfied. `pres` keeps its qubit namespace, sector
labels, and identifier set; only the supports of the displayed rows are
rewritten. Carried witnesses are **not** automatically valid: a parent-valid
logical witness is a subset of $Q$ whose membership in the normalizer depends
on the row spans, and those spans change under $U$; the witness's support must
be transported by the appropriate sector map and revalidated in the child before
it can tighten an endpoint. The consumer drops or revalidates witnesses rather
than carrying them blindly. $\square$

**Output well-formedness.** I1 carries: orthogonality is shown above. I2
carries: multiplication by the invertible matrix $U^{-1}$ (respectively
$U^{\mathsf{T}}$) preserves linear independence of the displayed rows in each
sector. I3 carries: no identifiers are minted or retired, and `used` is
unchanged, so injectivity and non-reuse are untouched. I4 carries: every
displayed row keeps its sector label, and the rewritten row spans the same
sector's (transformed) space. I5 carries: provenance records are append-only
and no identifier is reused or removed from `used`. Hence $C'$ is a
well-formed CSS display (`OBL-WELL-FORMEDNESS-PRESERVATION`). $\square$

**Parameter bookkeeping.** $n' = n$ and $k' = n - \mathrm{rank}(H_X') -
\mathrm{rank}(H_Z') = n - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z) = k$,
since multiplication by an invertible matrix preserves rank. The interaction
radius and the maximum row weight are recomputed on the image display; no
monotonicity claim is made. $\square$

**Distance.** The two sectors transform by different matrices. A $Z$-type
logical (a vector $z$ with $H_X z = 0$) maps to $U z$ in $C'$, because
$H_X' (U z) = H_X U^{-1} U z = H_X z = 0$. An $X$-type logical (a vector
$x$ with $H_Z x = 0$) maps to $U^{-\mathsf{T}} x$, because
$H_Z' (U^{-\mathsf{T}} x) = H_Z U^{\mathsf{T}} U^{-\mathsf{T}} x = H_Z x = 0$.
Define the four matrix norms

$$
\begin{aligned}
\rho_Z &= \max_{j} \mathrm{wt}(\text{column } j \text{ of } U), \\
\rho_Z^- &= \max_{j} \mathrm{wt}(\text{column } j \text{ of } U^{-1}), \\
\rho_X &= \max_{j} \mathrm{wt}(\text{column } j \text{ of } U^{-\mathsf{T}})
 = \max_{i} \mathrm{wt}(\text{row } i \text{ of } U^{-1}), \\
\rho_X^- &= \max_{j} \mathrm{wt}(\text{column } j \text{ of } U^{\mathsf{T}})
 = \max_{i} \mathrm{wt}(\text{row } i \text{ of } U).
\end{aligned}
$$

For the $Z$ sector, the map is $U$, so
$\mathrm{wt}(U z) \le \rho_Z \, \mathrm{wt}(z)$ and
$\mathrm{wt}(z) \le \rho_Z^- \, \mathrm{wt}(U z)$; hence

$$
\lceil d_Z / \rho_Z^- \rceil \le d_Z' \le \rho_Z \, d_Z .
$$

For the $X$ sector, the map is $U^{-\mathsf{T}}$, so the same argument with
$\rho_X, \rho_X^-$ gives

$$
\lceil d_X / \rho_X^- \rceil \le d_X' \le \rho_X \, d_X .
$$

No equality is claimed; the universal equality tail stays open. $\square$

**Hamming-weight non-invariance.** For general $U$, $\mathrm{wt}(H_X' \text{ row})$
need not equal $\mathrm{wt}(H_X \text{ row})$; a single column CNOT can
increase it. No generic CNOT layer is modelled as zero-price. $\square$

**Inapplicability and malformation behavior (`transition-defined` contract).**
- *Malformed:* $U$ is not a square binary matrix over $\{0, 1\}$, or its side
  length does not equal $|Q|$ (at $|Q| = 0$, the empty $0 \times 0$ matrix is
  well-typed and trivially invertible).
- *Inapplicable (no derivation):* $U$ is a well-typed $|Q| \times |Q|$ binary
  matrix with $\det U = 0$ over $\mathbb{F}_2$ ($U \notin \mathrm{GL}(|Q|, 2)$).
  In that case $\mathrm{Eval}(\mathrm{cnotSwap}_U, C, C')$ has no derivation
  for any $C'$, and no partial state is emitted.

In the Lean encoding (`lean/CodeCalculus/Eval.lean`, `ColumnCnot.lean`),
`Eval.cnotSwap` combines both the shape/size check and $\mathbb{F}_2$
invertibility under the single premise `cnotMatrix_ok`, so both malformed and
singular matrices yield no derivation there.

**Instance-contract obligations (`spec/VERSIONING.md` §4.2).**
- *Single-valuedness (`OBL-PRIMITIVE-DETERMINISM`):* For a fixed presented
  state $C$ and invertible matrix $U \in \mathrm{GL}(|Q|, 2)$, $U^{-1}$ and
  $U^{\mathsf{T}}$ are uniquely determined over $\mathbb{F}_2$; every
  displayed row keeps its identifier and sector while its support is
  uniquely rewritten and sorted, and $Q$ and `used` are unchanged. Hence
  $\mathrm{Eval}(\mathrm{cnotSwap}_U, C, C_1)$ and
  $\mathrm{Eval}(\mathrm{cnotSwap}_U, C, C_2)$ imply $C_1 = C_2$. Mechanized
  as part of `eval_unique` (`lean/CodeCalculus/Eval.lean`),
  `eval_deterministic` (`lean/CodeCalculus/KernelObligations.lean`), and
  `eval_cnotSwap_unique` (`lean/CodeCalculus/ColumnCnot.lean`).
- *`steps` inertness (`OBL-SKIP-IDENTITY`):* Neither the applicability premise
  ($U \in \mathrm{GL}(|Q|, 2)$) nor the state update reads `steps`, so
  $\mathrm{skip}; \mathrm{cnotSwap}_U$ and $\mathrm{cnotSwap}_U; \mathrm{skip}$
  have the same evaluations as $\mathrm{cnotSwap}_U$ (§4.6; mechanized by
  `eval_cnotSwap_skip_left` and `eval_cnotSwap_skip_right` in
  `lean/CodeCalculus/ColumnCnot.lean`).
- *Sequence associativity (`OBL-SEQUENCE-ASSOCIATIVITY`):* Follows directly
  from inversion of `C-SEQUENCE` and single-valuedness of `Eval` (§4.8;
  mechanized over `Command.cnotSwap` by `seq_assoc_fwd`, `seq_assoc_bwd`,
  `denote_seq_assoc`, and `eval_cnotSwap_seq_assoc`).
- *Structural carry rows (`OBL-JUDGMENT-SOUNDNESS`):* $n' = n$, $k' = k$,
  output well-formedness, and generator-support transport are wired into
  `ExtDerives` as `instCnotSwapN`, `instCnotSwapK`, `instCnotSwapWF`, and
  `genCnotSwap` in `lean/CodeCalculus/ExpandedSoundness.lean` (covered by
  `ext_judgment_soundness_of_term`, with `Derives.genCnotSwap` and `StepChain`
  coverage in `Soundness.lean`, `Transport.lean`, `SeamChains.lean`, and the
  worked derivation `termModels_cnotSwap_example` in `ColumnCnot.lean`).
  `Eval.cnotSwap` carries `EncodingWellFormed s'` as a premise:
  `instCnotSwapWF` returns that premise through `wf_of_eval_all` (covering
  `Command.cnotSwap` through the well-formedness premise its transition
  carries — a premise restatement rather than a mechanized proof), and
  `eval_cnotSwap_k` uses the derivation `wf_cnotSwapState` and not that premise; the theorem that an invertible column map $U$ preserves I1–I5 is mechanized as `wf_cnotSwapState` (`lean/CodeCalculus/CnotWellFormedness.lean`), with the introduction lemma `eval_cnotSwap_of_wf`. The matrix-norm distance windows of §2k remain conditional/interval
  rules outside the unconditional L3 slice. $\square$

## 4.43 Nullary, base, and interface constructors: output well-formedness and parameters (`OBL-WELL-FORMEDNESS-PRESERVATION`)

Dated hand derivation, 2026-11-19. Evidence, not a
machine-checked proof. It covers `L-EMPTY`, `L-FREE`, `A-PULLBACK`, and
`A-PUSHOUT`, admitted as `transition-defined` expression constructors on this
date (§2 cards).

**`L-EMPTY` (`empty`) and `L-FREE` (`free(Q)`).** For any finite set
$Q \subset \mathbb{N}$ of distinct nonnegative integers stored in strictly
increasing order, `free(Q)` produces $C = (Q, \varnothing, \varnothing, [], \varnothing)$
(and `empty` is the $Q = \varnothing$ case). Because `rows` and `used` are
empty, I1 ($X \perp Z$, with $X = Z = \{0\}$), I2 (displayed independence), I3
(identifier discipline), I4 (sector typing), I5 (`ValidProvenance`), and
ambient containment hold vacuously; $Q$ is duplicate-free and strictly
increasing by typing. Thus the output is well-formed (`wf_emptyState` /
`wf_freeState` in Lean). Parameters: $n = |Q|$, $\dim X = \dim Z = 0$, so
$k = |Q|$; $w = 0$; Tanner components $\kappa = |Q|$ (every qubit is an
isolated vertex with no check vertices); $r = 0$ under any supplied honest
layout on $Q$.

*Semantic distances (not automatic §2g ledger rules).* When $Q = \varnothing$
(`empty` or `free(∅)`), $k = 0$ and no $\sigma$-logical exists in either sector,
so $d_X = d_Z = d = +\infty$. When $Q \neq \varnothing$, $X = Z = \{0\}$ and
every singleton $\{q\}$ ($q \in Q$) has even overlap with $\varnothing$ and lies
outside $\{0\}$, so $\{q\}$ is a weight-$1$ logical in both sectors; since $0$ is
not a logical, $d_X = d_Z = d = 1$. Under `JUDGMENT_LAYER.md` §2g,
`DistanceLedger.for_constructed` starts at $[0, +\infty)$ unless a sourced
lower bound or validated witness (such as $\{q\}$ for $Q \neq \varnothing$)
is supplied.

**`A-PULLBACK` (`pullback(e₁, e₂, e_I; φ₁, φ₂)`).** Let $C_1, C_2, I$ be
well-formed CSS states and $\phi_i : Q_i \to Q_I$ ($i = 1, 2$) be total qubit
maps. Each natural row of the card is a subset of $\{0, \dots, n - 1\}$ paired
with a sector $\sigma \in \{X, Z\}$, where $n = |Q_1 \times_{Q_I} Q_2|$. Under
the applicability premise that the natural rows of the two sectors have
pairwise even overlap, the retained-display theorem of §4.34 (`wf_constructedState`
in Lean) implies that the retained display with canonically minted identifiers
from empty `used` satisfies I1–I5 and ambient containment on $\{0, \dots, n-1\}$.
Notice that even when $n = 0$ (empty fiber product), the supports are all
$\varnothing \subseteq \varnothing$ and the output is well-formed (`emptyState 0`
with zero rows retained, or empty display). Parameters: $n = |Q_1 \times_{Q_I} Q_2|$
exact; $k = n - \dim X - \dim Z$ by rank bookkeeping over the retained display;
$w, \kappa, r$ recomputed over the constructed display (§2d.5, §2g).
*Set-level equalizers:* for parallel maps $f, g : C_1 \rightrightarrows I$,
taking $C_2 = C_1$, $\phi_1 = f$, and $\phi_2 = g$ restricts to the equalizer
subspace $\{q_1 \in Q_1 : f(q_1) = g(q_1)\}$ on the diagonal pairs, so
set-level equalizers factor through `A-PULLBACK`, as the disposition above notes.

**`A-PUSHOUT` (`pushout(e₁, e₂, e_S; ψ₁, ψ₂)`).** Let $C_1, C_2, S$ be
well-formed CSS states and $\psi_i : Q_S \to Q_i$ ($i = 1, 2$) be total qubit
maps. The quotient $Q_1 \sqcup_{Q_S} Q_2$ has $n$ equivalence classes relabeled
$0, \dots, n - 1$. Each natural row of the card is a subset of $\{0, \dots, n - 1\}$
paired with a sector $\sigma \in \{X, Z\}$. Under the applicability premise that
the natural rows of the two sectors have pairwise even overlap, §4.34
(`wf_constructedState` in Lean) implies that the retained display with
canonically minted identifiers from empty `used` satisfies I1–I5 and ambient
containment. Parameters: $n = |Q_1 \sqcup_{Q_S} Q_2|$ exact;
$k = n - \dim X - \dim Z$ by rank bookkeeping over the retained display;
$w, \kappa, r$ recomputed over the constructed display (§2d.5, §2g).
*Two-code set-level coequalizers:* identifying pairs $(q_1, q_2)$
witnessed by $Q_S$ via $\psi_1, \psi_2$ is the pushout construction itself.

**Distance cells.** Neither `A-PULLBACK` nor `A-PUSHOUT` carries an automatic
distance rule: the naive pullback lower bound $d(A \times_C B) \ge \min(d_A, d_B)$
is `false` (`the left-in-papers note` §6.3), and a general pushout along a
nontrivial shared subcode $S \neq 0$ can drop distance (`the left-in-papers note`
claims 3.5, 4.1), so factor minima do not carry unconditionally. Both ledgers
start at $[0, +\infty)$ per `JUDGMENT_LAYER.md` §2g.

The constructor instances of `OBL-WELL-FORMEDNESS-PRESERVATION` are discharged
by this section for `L-EMPTY`, `L-FREE`, `A-PULLBACK`, and `A-PUSHOUT`. ∎

## 4.44 Nonabelian group inputs for `L-LIFTED`, `L-GROUP-ALGEBRA`, and `L-BALANCED` (`OBL-NONABELIAN-GROUP-INPUTS`, `OBL-WELL-FORMEDNESS-PRESERVATION`)

Dated hand derivation, 2026-11-22. Evidence, not a machine-checked proof. It
covers the generalization of `L-LIFTED`, `L-GROUP-ALGEBRA`, and `L-BALANCED` to
arbitrary finite (abelian or nonabelian) groups $G$ (§2 cards).

**Group presentation and regular representations.** Let $G$ be a finite group
of order $\ell = |G|$ with multiplication $(g, h) \mapsto g h$, identity $e$,
and inverse $g \mapsto g^{-1}$. For $x, y \in \mathbb{F}_2[G]$ (read as subsets
of $G$, with repeated terms cancelling modulo $2$), the antipode involution is
$x^* = \{g^{-1} : g \in x\}$, the left regular matrix $L(x) \in \mathbb{F}_2^{\ell \times \ell}$
has entry $L(x)[h, k] = 1 \iff h k^{-1} \in x$, and the right regular matrix
$R(y) \in \mathbb{F}_2^{\ell \times \ell}$ has entry
$R(y)[h, k] = 1 \iff k^{-1} h \in y$. Because
$(k h^{-1})^{-1} = h k^{-1}$ and $(h^{-1} k)^{-1} = k^{-1} h$ in every group
$G$, the transposes are

$$
L(x)^T[h, k] = L(x)[k, h] = (k h^{-1} \in x) = (h k^{-1} \in x^*) = L(x^*)[h, k],
$$

$$
R(y)^T[h, k] = R(y)[k, h] = (h^{-1} k \in y) = (k^{-1} h \in y^*) = R(y^*)[h, k].
$$

When $G$ is abelian, $h k^{-1} = k^{-1} h$, so $R(y) = L(y)$ entry for entry
and the cyclic-order transitions of §4.34 are unchanged.

**Pairwise even overlap for `L-LIFTED` and `L-GROUP-ALGEBRA` over any finite group.**
In `lift_G(A, B)`, fix an $X$-row index $(a, j, h)$ and a $Z$-row index
$(i, b, h')$. The two rows meet only on the single left block $(i, j)$ (indexed
by $k \in G$) and the single right block $(a, b)$ (indexed by $k' \in G$).
Write $x = A[a, i]$ and $y = B[b, j]$.

- On the left block $(i, j)$, qubit $k \in G$ lies in both rows iff
  $L(x)[h, k] = 1$ and $R(y)[h', k] = 1$, that is:

  $$
  h k^{-1} \in x \quad\text{and}\quad k^{-1} h' \in y.
  $$

- On the right block $(a, b)$, qubit $k' \in G$ lies in both rows iff
  $R(y^*)[h, k'] = 1$ and $L(x^*)[h', k'] = 1$; since
  $(k')^{-1} h \in y^* \iff h^{-1} k' \in y$ and
  $h' (k')^{-1} \in x^* \iff k' (h')^{-1} \in x$, this is:

  $$
  k' (h')^{-1} \in x \quad\text{and}\quad h^{-1} k' \in y.
  $$

Define the two maps $\phi_{h, h'}, \psi_{h, h'} : G \to G$ by

$$
\phi_{h, h'}(k) = h k^{-1} h', \qquad \psi_{h, h'}(k') = h' (k')^{-1} h.
$$

By associativity and the anti-homomorphism law $(u v w)^{-1} = w^{-1} v^{-1} u^{-1}$
in $G$:

$$
\psi_{h, h'}(\phi_{h, h'}(k)) = h' (h k^{-1} h')^{-1} h
= h' \bigl((h')^{-1} k h^{-1}\bigr) h = k,
$$

$$
\phi_{h, h'}(\psi_{h, h'}(k')) = h (h' (k')^{-1} h)^{-1} h'
= h \bigl(h^{-1} k' (h')^{-1}\bigr) h' = k'.
$$

Hence $\phi_{h, h'}$ is a bijection on $G$ with two-sided inverse
$\psi_{h, h'}$. Moreover, for every $k \in G$, setting $k' = \phi_{h, h'}(k) = h k^{-1} h'$
gives

$$
k' (h')^{-1} = (h k^{-1} h') (h')^{-1} = h k^{-1},
\qquad
h^{-1} k' = h^{-1} (h k^{-1} h') = k^{-1} h'.
$$

Thus $\phi_{h, h'}$ restricts to a bijection between the left-block intersection
$\{k \in G : h k^{-1} \in x \wedge k^{-1} h' \in y\}$ and the right-block
intersection $\{k' \in G : k' (h')^{-1} \in x \wedge h^{-1} k' \in y\}$. The
two intersection counts are equal, so their sum is even. By the retained-display
theorem of §4.34 (`wf_constructedState`), `lift_G(A, B)` is well-formed with
$n = \ell (n_A n_B + m_A m_B)$.

For `twoblock_G(a, b)`, the natural check matrices $H_X = [L(a) \mid R(b)]$ and
$H_Z = [R(b)^T \mid L(a)^T] = [R(b^*) \mid L(a^*)]$ are literally row for row
the $1 \times 1$ lifted product `lift_G((a), (b^*))` (since $(b^*)^* = b$), so
pairwise even overlap and output well-formedness follow immediately. For the
logical dimension $k = 2\ell - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)$, let
$J \in \mathbb{F}_2^{\ell \times \ell}$ be the permutation matrix of the
inversion bijection $g \mapsto g^{-1}$ ($J^2 = I_\ell$). Because
$(J L(x) J)[h, k] = L(x)[h^{-1}, k^{-1}] = (h^{-1} k \in x) = (k^{-1} h \in x^*) = R(x^*)[h, k]$ and
$(J R(y) J)[h, k] = R(y)[h^{-1}, k^{-1}] = (k h^{-1} \in y) = (h k^{-1} \in y^*) = L(y^*)[h, k]$, conjugating by
$J$ swaps left and right regular representations with the antipode:
$J L(x) J = R(x^*) = R(x)^T$ and $J R(y) J = L(y^*) = L(y)^T$. Therefore

$$
[R(b)^T \mid L(a)^T] = J\,[L(b) \mid R(a)]\,\begin{bmatrix} J & 0 \\ 0 & J \end{bmatrix},
\qquad
\mathrm{rank}(H_Z) = \mathrm{rank}[R(b)^T \mid L(a)^T] = \mathrm{rank}[L(b) \mid R(a)],
$$

giving the exact dimension

$$
k = 2\ell - \mathrm{rank}[L(a) \mid R(b)] - \mathrm{rank}[L(b) \mid R(a)].
$$

When $G$ is abelian, $R = L$, so swapping the two column blocks gives
$\mathrm{rank}[L(b) \mid L(a)] = \mathrm{rank}[L(a) \mid L(b)]$ and recovers
the abelian closed form $k = 2(\ell - \mathrm{rank}[L(a) \mid L(b)])$ of
§4.34. When $G$ is nonabelian, $\mathrm{rank}[L(a) \mid R(b)]$ and
$\mathrm{rank}[L(b) \mid R(a)]$ need not agree (and $k$ can even be odd): for
example, over the dihedral group $D_4$ of order $8$ ($r^4 = s^2 = 1$,
$s r = r^3 s$, elements $0,\dots,3$ rotations and $4,\dots,7$ reflections) with
$a = \{r, r^3, r s, r^3 s\}$ and $b = \{r^2, r^3, r s, r^2 s\}$, the two-block
code is well-formed with $\mathrm{rank}(H_X) = 4$, $\mathrm{rank}(H_Z) = 3$,
and $k = 16 - 4 - 3 = 9 \neq 2(8 - 4) = 8$. Hence over general nonabelian
groups $k$ is computed by rank bookkeeping (equivalently
$2\ell - \mathrm{rank}[L(a) \mid R(b)] - \mathrm{rank}[L(b) \mid R(a)]$), not
by the abelian equality $\dim X = \dim Z$.

**`L-BALANCED` over any finite group.** Let $\alpha_1$ be a right permutation
action of $G$ on the rows and columns of $H_1$
($\alpha_1(g h) = \alpha_1(h) \circ \alpha_1(g)$) and $\alpha_2$ a left
permutation action of $G$ on the rows and columns of $H_2$
($\alpha_2(g h) = \alpha_2(g) \circ \alpha_2(h)$). On any product of an
$H_1$-index set and an $H_2$-index set, define
$\Phi_g(x, y) = (\alpha_1(g)(x), \alpha_2(g)^{-1}(y))$. Then for all $g, h \in G$,

$$
\Phi_h(\Phi_g(x, y))
= \bigl(\alpha_1(h)(\alpha_1(g)(x)),\; \alpha_2(h)^{-1}(\alpha_2(g)^{-1}(y))\bigr)
= \bigl(\alpha_1(g h)(x),\; (\alpha_2(g) \circ \alpha_2(h))^{-1}(y)\bigr)
= \Phi_{g h}(x, y),
$$

and $\Phi_e(x, y) = (x, y)$, so $\Phi$ is a right group action of $G$ on all
four index-pair sets of `hgp(H₁, H₂)`. Because $H_1$ is equivariant under
$\alpha_1(g)$ and $H_2$ is equivariant under $\alpha_2(g)^{-1}$, $\Phi_g$
commutes with both HGP differentials $\partial_1, \partial_2$ on
$P_2 \to P_1 \to P_0$. Descending to the orbit quotients
$(P_2)_G \to (P_1)_G \to (P_0)_G$ gives $\bar\partial_1 \bar\partial_2 = 0$, so
every natural $X$-row and natural $Z$-row of `balanced_G` have even overlap and
the output is well-formed.

**Lean mechanization.** `lean/CodeCalculus/CayleyGroups.lean` defines the
finite Cayley-group regular representations `cayleyLeftRow` and
`cayleyRightRow` and the right and left permutation actions
(`FiniteRightAction`, `FiniteLeftAction`, `FiniteLeftAction.toRight`).
`lean/CodeCalculus/ConstructorOverlap.lean` mechanizes
the two-sided bijection counting lemma `filter_length_bijection`, the
pairwise even overlap theorems `cayleyTwoblock_naturalOrthogonal` and
`cayleyLift_naturalOrthogonal`, the well-formedness theorems
`wf_cayleyTwoblockState` and `wf_cayleyLiftState`, and a kernel-checked
nonabelian $S_3$ (order 6) instance (`s3_twoblock_wf`), while
`lean/CodeCalculus/BalancedOverlap.lean` mechanizes the orbit-quotient
overlap and well-formedness for nonabelian right/left permutation actions
(`cayleyBalanced_naturalOrthogonal`, `wf_cayleyBalancedState`), and a
kernel-checked nonabelian $S_3$ balanced-product instance (`s3_balanced_wf`),
all with no `sorry` or new axioms. The Lean term grammar carries the
multiplication-table presentation as the productions `liftTable`,
`twoblockTable`, and `balancedTable` (`lean/CodeCalculus/Term.lean`,
`Eval.lean`, `CayleyTables.lean`), whose evaluations are well-formed by the
theorems above. It has no production for the permutation-generator
presentation, which it reads as the table `gensTable d gens`, and it takes the
actions of `balancedTable` per group element only. This section discharges
`OBL-NONABELIAN-GROUP-INPUTS` and the nonabelian instances of
`OBL-WELL-FORMEDNESS-PRESERVATION`. ∎

## 4.45 Conditional distance cells and witness lifting for admitted constructors (`OBL-CONDITIONAL-CONSTRUCTOR-CELLS`, `OBL-PRICED-INPUT-SEMANTICS`)

Dated hand derivation, 2026-11-22. Evidence, not a machine-checked proof. It
covers the conditional distance lower-bound cells and deterministic
factor-to-child witness lifting for `L-HGP`, `L-NESTED-CSS`, `A-CONCAT`,
`A-PRODUCT`, and `A-DOUBLE` (`JUDGMENT_LAYER.md` §2g, §2g.1).

**Priced-hypothesis boundary (`OBL-PRICED-INPUT-SEMANTICS`).** No constructor
computes or validates a distance lower bound: the state transition is unchanged,
and an unpriced constructed ledger starts at $[0, +\infty)$. When a consumer
supplies sourced factor lower bounds, the judgment layer records the resulting
lower endpoint as a `conditional` cell. Conversely, deterministic factor-to-child
witness lifting constructs explicit candidate logical supports in the child
state and validates them against the child's display (`validate_witness`), so a
lifted witness tightens an upper endpoint only when it is a verified logical of
the child state; a supplied lower bound that exceeds a validated witness weight
is refused with `no_derivation`.

1. **`L-HGP` (`hgp(H₁, H₂)`).** Let $H_1 \in \mathbb{F}_2^{m_1 \times n_1}$ and
   $H_2 \in \mathbb{F}_2^{m_2 \times n_2}$. By the `L-HGP` card (§2), the
   $X$-checks are indexed by $(a, j)$ and the $Z$-checks by $(i, b)$, so
   $Z$-logicals live in $\ker H_X \setminus \mathrm{rowspan}(H_Z)$ and
   $X$-logicals in $\ker H_Z \setminus \mathrm{rowspan}(H_X)$. Let
   $d(C_1), d(C_2), d(C_1^T), d(C_2^T) \in \mathbb{N} \cup \{+\infty\}$ denote
   the classical minimum distances of $\ker H_1, \ker H_2, \ker(H_1^T), \ker(H_2^T)$
   ($+\infty$ when the corresponding kernel is $\{0\}$).
   - *Conditional lower-bound cell (Tillich–Zémor 2014):* Under consumer-supplied
     sourced lower bounds $\ell_1 \le d(C_1)$, $\ell_2 \le d(C_2)$,
     $\ell_1^T \le d(C_1^T)$, $\ell_2^T \le d(C_2^T)$,

     $$
     d_X \ge \min(\ell_2, \ell_1^T), \qquad d_Z \ge \min(\ell_1, \ell_2^T),
     \qquad d \ge \min(d_X, d_Z).
     $$

   - *Deterministic witness lifting:* For any nonzero $c_1 \in \ker H_1$ and any
     column $j \in \{0, \dots, n_2 - 1\}$ whose standard basis vector $e_j$ lies
     outside $\mathrm{rowspan}(H_2)$, the left-block support
     $c_1 \otimes e_j = \{i n_2 + j : i \in \mathrm{supp}(c_1)\}$ has even
     overlap with every $X$-row $(a, j')$ (equal to $(H_1 c_1)_a \delta_{j, j'} = 0$)
     and lies outside $\mathrm{rowspan}(H_Z)$ (since projecting to the left
     block modulo $\mathbb{F}_2^{n_1} \otimes \mathrm{rowspan}(H_2)$ leaves
     $c_1 \otimes [e_j] \neq 0$), so it is a valid $Z$-logical witness of
     weight $\mathrm{wt}(c_1)$. Likewise, for $c_2^T \in \ker(H_2^T) \setminus \{0\}$
     and $e_a \notin \mathrm{colspan}(H_1)$, the right-block support
     $e_a \otimes c_2^T = \{n_1 n_2 + a m_2 + b : b \in \mathrm{supp}(c_2^T)\}$
     is a valid $Z$-logical witness of weight $\mathrm{wt}(c_2^T)$.
     Symmetrically, $e_i \otimes c_2$ ($c_2 \in \ker H_2 \setminus \{0\}$,
     $e_i \notin \mathrm{rowspan}(H_1)$) on the left block and
     $c_1^T \otimes e_b$ ($c_1^T \in \ker(H_1^T) \setminus \{0\}$,
     $e_b \notin \mathrm{colspan}(H_2)$) on the right block are valid
     $X$-logical witnesses of weights $\mathrm{wt}(c_2)$ and $\mathrm{wt}(c_1^T)$.

2. **`L-NESTED-CSS` (`nested(H_X, H_Z)`).** By §4.36, an $X$-logical is a vector
   in $\ker H_Z \setminus \mathrm{rowspan}(H_X) \subseteq \ker H_Z \setminus \{0\}$
   and a $Z$-logical is a vector in
   $\ker H_X \setminus \mathrm{rowspan}(H_Z) \subseteq \ker H_X \setminus \{0\}$.
   - *Conditional lower-bound cell:* Given consumer-supplied sourced bounds
     $\ell_X \le d(\ker H_Z)$ and $\ell_Z \le d(\ker H_X)$,

     $$
     d_X \ge \ell_X, \qquad d_Z \ge \ell_Z, \qquad d \ge \min(\ell_X, \ell_Z).
     $$

   - *Deterministic witness lifting:* Any classical codeword $w_X \in \ker H_Z \setminus \mathrm{rowspan}(H_X)$
     (resp. $w_Z \in \ker H_X \setminus \mathrm{rowspan}(H_Z)$) is supported directly on
     $Q = \{0, \dots, n - 1\}$ and validates as an $X$-logical (resp. $Z$-logical)
     witness of weight $\mathrm{wt}(w_\sigma)$.

3. **`A-CONCAT` (`concat(e_O, e_I; \vec B)`).** Let $O$ be the outer CSS state
   partitioned into $n_{\mathrm{out}}$ blocks $B_1, \dots, B_{n_{\mathrm{out}}}$
   of $k_{\mathrm{in}}$ outer qubits each, and $I$ the inner CSS state on
   $n_{\mathrm{in}}$ qubits with dual logical bases
   $(\bar X_1, \dots, \bar X_{k_{\mathrm{in}}})$ and
   $(\bar Z_1, \dots, \bar Z_{k_{\mathrm{in}}})$ (§4.34).
   - *Conditional lower-bound cell:* Every $\sigma$-logical $v$ of the
     concatenated code commutes with all inner checks on every block $j$, so its
     restriction $v^{(j)}$ to block $j$ lies in the inner $\sigma$-normalizer
     and defines an inner logical coordinate tuple $\hat v^{(j)} \in \mathbb{F}_2^{k_{\mathrm{in}}}$.
     Commutation with the lifted outer checks implies that the concatenation
     $\hat v = (\hat v^{(1)}, \dots, \hat v^{(n_{\mathrm{out}})}) \in \mathbb{F}_2^{Q_O}$
     lies in the outer $\sigma$-normalizer, and $v$ is a concatenated
     $\sigma$-stabilizer iff $\hat v$ is an outer $\sigma$-stabilizer and each
     $v^{(j)}$ is an inner $\sigma$-stabilizer. For a non-stabilizer
     $\sigma$-logical $v$, $\hat v$ is a non-stabilizer outer $\sigma$-logical,
     so $|\mathrm{supp}(\hat v)| \ge d_\sigma(O)$. Since each active block $j$
     ($\hat v^{(j)} \neq 0$) contains at most $k_{\mathrm{in}}$ outer qubits of
     $\mathrm{supp}(\hat v)$ and carries a non-stabilizer inner $\sigma$-logical
     $v^{(j)}$ of weight $\mathrm{wt}(v^{(j)}) \ge d_\sigma(I)$, the number of
     active blocks is at least $d_{\mathrm{block},\sigma}(O) \ge \lceil d_\sigma(O) / k_{\mathrm{in}} \rceil$,
     giving under sourced factor bounds $\ell_\sigma(O) \le d_\sigma(O)$ and
     $\ell_\sigma(I) \le d_\sigma(I)$ (or block-distance bound
     $\ell_{\mathrm{block},\sigma}(O) \le d_{\mathrm{block},\sigma}(O)$):

     $$
     d_\sigma \ge \max\bigl(\lceil \ell_\sigma(O) / k_{\mathrm{in}} \rceil,\; \ell_{\mathrm{block},\sigma}(O)\bigr) \cdot \ell_\sigma(I)
     \qquad (\text{so } d_\sigma \ge \ell_\sigma(O) \cdot \ell_\sigma(I) \text{ when } k_{\mathrm{in}} = 1).
     $$

   - *Deterministic witness lifting:* Any outer $\sigma$-logical witness
     $w_O \subseteq Q_O$ lifts block-by-block through the inner $\sigma$-logical
     representatives (placing $\bigoplus_{p : B_j[p] \in w_O} \mathrm{rep}_{\sigma, p}$
     on copy $j$) to a valid concatenated $\sigma$-logical witness of weight at
     most $\mathrm{wt}(w_O) \cdot \max_p \mathrm{wt}(\mathrm{rep}_{\sigma, p})$.

4. **`A-PRODUCT` (`product(e_A, e_B)`).** In the Audoux–Couvreur total complex
   $T = A \otimes B$ (§4.35), the degree-2 qubits are
   $(A_2 \otimes B_0) \oplus (A_1 \otimes B_1) \oplus (A_0 \otimes B_2)$, where
   the central block $A_1 \otimes B_1$ is indexed by pairs $(i, j) \in Q_A \times Q_B$
   at labels $m_Z^A m_X^B + i n_B + j$.
   - *Conditional lower-bound cell:* Under an explicit display-specific
     certificate (`display_certificate`) and consumer-supplied sourced
     Audoux–Couvreur lower bounds $\ell_X, \ell_Z$ (directly as `(d_X, d_Z)`,
     or via multiplicative display-certified factor bounds
     $\ell_\sigma = \underline d_{A,\sigma} \underline d_{B,\sigma}$ when the
     display-specific logical-overlap criterion licenses multiplicative
     scaling; multiplicative scaling is not automatic from factor distances
     alone), $d_\sigma \ge \ell_\sigma$ and $d \ge \min(\ell_X, \ell_Z)$ are
     recorded as conditional cells.
   - *Deterministic witness lifting:* Given a validated $\sigma$-logical witness
     $w_A \subseteq Q_A$ of $A$ and a validated $\sigma$-logical witness
     $w_B \subseteq Q_B$ of $B$, their Kronecker product on the central block
     $A_1 \otimes B_1$,

     $$
     w_A \times w_B = \{m_Z^A m_X^B + i n_B + j : q_i^A \in w_A,\; q_j^B \in w_B\},
     $$

     has weight $\mathrm{wt}(w_A) \cdot \mathrm{wt}(w_B)$. Because every
     opposite-sector natural row restricts on $A_1 \otimes B_1$ to
     $\mathrm{supp}(r_A) \times \{j\}$ or $\{i\} \times \mathrm{supp}(r_B)$, its
     overlap with $w_A \times w_B$ is $|w_A \cap \mathrm{supp}(r_A)| \cdot \mathbf{1}_{j \in w_B}$
     or $\mathbf{1}_{i \in w_A} \cdot |w_B \cap \mathrm{supp}(r_B)|$, both even!
     By Künneth homology injectivity $[w_A] \otimes [w_B] \neq 0 \in H_2(A \otimes B)$,
     $w_A \times w_B$ lies outside the same-sector stabilizer span, so it is a
     valid child $\sigma$-logical witness of weight $\mathrm{wt}(w_A) \cdot \mathrm{wt}(w_B)$.

5. **`A-DOUBLE` (`double_{w,s}(e)`).**
   - *Conditional lower-bound cell:* Given a consumer-supplied sourced cover
     lower bound $\ell_\sigma$ (or, for the empty wiring $w = \varnothing$,
     $\ell_\sigma = \ell_\sigma(C)$ without `conjugate` and
     $\ell_\sigma = \min(\ell_X(C), \ell_Z(C))$ with `conjugate`, since the empty
     wiring is two disjoint copies of $C$ or of $C$ and its sector swap, §4.35),
     the ledger records $d_\sigma \ge \ell_\sigma$.
   - *Deterministic witness lifting:* For a parent $\sigma$-logical witness
     $w_C \subseteq Q_C$, its sheet-$0$ embedding $\{ \iota(q) : q \in w_C \}$,
     its sheet-$1$ embedding $\{ n_C + \iota(q) : q \in w_C \}$ (in sector
     $\bar\sigma$ when `conjugate` is set), and its two-sheet diagonal lift
     $\{ \iota(q), n_C + \iota(q) : q \in w_C \}$ are tested via
     `validate_witness` against the child state and recorded whenever valid.

**Lean mechanization.** `lean/CodeCalculus/PricedInterval.lean` mechanizes
`constructedLedger` and the conditional constructor ledger builders
`hgpConditionalLedger`, `nestedConditionalLedger`, `concatConditionalLedger`
(with general `k_in ≥ 1` and outer block-distance bound via `concatEffOut`,
reducing to `d_{O,σ} · d_{I,σ}` at `k_in = 1` via
`concatConditionalLedger_k1_eq`), `productDirectConditionalLedger`,
`productConditionalLedger`, and `doubleConditionalLedger`, together with their
interval-soundness theorems (`constructedLedger_sound`,
`hgpConditionalLedger_sound`, `nestedConditionalLedger_sound`,
`concatConditionalLedger_sound`, `productDirectConditionalLedger_sound`,
`productConditionalLedger_sound`, `doubleConditionalLedger_sound`), with no
`sorry` or new axioms. This section discharges
`OBL-CONDITIONAL-CONSTRUCTOR-CELLS`. ∎

## 4.46 `L-PAIR-PARTITION`: output well-formedness and parameters (`OBL-WELL-FORMEDNESS-PRESERVATION`)


Dated hand derivation, 2026-11-22. Evidence, not a machine-checked proof. It
covers `L-PAIR-PARTITION` (`pair_partition(p; B_X, B_Z)`), admitted as a
`transition-defined` expression constructor on this date (§2 card).

**Paired relative-affine orthogonality (Okada–Kasai v4, Thm 4, re-derived).**
Let $p \ge 1$ be the lift size, $L \ge 2$ an even number of block columns, and
$B_X \in (\mathbb{Z}_p^\times \times \mathbb{Z}_p)^{J_X \times L}$,
$B_Z \in (\mathbb{Z}_p^\times \times \mathbb{Z}_p)^{J_Z \times L}$ two block
matrices of affine descriptors $(a, b)$ with $\gcd(a, p) = 1$. For a unit
$a \in \mathbb{Z}_p^\times$ and shift $b \in \mathbb{Z}_p$, let $A(a, b)$ be the
$p \times p$ binary permutation matrix with $(A(a, b))_{u, v} = 1$ iff
$v \equiv a u + b \pmod p$. Because $a$ is invertible modulo $p$, the inverse
map is $v \mapsto a^{-1}(v - b) \equiv a^{-1} v - a^{-1} b \pmod p$, so the
transpose is again an affine permutation matrix:

$$
A(a, b)^T = A\bigl(a^{-1} \bmod p,\; (-a^{-1} b) \bmod p\bigr),
$$

and the product of two affine permutation matrices is

$$
A(a_1, b_1)\, A(a_2, b_2) = A\bigl(a_1 a_2 \bmod p,\; (a_2 b_1 + b_2) \bmod p\bigr).
$$

In particular, for block column $c$ and block rows $r$ of $B_X$ and $s$ of
$B_Z$, with $(a^X_{r, c}, b^X_{r, c}) = B_X[r, c]$ and
$(a^Z_{s, c}, b^Z_{s, c}) = B_Z[s, c]$, the block inner product is

$$
A(a^X_{r, c}, b^X_{r, c})\, A(a^Z_{s, c}, b^Z_{s, c})^T
= A\bigl(\alpha_{r, s, c},\; \beta_{r, s, c}\bigr),
$$

where the *relative slope* and *relative shift* are

$$
\alpha_{r, s, c} \equiv a^X_{r, c} (a^Z_{s, c})^{-1} \pmod p,
\qquad
\beta_{r, s, c} \equiv (a^Z_{s, c})^{-1} (b^X_{r, c} - b^Z_{s, c}) \pmod p.
$$

(In the circulant CPM-PP special case $a^X_{r, c} = a^Z_{s, c} = 1$, this
reduces to $\alpha_{r, s, c} = 1$ and the paired-difference shift
$\beta_{r, s, c} \equiv b^X_{r, c} - b^Z_{s, c} \pmod p$.) Under the
pair-partition premise of the card, for each $(r, s)$ the column set
$\{0, \dots, L - 1\}$ partitions into $L/2$ disjoint pairs
$M_{r, s} = \{\{c_1, c_2\}, \dots\}$ such that
$(\alpha_{r, s, c_1}, \beta_{r, s, c_1}) = (\alpha_{r, s, c_2}, \beta_{r, s, c_2})$
for every pair $\{c_1, c_2\} \in M_{r, s}$. Summing over $c \in \{0, \dots, L - 1\}$
over $\mathbb{F}_2$ gives the $(r, s)$ block of $H_X H_Z^T$:

$$
(H_X H_Z^T)_{r, s}
= \sum_{c=0}^{L - 1} A(a^X_{r, c}, b^X_{r, c})\, A(a^Z_{s, c}, b^Z_{s, c})^T
= \sum_{\{c_1, c_2\} \in M_{r, s}} \bigl(A(\alpha_{r, s, c_1}, \beta_{r, s, c_1}) + A(\alpha_{r, s, c_2}, \beta_{r, s, c_2})\bigr)
= 0 \pmod 2.
$$

Hence every natural $X$-row $(r, u)$ and natural $Z$-row $(s, v)$ have even
overlap ($0$ or $2$ common qubits in each paired column $\{c_1, c_2\}$).

**Output well-formedness and parameters.** Every natural row is a subset of
$Q = \{0, \dots, L \cdot p - 1\}$. By the retained-display theorem of §4.34
(`wf_constructedState` in Lean), the retained independent display with
canonically minted identifiers from empty `used` satisfies I1–I5 and ambient
containment (`evalExpr_pairPartition_wf` in `ConstructorAssembly.lean`).
Parameters: $n = L \cdot p$ exact (`evalExpr_pairPartition_n`);
$k = L \cdot p - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)$ by rank bookkeeping
over the retained display, with no closed form claimed; $w, \kappa, r$ are
recomputed over the constructed display (§2d.5, §2g).

**Premises of the Lean rule.** `EvalExpr.pairPartition` carries both
applicability premises of the card. Premise (i) and premise (ii) are in
`pairPartitionTyped`: premise (ii) is `pairPartitionPaired`, which asks that,
for every block-row pair, each relative affine map $(\alpha, \beta)$ occur
an even number of times among the $L$ block columns. A list splits into pairs
of equal entries exactly when every entry has even multiplicity, so this is
the pair partition of the card with the partition left implicit. The rule
also carries the commutation of the natural rows as a separate premise
(`naturalCommuteBool`), and well-formedness is proved from that one. The
implication from premise (ii) to commutation, which is the derivation above,
is not mechanized. The two premises are not equivalent: for $p = 3$, the block
row $B_X$ holding the six affine maps of $\mathbb{Z}_3$ once each, against six
identity blocks in $B_Z$, has commuting natural rows (the six relative maps
sum to twice the all-ones block) and no pair partition. That input has no
derivation (`sixMaps_no_derivation` in `ConstructorAssembly.lean`), and the
consumer refuses it likewise. `PP-SCALE` uses the same typing predicate at
the target size, so its rule carries the pair partition at $P$ as well.

**Distance cells and ceilings.** No constructor computes a distance; the ledger
starts at $[0, +\infty)$ per `JUDGMENT_LAYER.md` §2g. For CPM-PP instances
($a = 1$ everywhere), Okada–Kasai Thm 3 establishes the lift-size-independent
factorial ceiling $d \le (J + 1)!$ (where $J$ is the column block-degree),
whereas APM-PP instances with non-identity unit slopes escape that ceiling.
Both enter only as consumer-supplied/sourced bounds or validated witnesses under
`OBL-PRICED-INPUT-SEMANTICS`, never as automatic cells.

The constructor instance of `OBL-WELL-FORMEDNESS-PRESERVATION` is discharged
by this section for `L-PAIR-PARTITION`. ∎

## 4.47 `PP-SCALE`: output well-formedness and the orthogonality argument (`OBL-PP-SCALE`)

Dated hand derivation, 2026-11-22. Evidence, not a machine-checked proof. It
covers `PP-SCALE` (`pp_scale(e; P)`), promoted from rung 1 to a
`transition-defined` expression constructor on this date (§2 card).

**Orthogonality argument (Kasai 2026, §2.1, re-derived).** Let $C_0$ be a
well-formed PP-presented CSS code at base lift size $P_0$ with pair partition
$M = (M_{r, s})$, Smith-normal-form slope data $(T, U, \mathcal{Q}, (e_j), (\lambda_j))$ (here $\mathcal{Q}$ is the slope-exponent matrix, not the qubit set),
shift SNF matrix $G = V C$, and fixed integer shift vector $\theta$. For each
paired block relation in $M_{r, s}$, the relative-affine condition of §4.46 requires:
(a) the multiplicative slope congruence
$a^X_{r, c_1} (a^Z_{s, c_1})^{-1} \equiv a^X_{r, c_2} (a^Z_{s, c_2})^{-1} \pmod P$,
and (b) the relative-shift congruence
$(a^Z_{s, c_1})^{-1}(b^X_{r, c_1} - b^Z_{s, c_1}) \equiv (a^Z_{s, c_2})^{-1}(b^X_{r, c_2} - b^Z_{s, c_2}) \pmod P$ (reducing to
$b^X_{r, c_1} - b^Z_{s, c_1} \equiv b^X_{r, c_2} - b^Z_{s, c_2} \pmod P$ when $a^Z_{s, c_1} \equiv a^Z_{s, c_2} \pmod P$). For any target lift size $P \ge 2$:

1. *Slopes:* The parametrization sets
   $a_q(P) = \prod_j r_j(P)^{Q_{qj}} \pmod P$ where each root $r_j(P) \in \mathbb{Z}_P^\times$
   satisfies $r_j(P)^{e_j} \equiv 1 \pmod P$ for the SNF invariant factors $e_j$
   of the slope exponent matrix. Because the unimodular SNF multipliers $U, \mathcal{Q}$
   are invertible over $\mathbb{Z}$ independently of $P$, the exponent vector of
   every paired ratio $a^X_{r, c_1} (a^Z_{s, c_1})^{-1} (a^X_{r, c_2})^{-1} a^Z_{s, c_2}$
   lies in the integer lattice spanned by the $e_j$, so every paired slope ratio
   evaluates to $\prod_j (r_j(P)^{e_j})^{m_j} \equiv 1 \pmod P$ for every $P \ge 2$.
2. *Shifts:* The parametrization sets $b(P) = G(P)\,\theta \pmod P$ where
   $G = V C$ is constructed from the integer Smith normal form of the shift
   congruence matrix $K$ ($K G \equiv 0 \pmod P$). Because $K G$ vanishes modulo
   $P$ by SNF invertibility over $\mathbb{Z}$, the shift vector $b(P)$ satisfies
   the paired-difference congruences $K b(P) \equiv 0 \pmod P$ at every $P \ge 2$.

Consequently, for every $(r, s)$ and every paired column $\{c_1, c_2\} \in M_{r, s}$,
the two affine permutation blocks $A(a^X_{r, c_1}(P), b^X_{r, c_1}(P))\, A(a^Z_{s, c_1}(P), b^Z_{s, c_1}(P))^T$
and $A(a^X_{r, c_2}(P), b^X_{r, c_2}(P))\, A(a^Z_{s, c_2}(P), b^Z_{s, c_2}(P))^T$
are identical at target size $P$. Their sum modulo $2$ vanishes on every pair in
$M_{r, s}$, giving $H_X'(P)\, H_Z'(P)^T = 0 \pmod 2$ for every $P \ge 2$. This
is a distinct proof shape from direct-sum orthogonality (disjoint supports) and
graft orthogonality (coverage guard).

**What this derivation does and does not establish.** Output well-formedness of
$C'$ follows from applicability premise (vi) (pairwise even overlap of the
generated natural rows) together with `wf_constructedStateFrom`
(`ConstructorWellFormedness.lean`); that part is mechanized
(`evalExpr_ppScale_wf`). The further claim that the PP conditions at the base
size $P_0$ imply orthogonality at *every* $P \ge 2$ is cited from Kasai 2026,
\S2.1 → §2.1, and is **not** derived here: steps 1 and 2 above use the
slope-exponent matrix and the shift congruence matrix $K$, both of which depend
on $P$ (the roots $r_j(P)$ are taken modulo $P$), so "the integer Smith normal
form of $K$" is not one fixed object for all $P$, and the inference
"$K G$ vanishes modulo $P$ by SNF invertibility over $\mathbb{Z}$" is not an
argument as written. The step may hold in the paper; it is not shown in this
repository. Consequently `OBL-PP-SCALE` is `proved` only for the well-formedness
that follows from (vi); the all-$P$ orthogonality statement is `proposed
(classical)` (cited, not derived).

**Fresh-namespace update and canonical minting.** The output state $C'$ is built
on the fresh qubit namespace $Q' = \{0, \dots, L \cdot P - 1\}$ of size
$n' = L \cdot P$. The natural $X$- and $Z$-rows are passed through the retained
independent display (§4.34), with row identifiers minted canonically starting
from $\mathsf{used}_0$ (`constructedStateFrom s0.used` in
`lean/CodeCalculus/Constructors.lean`): each retained row receives the least
identifier in the fixed 70,000-name enumeration not yet in the running `used`
set, so every newly minted identifier is disjoint from $\mathsf{used}_0$, and
$\mathsf{used}'$ is the union of $\mathsf{used}_0$ with the newly minted
identifiers. No mutation of $C_0$ occurs. By `wf_constructedStateFrom`
(`ConstructorWellFormedness.lean`), pairwise even overlap of the natural rows
implies that $C'$ satisfies I1–I5 and ambient containment
(`evalExpr_ppScale_wf` in `ConstructorAssembly.lean`).

**$k' > 0$ premise (not automatic) and reproduction check.** The logical
dimension is $k' = L \cdot P - \mathrm{rank}(H_X') - \mathrm{rank}(H_Z')$ by
rank bookkeeping over the retained display. As Kasai §2.1 notes, positivity
$k' > 0$ is not automatic at arbitrary $P$; the card carries $k' > 0$ as
applicability premise (v), so $k' \le 0$ yields no derivation (`NoDerivation` in
the consumer) rather than a malformed state. At $P = P_0$, evaluating the bundle
reproduces the original arrays (premise (iii)), checked before admission.

**Parameters and distance cells.** $n' = L \cdot P$ exact (`evalExpr_ppScale_n`);
$k'$ exact by rank bookkeeping; $w' = L$ carries (each natural row has one 1 in each of the $L$ block columns)
(each $A(a, b)$ is a permutation matrix with one $1$ per row and column); $r'$
and Tanner connectivity $\kappa'$ are recomputed from the generated display. No
automatic distance rule is attached: $d, d_X, d_Z$ are `unavailable` automatically unless
a supplied interval $[d_{\mathrm{lo}}, d_{\mathrm{hi}}]$ is recorded as a priced
hypothesis (`JUDGMENT_LAYER.md` §2g), in which case the consumer records a
`conditional` cell and checks interval shape only (`OBL-PRICED-INPUT-SEMANTICS`).
The conjectured finite structural upper bound $B$ is a separate family-level
rule (`JUDGMENT_LAYER.md` §2l), marked `conjectural`, scoped as an upper ceiling
with monotonicity not assumed, and mints no taxonomy operation ID.

The obligations `OBL-PP-SCALE` and the `PP-SCALE` constructor instance of
`OBL-WELL-FORMEDNESS-PRESERVATION` are discharged at the hand-derivation and
state-well-formedness level by this section. ∎

## 4.48 `E-SPLIT`: separating deletion, derived judgments, conditional cell, and instance-contract audit

Dated hand derivation, 2026-11-25 (following the maintainer decision
admitting the separating deletion `split(Q_A; R)` at `transition-defined`
and refusing the two-state projection; derives and records the normative
counterpart of the `E-SPLIT` design proposal). Evidence, not a proof-assistant
certificate by itself; mechanized counterparts in `lean/CodeCalculus/`
(`Term.lean`, `Eval.lean`, `SplitCommand.lean`, `Soundness.lean`,
`Transport.lean`, `SeamChains.lean`, `ExpandedSoundness.lean`,
`Gate6Soundness.lean`, `Gate6Exact.lean`, `PricedInterval.lean`) are noted
inline.

**Setting.** Let $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ be a
well-formed state. For a sector $\sigma \in \{X, Z\}$ write $\tau$ for the
other sector, $S_\sigma(C)$ for the span of the displayed $\sigma$-rows,
$N_\sigma(C)$ for the set of $\sigma$-type vectors on $Q$ with even overlap
against every displayed $\tau$-row, and $d_\sigma(C) = \min\{\mathrm{wt}(v) :
v \in N_\sigma(C) \setminus S_\sigma(C)\}$ (with $+\infty$ when empty). Let
$(Q_A, R)$ be a cut of $C$: a finite set $Q_A \subseteq Q$ of distinct qubit
labels with complement $Q_B = Q \setminus Q_A$, and an explicit finite set $R$
of distinct generator identifiers. A displayed row $\rho$ *crosses* $Q_A$ when
$\mathrm{supp}(\rho) \cap Q_A \neq \varnothing$ and
$\mathrm{supp}(\rho) \cap Q_B \neq \varnothing$. A state $D$ is *separated at*
$Q_A$ when no displayed row of $D$ crosses $Q_A$. For a vector $v$ on $Q$,
write $v_A = v \cap Q_A$ and $v_B = v \cap Q_B$. For a state $D$ separated at
$Q_A$, the *restriction display* $D|_A$ is the pair of $Q_A$ and the displayed
rows of $D$ supported in $Q_A$ (and $D|_B$ likewise). A restriction display
carries well-defined row spaces, normalizers, logical dimension, and sector
distances, but is not a state because it carries no canonical `used` set.

**1. Factorization over `C-DELETE-CHECK` (`OBL-DERIVED-TERM-FACTORIZATION`).**
Let $r_1, \ldots, r_t$ be any duplicate-free enumeration of $R$ ($t = |R|$),
and let $m_R = \mathrm{delete}_{r_1}; \cdots; \mathrm{delete}_{r_t}$ (with
$m_\varnothing = \mathrm{skip}$).

*Claim.* On a well-formed state $C$, $\mathrm{Eval}(\mathrm{split}_{Q_A; R},
C, C')$ holds iff (a) $Q_A \subseteq Q$, (b) every displayed row of $C$
crossing $Q_A$ has its identifier in $R$, and (c) $\mathrm{Eval}(m_R, C, C')$.

*Proof.* ($\Rightarrow$) Suppose $\mathrm{Eval}(\mathrm{split}_{Q_A; R}, C,
C')$. Premises (1)–(3) of the §2 card supply (a), (b), and that every
$r_i \in R$ is displayed in $C$. By induction on $t$: for $t = 0$, $C' = C$
and $\mathrm{Eval}(\mathrm{skip}, C, C)$. For $t \ge 1$, $r_1$ is displayed in
$C$ and is independent of the other displayed rows of its sector by I2, so
$\mathrm{Eval}(\mathrm{delete}_{r_1}, C, C_1)$ where $C_1$ is well-formed
(§4.7) and still displays $r_2, \ldots, r_t$ (as the identifiers are distinct).
By the inductive hypothesis $\mathrm{Eval}(m_{R \setminus \{r_1\}}, C_1, C')$,
and `C-SEQUENCE` yields $\mathrm{Eval}(m_R, C, C')$. Its final state removes
exactly the rows with identifier in $R$, retains order, leaves $Q$ and `used`
unchanged, and matches $C'$. ($\Leftarrow$) If $\mathrm{Eval}(m_R, C, C')$,
then by induction on $t$ every $r \in R$ is displayed in $C$ and distinct, and
$C'$ equals the §2 state update; together with (a) and (b), all premises of
$\mathrm{Eval}(\mathrm{split}_{Q_A; R}, C, C')$ hold. The update is
independent of the enumeration order of $R$ (`OBL-ORDER-INDEPENDENT-DELETION`,
§4.15). Mechanized in `lean/CodeCalculus/SplitCommand.lean`
(`eval_split_iff_eval_splitCommand`, `eval_splitCommand_iff`). $\square$

**2. Output well-formedness (`OBL-WELL-FORMEDNESS-PRESERVATION`), determinism
(`OBL-PRIMITIVE-DETERMINISM`), `steps` inertness (`OBL-SKIP-IDENTITY`), and
sequencing (`OBL-SEQUENCE-ASSOCIATIVITY`).**

- *Well-formedness.* By item 1 and $t$-fold application of §4.7 (`C-DELETE-CHECK`
  preserves I1–I5 and ambient containment in $\mathbb{F}_2^Q$), $C'$ is
  well-formed (`wf_of_eval_all` in `GraftWellFormedness.lean` /
  `wf_deleteAll` in `SplitCommand.lean`).
- *Determinism and $\equiv$-invariance.* The state update is a single-valued
  function of $(C, Q_A, R)$ (`eval_unique` in `Eval.lean`). Because the
  applicability premises and the filter $\rho.\mathrm{id} \notin R$ depend only
  on the set of displayed rows, $Q$, and `used` — never on display list order —
  and nothing is minted, `E-SPLIT` is invariant modulo $\equiv$ under
  row-order permutations of $C$.
- *`steps` inertness and sequencing.* No premise of the `E-SPLIT` card reads
  `steps`, so §4.6 (`OBL-SKIP-IDENTITY`) and §4.8 / §1a
  (`OBL-SEQUENCE-ASSOCIATIVITY`, `denote_eval`) extend directly to
  `Command.split`.

**3. Structural, layout, Tanner-connectivity, gate-realization, future-$\Pi$,
and `W13` effects.**

- *Namespace and dimension.* Each deletion preserves $Q$ and raises $k$ by $1$
  (§4.1), so $n' = n$ and $k' = k + t$ (`stateK_of_eval_split`).
- *Separation.* By premise (3), every displayed row of $C$ crossing $Q_A$ is
  removed, so no displayed row of $C'$ crosses $Q_A$: $C'$ is separated at
  $Q_A$ (`separated_deleteAll`).
- *Weight $w$ and layout radius $r$.* Removing rows cannot raise a maximum over
  displayed rows, so $w' = \max\{\mathrm{wt}(\rho) : \rho \in \mathit{rows}'\}
  \le w$ and, with unchanged layout $\lambda' = \lambda$ (honesty preserved, as
  $Q' = Q$), $r' = \max\{\mathrm{diam}_\lambda(s) : s \in \mathit{rows}'\} \le
  r$ (`JUDGMENT_LAYER.md` §2d.5; `OBL-LOCALITY-TRANSPORT`).
- *Tanner connectivity $\kappa$.* Recomputed by finite traversal over
  $\mathit{rows}'$. Deleting checks can disconnect the graph ($\kappa'$ can
  increase, i.e., connectivity can decrease); specifically, because $C'$ is
  separated at $Q_A$, no edge of the combined $X$+$Z$ Tanner graph joins $Q_A$
  to $Q_B$, so whenever both $Q_A$ and $Q_B$ are nonempty $\kappa(C') \ge 2$
  and the child is disconnected (`OBL-TANNER-CONNECTIVITY-TRANSPORT`).
- *Gate-realization rows (`JUDGMENT_LAYER.md` §2h).* $\mathsf{preserves}_U$
  does **not** carry (`false`): taking $Q = \{0, 1\}$, $X$-row $\{0, 1\}$,
  $Z$-row $\{0, 1\}$ with $G_1 = X_0, G_2 = X_1$, $\epsilon = (+1, -1)$ at
  $\pi/4$, the split at $(Q_A = \{0\}, R = \{r_{X_0 X_1}\})$ is the $t = 1$
  deletion counterexample of §4.37. The equal-syndrome weight floor $\omega \ge
  \lceil L_d' / 2 \rceil$ carries by weakening from the child's full-distance
  lower endpoint $L_d'$.
- *Future-$\Pi$ fields (`STATE_MODEL.md` §1a).* Iterating argument (a) of
  `STATE_MODEL.md` §1a $t$ times: every entry of $\mathsf{log}$ survives and
  no two entries merge (the field is unchanged, and is not complete whenever
  $t > 0$ because $k' = k + t$); every entry of $\mathsf{bd}$ likewise survives
  unchanged (segments are unchanged and still satisfy (B1)–(B2)).
- *`W13` generator-referencing claim (`JUDGMENT_LAYER.md` §4).* By the state
  update, a row $(r, \sigma, S)$ is displayed in $C'$ iff it was displayed in
  $C$ and $r \notin R$ (`mem_deleteAll_rows`). Hence: for $r \notin R$,
  $\mathsf{gen}_i(r, \sigma, S)$ transports to $\mathsf{gen}_{i+1}(r, \sigma,
  S)$ (`Derives.genSplit`); for $r \in R$, no row of $C'$ carries identifier
  $r$, so $\mathsf{gen}_{i+1}(r, \sigma, S)$ holds for no $\sigma, S$ and has
  no derivation (`not_derivable_gen_of_split`). The seam condition is
  discharged automatically on chains containing `Command.split`
  (`SeamChains.lean`).

**4. Block-minimum decomposition.** Let $A' = C'|_A$ and $B' = C'|_B$.

1. Because $C'$ is separated at $Q_A$, every displayed $\sigma$-row of $C'$
   lies in $Q_A$ or in $Q_B$, so $S_\sigma(C') = S_\sigma(A') \oplus
   S_\sigma(B')$ on disjoint coordinates. Ranks add, and with
   $|Q| = |Q_A| + |Q_B|$ we obtain $k(C') = k(A') + k(B')$.
2. Every displayed $\tau$-row of $C'$ lies inside $Q_A$ or inside $Q_B$, so a
   $\tau$-row in $Q_A$ has the same overlap with $v$ as with $v_A$ (and
   likewise on $Q_B$). Hence $v \in N_\sigma(C') \iff (v_A \in N_\sigma(A')
   \wedge v_B \in N_\sigma(B'))$.
3. As in §4.4: any $u \in N_\sigma(A') \setminus S_\sigma(A')$ (extended by
   zero on $Q_B$) lies in $N_\sigma(C') \setminus S_\sigma(C')$ with the same
   weight (and symmetrically for $B'$), giving
   $d_\sigma(C') \le \min(d_\sigma(A'), d_\sigma(B'))$. Conversely, any
   $v \in N_\sigma(C') \setminus S_\sigma(C')$ satisfies $v_A \notin
   S_\sigma(A')$ or $v_B \notin S_\sigma(B')$ by step 1; by step 2 that
   component is a $\sigma$-logical of its block, and
   $\mathrm{wt}(v) = \mathrm{wt}(v_A) + \mathrm{wt}(v_B) \ge
   \mathrm{wt}(v_{\text{part}})$, giving the reverse inequality.

Therefore, in each sector $\sigma \in \{X, Z\}$, under the $+\infty$
convention,
$$
d_\sigma(C') = \min\bigl(d_\sigma(C'|_A),\, d_\sigma(C'|_B)\bigr).
$$
Mechanized in `lean/CodeCalculus/SplitCommand.lean`
(`exactDistanceExt_separated_eq_min`). $\square$

**5. Price decomposition, non-increase, and lower-endpoint refutation.**
Deleting rows shrinks the span and enlarges the normalizer, while I1 gives
$S_\sigma(C) \subseteq N_\sigma(C)$:
$$
S_\sigma(C') \subseteq S_\sigma(C) \subseteq N_\sigma(C) \subseteq N_\sigma(C').
$$
Hence the child's $\sigma$-logicals partition into three disjoint sets: parent
logicals $N_\sigma(C) \setminus S_\sigma(C)$, *promoted* vectors
$S_\sigma(C) \setminus S_\sigma(C')$, and *exposed* vectors
$N_\sigma(C') \setminus N_\sigma(C)$. Writing $w_{\mathrm{del},\sigma}$ and
$w_{\mathrm{exp},\sigma}$ for the minimum weights of the promoted and exposed
sets ($+\infty$ when empty),
$$
d_\sigma(C') = \min\bigl(d_\sigma(C),\, w_{\mathrm{del},\sigma},\, w_{\mathrm{exp},\sigma}\bigr).
$$
Mechanized in `lean/CodeCalculus/SplitCommand.lean`
(`exactDistanceExt_split_eq_min_price`). In particular:

- *Non-increase:* $d_\sigma(C') \le d_\sigma(C)$ and $d(C') \le d(C)$
  (`exactDistanceExt_split_le`, or §4.5 iterated $t$ times).
- *Block pricing identity:* combining items 4 and 5,
  $\min(d_\sigma(A'), d_\sigma(B')) = \min(d_\sigma(C), w_{\mathrm{del},\sigma},
  w_{\mathrm{exp},\sigma})$, so supplied block intervals price the split without
  needing $w_{\mathrm{del},\sigma}$ or $w_{\mathrm{exp},\sigma}$.
- *Lower-endpoint refutation:* unpriced lower endpoints do **not** carry.
  Taking the glued counterexample of §4.33 ($Q_A = \{0, 1\}$ with $Z$-row
  $\{0, 1\}$, $Q_B = \{2, 3\}$ with $Z$-row $\{2, 3\}$, glued by the $X$-row
  $\{0, 1, 2, 3\}$), the parent has $d_Z = 2$; splitting at $(Q_A, R_{\mathrm{seam}})$
  exposes weight-1 $Z$-logical $\{0\}$, dropping $d_Z$ from $2$ to $1$. Exact
  unpriced post-split distances are `unavailable` (`JUDGMENT_LAYER.md` §2b,
  §2f). $\square$

**6. Conditional cell soundness (`OBL-GATE6-CSS-EXTENSIONS`,
`OBL-PRICED-INPUT-SEMANTICS`).**
Let the parent ledger carry sound intervals $[L_\sigma, U_\sigma]$ for
$d_\sigma(C)$ and $[L, U]$ for $d(C)$.

- *Unpriced transformer:* maps $[L_\sigma, U_\sigma] \mapsto [0, U_\sigma]$
  and $[L, U] \mapsto [0, U]$ (tightened by child-valid witnesses, or
  $[+\infty, +\infty]$ when $k' = 0$). Sound by $d_\sigma(C') \le d_\sigma(C)$
  and $0 \le d_\sigma(C')$, and monotone in interval refinement.
- *Priced block-interval transformer:* given consumer-supplied intervals
  $[L_A, U_A]$ containing $d_\sigma(C'|_A)$ and $[L_B, U_B]$ containing
  $d_\sigma(C'|_B)$ (with a nonempty evidence reference), the transformer
  emits
  $$
  \bigl[\min(L_A, L_B),\; \min(U_A, U_B, U_\sigma)\bigr]
  $$
  in sector $\sigma$, and for $d$ (when both sectors are priced) the
  endpoint-by-endpoint minimum of the two priced sector intervals intersected
  with $U$. Because $d_\sigma(C') = \min(d_\sigma(C'|_A), d_\sigma(C'|_B))
  \le d_\sigma(C)$ (items 4 and 5) and $\min$ is monotone in every argument,
  $L_A \le d_\sigma(A') \le U_A$, $L_B \le d_\sigma(B') \le U_B$, and
  $d_\sigma(C) \le U_\sigma$ imply
  $\min(L_A, L_B) \le d_\sigma(C') \le \min(U_A, U_B, U_\sigma)$. Contradictory
  endpoints ($\min(L_A, L_B) > \min(U_A, U_B, U_\sigma)$ or a child witness
  below the lower bound, or infinite lower bound when $k' > 0$) yield
  `no_derivation`. The consumer checks input shape and structural consistency
  only, never the truth of the supplied block bounds. Mechanized in
  `lean/CodeCalculus/SplitCommand.lean` (`splitLedger_unpriced_sound`,
  `splitLedger_priced_sound`, `splitLedger_priced_monotone`),
  `Gate6Soundness.lean`, and `Gate6Exact.lean`. $\square$

**7. Partial inverse law against `E-GLUE` (and `C-ADD-CHECK`).**
Let $C = \mathrm{glue}(A, B; \vec u)$ be a valid `E-GLUE` output (§4.31) on
disjoint well-formed factors $A$ and $B$, and let $R_{\mathrm{seam}}$ be the
set of canonically minted seam identifiers. Because every factor row lies
entirely in $Q_A$ or in $Q_B$, every row of $C$ crossing $Q_A$ is a seam row,
so $(Q_A, R_{\mathrm{seam}})$ is an applicable cut of $C$ (even when some
seam checks lie entirely inside one factor — the reason $R$ is explicit typed
input). Evaluating $\mathrm{split}_{Q_A; R_{\mathrm{seam}}}$ on $C$ yields a
state $C'$ with $Q' = Q(A \oplus B)$, $\mathit{rows}' = \mathit{rows}(A \oplus
B)$ in the same order, and
$\mathsf{used}' = \mathsf{used}_A \cup \mathsf{used}_B \cup R_{\mathrm{seam}}$
(`deleteAll_glueState_Q`, `deleteAll_glueState_rows`,
`deleteAll_glueState_used` in `SplitCommand.lean`). For nonempty seams $C'$ is
not $\equiv$ to $A \oplus B$ because $\equiv$ compares `used`; this is the
batch form of the add-then-delete law of §4.9. Conversely, re-adding the
supports of the deleted rows of an `E-SPLIT` by `C-ADD-CHECK` restores both
row spaces with fresh canonical identifiers and grown `used` (batch form of
delete-then-add, §4.9). Moreover, by items 4 and 5, splitting a glue gives
$\min(d_\sigma(A), d_\sigma(B)) = d_\sigma(C') \le d_\sigma(C)$, recovering
the §4.31 lower bound, and the promoted/exposed sets of item 5 correspond to
the class-pair sets $W_\sigma$ and $(L_\sigma(A) \times L_\sigma(B)) \setminus
K_\sigma$ of §4.33. $\square$

**8. Display dependence and row-space cut rank.**
Whether a row crosses $Q_A$ depends on the display: on $Q = \{0, 1, 2, 3\}$
with $Q_A = \{0, 1\}$, the $X$-display $\{\{0, 1\}, \{0, 1, 2, 3\}\}$ has one
crossing row while $\{\{0, 1\}, \{2, 3\}\}$ spans the same row space with zero
crossing rows. For any sector $\sigma$ with row space $S = S_\sigma(C)$, let
$S_A = \{v \in S : \mathrm{supp}(v) \subseteq Q_A\}$ and
$S_B = \{v \in S : \mathrm{supp}(v) \subseteq Q_B\}$. Then:

1. $S_A \cap S_B = \{0\}$, so $S_A \oplus S_B \subseteq S$.
2. Every non-crossing displayed $\sigma$-row lies in $S_A$ or in $S_B$. By I2
   the displayed $\sigma$-rows are independent, so at most $\dim S_A + \dim S_B$
   of them do not cross, and at least $c_\sigma = \dim S - \dim S_A - \dim S_B$
   cross.
3. Completing a basis of $S_A$ and a basis of $S_B$ to a basis of $S$ gives a
   display with exactly $c_\sigma$ crossing rows, reachable by `P-REBASE`
   (`OBL-REBASE-GENERATION`, §4.26).
4. $S_A = \ker(v \mapsto v|_B)$ and $S_B = \ker(v \mapsto v|_A)$ on $S$, so
   by rank-nullity $\dim S_A = \dim S - \operatorname{rank}(S|_B)$ and
   $\dim S_B = \dim S - \operatorname{rank}(S|_A)$, giving
   $$
   c_\sigma = \operatorname{rank}(S|_A) + \operatorname{rank}(S|_B) - \operatorname{rank}(S).
   $$

Thus every split at $Q_A$ satisfies $k' - k \ge c_X + c_Z$, with equality
attainable after `P-REBASE`. Rebasing is kept separate from `E-SPLIT` so that
`E-SPLIT` mints nothing. $\square$

**9. Refusal of the two-state projection.** Returning the two restriction
displays $C'|_A$ and $C'|_B$ as separate states is refused by maintainer
decision (2026-11-25): (i) `Eval` relates one state to one state, so a
two-output command would be a production of a new form, a shape change that
is never folded (`VERSIONING.md` §4.1); (ii) no
kernel rule removes qubits while preserving block distance; and (iii) `used`
has no canonical partition because retired identifiers carry no row and belong
to neither block.

**10. Instance-contract audit (`VERSIONING.md` §4.2, binding from 2026-11-24).**
Every item of [`VERSIONING.md`](VERSIONING.md) §4.2 is satisfied at admission,
so `E-SPLIT` enters `stdCSS-3` at patch level without re-opening any
re-discharge obligation:

1. *Taxonomy ID, production, update-ownership row:* `E-SPLIT` in
   `TAXONOMY.md` §1/§2.11; `m ::= \mathrm{split}_{Q_A; R}` in
   `TERM_LANGUAGE.md` §1–§2 (`Command.split` in `Term.lean`); update-ownership
   row in `STATE_MODEL.md` §4 and `machine/state.json`.
2. *Card and output well-formedness:* §2 card above and item 2 of this section
   (`OBL-WELL-FORMEDNESS-PRESERVATION`; mechanized in `GraftWellFormedness.lean`
   / `SplitCommand.lean`, `wf_of_eval_all`).
3. *Single-valuedness and `steps` inertness:* item 2 above
   (`OBL-PRIMITIVE-DETERMINISM`, `OBL-SKIP-IDENTITY`,
   `OBL-SEQUENCE-ASSOCIATIVITY`; mechanized across `Command` in `Eval.lean` and
   `KernelObligations.lean`).
4. *Structural carry cells and `OBL-JUDGMENT-SOUNDNESS` rows:* $n, k, w, r,
   \kappa$, unpriced $d_X/d_Z/d$, $\mathsf{preserves}_U$ (`false`), $\omega$
   (weakening), and `W13` $\mathsf{gen}_i$ recorded in `JUDGMENT_LAYER.md`
   §2a–§2c, §2d.5, §2f, §2h, §4, and `CLAIMS.md`; mechanized in `Soundness.lean`,
   `SeamChains.lean`, and `ExpandedSoundness.lean` (`ext_judgment_soundness`).
5. *Conditional cell format, status, and priced input semantics:* §2a/§2b/§2c/§2f
   (`split_block_intervals`, status `conditional`, `OBL-PRICED-INPUT-SEMANTICS`,
   `OBL-GATE6-CSS-EXTENSIONS`); consumer path in `machine/state.py`,
   `machine/intervals.py`, `machine/sequence.py`, and transcriptions in
   `machine/semantics.json`, `machine/consumer.json`, `machine/state.json`,
   `machine/operation_registry.json`.
6. *Fragment-restricted metatheorems:*
   - `OBL-DERIVED-TERM-FACTORIZATION`: **inside the fragment**, proved in item 1
     (`eval_split_iff_eval_splitCommand`);
   - `OBL-JUDGMENT-TRANSPORT`: **inside the fragment** (unary command), positive
     and `W13` halves proved in item 3 (`Soundness.lean`, `Transport.lean`,
     `SeamChains.lean`);
   - `OBL-GATE6-CSS-EXTENSIONS`: **inside the fragment**, interval transformer
     proved sound and monotone in item 6 (`Gate6Soundness.lean`,
     `Gate6Exact.lean`, `SplitCommand.lean`);
   - `OBL-ORDER-INDEPENDENT-DELETION`: restricted to pure `C-DELETE-CHECK` /
     `C-SEQUENCE` batches (`E-SPLIT` lies outside as syntax and invokes it for
     order-independence over $R$);
   - `OBL-CROSS-SECTOR-PERMUTATION`, `OBL-FIXED-NAMESPACE-REACHABILITY`,
     `OBL-PRESENTATION-CONJUGATION`, `OBL-PRICED-INTERVAL-SOUNDNESS`:
     `E-SPLIT` lies **explicitly outside** each restricted fragment (for
     `OBL-PRICED-INTERVAL-SOUNDNESS`, the core §8.3 slice covers kernel +
     `E-GRAFT`, while `E-SPLIT` is covered by `OBL-GATE6-CSS-EXTENSIONS`). ∎




## 4.49 Coset inputs for `L-LIFTED` (`OBL-COSET-LIFT-INPUTS`, `OBL-WELL-FORMEDNESS-PRESERVATION`)

Dated hand derivation, 2026-11-26. This is evidence, not a
machine-checked proof: the derivation has no Lean counterpart yet. It covers
the optional subgroup argument of `lift_G(A, B)` (§2 card).

**Inputs.** Take a finite group $G$ as in §4.44 and a subgroup $H \le G$
generated by a supplied list of elements. Let $N = N_G(H)$ be its normalizer.
The base matrix $A$ lies in $\mathbb{F}_2[G]^{m_A \times n_A}$ and $B$ lies in
$\mathbb{F}_2[N]^{m_B \times n_B}$. The left cosets $\Omega = G/H$ are
enumerated by the least enumeration index of their members, and
$\ell_H = |\Omega| = [G:H]$.

**Actions.** For $g \in G$ let $\lambda_g(cH) = gcH$. This is well defined
because $c' = ch$ gives $gc'H = gchH = gcH$. For $n \in N$ let
$\rho_n(cH) = cnH$. This is well defined because $c' = ch$ gives
$c'nH = cn(n^{-1}hn)H = cnH$, and $n^{-1}hn \in H$ is exactly $n \in N$. For a
term outside $N$ the map is in general not well defined, which is why such a
term in $B$ is malformed at the encoding. The two actions commute:
$\lambda_g(\rho_n(cH)) = gcnH = \rho_n(\lambda_g(cH))$.

**Matrices.** Let $P_g, Q_n \in \mathbb{F}_2^{\Omega \times \Omega}$ be the
permutation matrices with $P_g[\eta, \kappa] = 1 \iff \eta = \lambda_g(\kappa)$
and $Q_n[\eta, \kappa] = 1 \iff \eta = \rho_n(\kappa)$. Put
$L_H(x) = \sum_{g \in x} P_g$ for $x \in \mathbb{F}_2[G]$ and
$R_H(y) = \sum_{n \in y} Q_n$ for $y \in \mathbb{F}_2[N]$. An entry is now a
parity of a count, not an indicator, because distinct terms can send one coset
to another. Since a permutation matrix is orthogonal, $P_g^T = P_{g^{-1}}$ and
$Q_n^T = Q_{n^{-1}}$. Hence

$$
L_H(x)^T = L_H(x^*), \qquad R_H(y)^T = R_H(y^*),
$$

where $y^* \in \mathbb{F}_2[N]$ because $N$ is a subgroup. Because the actions
commute, $P_g Q_n = Q_n P_g$, so $L_H(x) R_H(y) = R_H(y) L_H(x)$ over
$\mathbb{F}_2$ by bilinearity.

**State update.** The update is that of §2 with $G$ replaced by $\Omega$ as
the block index. Left qubits $(i, j, \kappa)$ sit at
$(i n_B + j)\ell_H + \mathrm{idx}(\kappa)$ and right qubits $(a, b, \kappa)$
at $n_A n_B \ell_H + (a m_B + b)\ell_H + \mathrm{idx}(\kappa)$. The natural
$X$-row $(a, j, \eta)$ carries row $\eta$ of $L_H(A[a, i])$ on the left
blocks $(i, j)$ and row $\eta$ of $R_H(B[b, j]^*)$ on the right blocks
$(a, b)$. The natural $Z$-row $(i, b, \eta)$ carries row $\eta$ of
$R_H(B[b, j])$ on the left blocks $(i, j)$ and row $\eta$ of
$L_H(A[a, i]^*)$ on the right blocks $(a, b)$.

**Pairwise even overlap.** Fix an $X$-row $(a, j, \eta)$ and a $Z$-row
$(i, b, \eta')$, and write $x = A[a, i]$ and $y = B[b, j]$. The two rows share
only the left block $(i, j)$ and the right block $(a, b)$. Their overlap
parity is

$$
\bigl(L_H(x) R_H(y)^T\bigr)[\eta, \eta'] + \bigl(R_H(y^*) L_H(x^*)^T\bigr)[\eta, \eta']
= \bigl(L_H(x) R_H(y^*) + R_H(y^*) L_H(x)\bigr)[\eta, \eta'] = 0
$$

over $\mathbb{F}_2$, by the transposes and by commutation. So the natural rows
have pairwise even cross-sector overlap, and the retained display (§4.34) is a well-formed state
on the fresh namespace: `OBL-WELL-FORMEDNESS-PRESERVATION` for this input
class.

**Parameters.** $n = \ell_H(n_A n_B + m_A m_B)$, exactly, by the label
layout. $k$ is the rank bookkeeping of the display, with no closed form
claimed. The source's representation-theoretic dimension formula for odd
$|G|$ is not transcribed, since $k$ is computed exactly. No distance rule is
attached, and the conditional cells of §4.45 apply unchanged.

**Conservativity.** With $H = \{e\}$ every coset is a singleton,
$\mathrm{idx}(\{g\}) = \mathrm{idx}(g)$, $N = G$, $P_g$ is the matrix of
$L(\{g\})$ and $Q_n$ is the matrix of $R(\{n\})$ (§4.44). The evaluation is
therefore that of `lift_G(A, B)` row for row. With $H = G$ there is one coset,
every $L_H(x)$ and $R_H(y)$ is the parity $|x| \bmod 2$, and the evaluation
is `hgp` of the parity-reduced matrices.

**Single-valuedness.** Every choice in the update is fixed by the inputs.
$H$ is the closure of the supplied generators under the group law. The
cosets are enumerated by their least member's enumeration index. Each coset
row is computed from that coset's least member, and the result does not
depend on which member is used, by the well-definedness of $\lambda_g$ and
$\rho_n$. The natural rows are listed in the fixed order of §2, and the
retained display and the canonical mint are those of §4.34. The evaluation is
therefore a function of $(G, H, A, B)$, which is the instance of
`OBL-PRIMITIVE-DETERMINISM`. An expression constructor reads no state, so it
reads no `steps`.

**Instance-contract audit (`VERSIONING.md` §4.2).** This is a widened input
domain of an existing expression constructor (§4.1, inventory, patch level).

1. *Taxonomy ID, production, update-ownership row.* The ID is `L-LIFTED`
   (`TAXONOMY.md` §3.3). The production of the existing form is
   $e ::= \mathrm{lift}_{G;H}(A, B)$ (`TERM_LANGUAGE.md` §1). The
   update-ownership row is in `STATE_MODEL.md` §4, and the transcription is in
   `machine/state.json`.
2. *Card and well-formedness:* the §2 card, *Coset inputs*, and this section
   (`OBL-WELL-FORMEDNESS-PRESERVATION`).
3. *Single-valuedness:* above (`OBL-PRIMITIVE-DETERMINISM`). Not applicable:
   `OBL-SKIP-IDENTITY`, since this is not a command.
4. *Structural carry cells and `OBL-JUDGMENT-SOUNDNESS` rows.* $n$ is exact,
   and $k$ is the rank bookkeeping of the display, as for the regular lift
   (`JUDGMENT_LAYER.md` §2g; `CLAIMS.md`). The other structural rows ($w$,
   $r$, $\kappa$, layout) are those of the regular-lift row, read on the
   output display. Distance has no automatic cell, and the §4.45 conditional
   cells apply unchanged. These rows are discharged by this hand derivation
   only.
5. *Cell:* not applicable. This is not a cell.
6. *Fragment-restricted metatheorems.* The coset input lies **outside** the
   Lean statements `evalExpr_unique` and `ext_judgment_soundness_of_term`,
   which quantify over `StateExpr`, and `StateExpr` has no coset production.
   For `OBL-PRIMITIVE-DETERMINISM`, `OBL-WELL-FORMEDNESS-PRESERVATION` and
   `OBL-JUDGMENT-SOUNDNESS` the instance is covered by hand derivation only
   (`OBLIGATIONS.md`, *Re-discharge status of metatheorems*). It lies
   explicitly outside the fragments of `OBL-ORDER-INDEPENDENT-DELETION`,
   `OBL-CROSS-SECTOR-PERMUTATION`, `OBL-FIXED-NAMESPACE-REACHABILITY`,
   `OBL-PRESENTATION-CONJUGATION`, `OBL-DERIVED-TERM-FACTORIZATION`,
   `OBL-JUDGMENT-TRANSPORT` and `OBL-PRICED-INTERVAL-SOUNDNESS`, as every
   expression constructor does.

**Machine evidence.** `lifted_product(..., subgroup=...)` in
`machine/constructors.py`, with tests in
`machine/test_constructors.py` (`CosetLiftTests`). The tests cover the trivial
subgroup equal to the regular lift row for row, the non-normal
$H = \langle s \rangle \le S_3$ with $n = 24$ and every cross-sector overlap
even, 40 random normalizer-supported inputs, $H = G$ against `hgp`, and the
malformed cases. These tests are evidence about the transcription, not
confirmation of the derivation. ∎

## 4.50 `L-BRUHAT`: output well-formedness and parameters (`OBL-BRUHAT-MONOMIAL-BOOTSTRAP`, `OBL-WELL-FORMEDNESS-PRESERVATION`)

Dated hand derivation, 2026-11-27. Evidence, not a
machine-checked proof. It covers `bruhat(M; w₁, …, w_r; p)` (§2 card).

**Classical facts cited.** Three facts about a Coxeter system $(W, S)$ are
used, each with its citation:

- (F1) *Weyl group and the descent criterion.* Fix a realization of the
  generalized Cartan matrix $A$, singular or not. Its Weyl group is the
  Coxeter group whose labels are read from $a_{ij} a_{ji} = 0, 1, 2, 3, \ge 4$
  as $m_{ij} = 2, 3, 4, 6, \infty$. For $u$ in it, $\ell(s_i u) < \ell(u)$ iff
  $u^{-1}(\alpha_i)$ is a negative root. A real root and its coroot have the
  same sign (Kac, *Infinite dimensional Lie algebras*, 3rd ed., §3.10–§3.13
  and §5.1). Only these statements are used. In particular, injectivity of
  $u \mapsto u(\varrho)$ on the realization is **not** used. That
  realization has dimension $2\rho - \mathrm{rank}\,A$, which exceeds $\rho$
  when $A$ is singular, as it is for every affine type.
- (F2) *Subword property and strong exchange.* For a reduced word of $w$,
  $[e, w]$ is the set of products of its subwords, and $u \lessdot w$ iff
  $u$ is the product of the word with one letter deleted and
  $\ell(u) = \ell(w) - 1$ (Björner and Brenti, *Combinatorics of Coxeter
  Groups*, GTM 231, §2.2 for the subword property and §1.4 for strong
  exchange).
- (F3) *Thinness.* Every Bruhat interval of length 2 has exactly two
  elements strictly between its ends (Björner and Brenti, §2.7).

These are classical citations held in this repository, so under FD7 rule B
the derivation below is `established` relative to them. It does not re-prove
them.

**The $\rho$ coordinates determine the element.** Let
$\pi(\lambda) = (\langle \lambda, \alpha_j^\vee \rangle)_{j}$, and choose
$\varrho$ in the realization with $\pi(\varrho) = (1, \dots, 1)$. Such a
$\varrho$ exists because the simple coroots are linearly independent. The
card's weight of $u$ is $\pi(u(\varrho))$, for three reasons:

1. *The coordinates transform among themselves.* Since
   $s_i \lambda = \lambda - \langle \lambda, \alpha_i^\vee \rangle \alpha_i$
   and $\langle \alpha_i, \alpha_j^\vee \rangle = a_{ji}$, we get
   $\pi(s_i \lambda)_j = \pi(\lambda)_j - \pi(\lambda)_i\, a_{ji}$. That is the
   card's formula, and it reads only $\pi(\lambda)$. So the card's integer
   computation from $(1, \dots, 1)$ yields $\pi(u(\varrho))$ exactly, with no
   choice of realization.
2. *The signs are the descents.* We have
   $\pi(u(\varrho))_i = \langle \varrho, u^{-1}(\alpha_i^\vee) \rangle$, and
   $u^{-1}(\alpha_i^\vee)$ is a real coroot: a nonzero integer combination of
   simple coroots, with coefficients all of one sign. So this coordinate is
   nonzero, and its sign is that of $u^{-1}(\alpha_i)$. By (F1) it is negative
   iff $\ell(s_i u) < \ell(u)$.
3. *Descent recovers the element.* The card's descent procedure reads
   $\pi(u(\varrho))$ only. It applies $s_i$ for the least $i$ with a negative
   coordinate, updating the coordinates by step 1. By step 2, each step
   lowers the length by one. It stops when every coordinate is positive,
   that is, when no left descent remains, and only the identity has none. So
   it records $u = s_{i_1} \cdots s_{i_\ell}$ with $\ell = \ell(u)$: a reduced
   word computed from $\pi(u(\varrho))$ alone.

Hence $u \mapsto \pi(u(\varrho))$ is injective for every admitted Coxeter
matrix, singular or not. This short argument is derived here, from (F1) only.

**Reducedness and covers.** A supplied word is reduced iff its descent
word is as long as it is, which is the typing check. By (F2), $D$ is the set
of subword products, and every cover $b \lessdot c$ with $c \in D$ is
obtained by deleting one letter from the descent word of $c$. Then $b \in D$,
since $D$ is down-closed. The lower-cover sets that the card reads are
therefore those of the Bruhat order restricted to $D$.

**Pairwise even overlap.** Fix an $X$-row $a \in D_{p-1}$ and a $Z$-row
$c \in D_{p+1}$. Their common qubits are the $b \in D_p$ with
$a \lessdot b \lessdot c$. If $a \not< c$ there is none. Otherwise $[a, c]$
has length 2, and by (F3) it has exactly two middle elements. Both lie in $D$,
since they lie below $c \in D$. So the overlap is $0$ or $2$, which is even.
The natural rows have pairwise even cross-sector overlap, and the retained
display of §4.34 is a well-formed state on the fresh namespace
(`OBL-WELL-FORMEDNESS-PRESERVATION` for this constructor).

**Parameters.** $n = |D_p|$, exactly, by the label layout. $k$ is the rank
bookkeeping of the display, with no closed form claimed. By the classical fact
that a single Bruhat interval is the face poset of a regular CW sphere
(`proposed (classical)`), a single interval gives $k = 0$ in its middle
degrees, so logical qubits need a union. No distance rule is attached, and a
distance enters only through §4.45 sourced bounds or validated witnesses. The
source's weight-reduction method acts on a finished code and is not part of
this constructor.

**Single-valuedness.** Every choice is fixed by the inputs. The weights, the
descent words and the cover sets are computed by the procedure above, and the
elements of each rank are ordered by weight, which by (F1) does not depend on
the supplied words. Two choices of reduced words for the same generators give
the same state. The natural rows are listed in the fixed order of the card,
and the retained display and the canonical mint are those of §4.34
(`OBL-PRIMITIVE-DETERMINISM`). An expression constructor reads no state, so it
reads no `steps`.

**Lean.** `StateExpr.bruhat`, `EvalExpr.bruhat`, the state update
`bruhatState` (`Constructors.lean`), `evalExpr_bruhat_wf` and
`evalExpr_bruhat_n` (`ConstructorAssembly.lean`), and the kernel-checked
instances `bruhat_s3_union` and `bruhat_affine_a1`
(`ConstructorInstances.lean`). The rule carries the commutation of the natural
rows as a premise (`naturalCommuteBool`), and well-formedness is proved from
it. The implication from (F3) to commutation, the derivation above, is not
mechanized.

**Machine evidence.** `bruhat_code` in `machine/constructors.py`, with tests
in `machine/test_gate7_constructors.py` (`BruhatTests`). The tests check the
Mahonian rank sizes of $S_4$, thinness on $S_4$, $k = 0$ in every middle
degree of the full intervals of $A_3$, $B_2$, $G_2$ and the affine
$\tilde A_1$, and every one of the 276 down-closed unions of two lower
intervals of $S_4$, of which 26 have $k > 0$ with both sectors present. On
the affine types $\tilde A_1$, $\tilde A_2$, $\tilde C_2$ and $\tilde G_2$,
whose Cartan matrices are singular, they check that the weight encoding
separates exactly the elements that the root-lattice action separates, for
every element of length at most 6. They are evidence about the transcription,
not confirmation. ∎

## 4.51 `L-MONOMIAL`: output well-formedness, $n$ and $k$ (`OBL-BRUHAT-MONOMIAL-BOOTSTRAP`, `OBL-WELL-FORMEDNESS-PRESERVATION`)

Dated hand derivation, 2026-11-27. Evidence, not a
machine-checked proof. It covers `monomial(m; Δ; Γ)` (§2 card), the quantum
code $\mathcal Q(\Delta, \Gamma)$ of Wills, arXiv 2608.24000, section
*Classical to Quantum Codes*. There the $X$-stabilizer space is $C(\Delta)$
shortened at $\Gamma$, and the $Z$-stabilizer space is the dual of $C(\Delta)$
punctured at $\Gamma$.

**Two facts.** For $A \subseteq [m]$, $\mathrm{ev}(x^A)$ is supported on the
up-set $\{V : A \subseteq V\}$, of size $2^{m - |A|}$. Also
$\mathrm{ev}(x^A) * \mathrm{ev}(x^B) = \mathrm{ev}(x^{A \cup B})$. Both follow
directly from $x^A(V) = 1 \iff A \subseteq V$.

**The rows vanish on $\Gamma$.** Let $A \notin \Gamma$. If some
$V \in \Gamma$ had $A \subseteq V$, then $A \in \Gamma$, because $\Gamma$ is
a downset. So $\mathrm{ev}(x^A)$ is zero on $\Gamma$, and restricting it to the
qubits loses no support.

**Pairwise even overlap.** Let $A \in \Delta \setminus \Gamma$ and
$B \in \Delta^\perp \setminus \Gamma$. By the definition of $\Delta^\perp$,
$A \cup B \ne [m]$. The overlap of the two rows on the qubits is
$|\{V \supseteq A \cup B\}| - |\{V \in \Gamma : V \supseteq A \cup B\}|$. The
second term is $0$, because $A \cup B \supseteq A \notin \Gamma$. The first is
$2^{m - |A \cup B|}$, which is even because $|A \cup B| < m$. So the natural
rows have pairwise even cross-sector overlap, and the display is a
well-formed state (`OBL-WELL-FORMEDNESS-PRESERVATION`).

**Independence, $n$ and $k$.** The monomials are linearly independent
functions on $\mathbb{F}_2^m$. A combination of the restricted rows that
vanishes on the qubits also vanishes on $\Gamma$, by the previous paragraph,
so it vanishes everywhere and is trivial. So the $X$-rows are independent and
so are the $Z$-rows, and the retained display drops none. With
$\Gamma \subseteq \Delta \subseteq \Delta^\perp$ and
$|\Delta^\perp| = 2^m - |\Delta|$ (Wills, Lemma *Dual of Decreasing Monomial
Codes*; classically Bardet et al., Proposition 6), we get
$\mathrm{rank}\, X = |\Delta| - |\Gamma|$ and
$\mathrm{rank}\, Z = 2^m - |\Delta| - |\Gamma|$. With $n = 2^m - |\Gamma|$ this
gives

$$
k = n - \mathrm{rank}\, X - \mathrm{rank}\, Z = |\Gamma|,
$$

exactly. This is an exact structural cell computed from the typed inputs. It
agrees with the rank bookkeeping of the display, which the consumer computes
anyway.

**Distance.** The source states
$d = d_Z = \min_{A \in \Delta^\perp} |\{V \subseteq [m] \setminus A : V \notin
\Gamma\}|$ (Wills, Proposition *downsets to quantum code*). That derivation is
not reproduced here, so it is **not** a cell. A user may supply the value as a
sourced lower bound (§2g, `OBL-PRICED-INPUT-SEMANTICS`), which the consumer
records and does not check. The source's witness
$\prod_{i \in A}(1 + x_i)$ restricted to the qubits is a $Z$-type candidate
that the consumer validates in the constructed state before it sets an upper
endpoint (`lift_monomial_witnesses`). The machine tests compare the closed
form with the exact-distance oracle on random small instances. That is
evidence for the transcription, never a proof of the formula.

**Single-valuedness.** The downsets are the closures of the supplied
generators. The points, the rows and their order are fixed by the bitmask
order, and the retained display and the canonical mint are those of §4.34
(`OBL-PRIMITIVE-DETERMINISM`). No `steps` is read.

**Lean.** `StateExpr.monomial`, `EvalExpr.monomial`, `monomialState`,
`evalExpr_monomial_wf`, `evalExpr_monomial_n`, and the instance `monomial_m3`.
As for `L-BRUHAT`, the rule carries commutation as a premise. The implication
above is not mechanized, and neither is the closed form of $k$.

**Machine evidence.** `monomial_code`, `monomial_distance_formula` and
`lift_monomial_witnesses` in `machine/constructors.py`, with tests in
`machine/test_gate7_constructors.py` (`MonomialTests`). ∎

## 4.52 `L-BOOTSTRAP`: the bootstrap equation and output well-formedness (`OBL-BRUHAT-MONOMIAL-BOOTSTRAP`, `OBL-WELL-FORMEDNESS-PRESERVATION`)

Dated hand derivation, 2026-11-27. Evidence, not a
machine-checked proof. It covers `bootstrap(H₁, …, H_p; q, w; sols)` (§2
card), the $(p, q, w)$ quantum bootstrap product of Li, arXiv 2601.22363, with
the solutions of the bootstrap equation supplied as typed input.

**The operator algebra.** On the tensor complex, $\delta^i$ acts on factor
$i$ only. So $\delta^i \delta^j = \delta^j \delta^i$, and
$\delta^i \delta^i = 0$, because after one application factor $i$ is in
$C^{(i)}_0$, where $\delta^i$ is zero. Hence $T \mapsto \delta^T$ extends to an
action of $\mathcal A = \mathbb{F}_2[\delta_1, \dots, \delta_p]/(\delta_i^2)$,
and $\delta^T \delta^U = \delta^{T \cup U}$ when $T \cap U = \varnothing$, and
$0$ otherwise.

**The bootstrap equation gives $\partial_1 \partial_2^l = 0$.** On the
component $I = I_l$, $\partial_2^l = \sum_{U \in P_l} \delta^U$ maps into the
components $I \setminus U$. A term $\delta^T$ of $\partial_1$ is nonzero on
$I \setminus U$ only when $T \subseteq I \setminus U$. So on $C_I$,

$$
\partial_1 \partial_2^l = \sum_{U \in P_l} \sum_{\substack{T \subseteq I \setminus U\\ |T| = q - w}} \delta^{T \cup U}
= \bigl(R_I[\partial_1] \cdot \textstyle\sum_{U \in P_l} \delta^U\bigr)(\delta),
$$

the product computed in $\mathcal A$ and then applied. The bootstrap equation
says that this product is $0$ in $\mathcal A$, so every $\delta^V$ occurs an
even number of times and the operator is $0$.

**Pairwise even overlap.** The overlap parity of the $X$-row of a basis vector
$y \in C_w$ and the $Z$-row of a basis vector $z \in C_{I_l}$ is the
$(y, z)$ entry of $\partial_1 \partial_2^l$ over $\mathbb{F}_2$. By the
previous paragraph that entry is $0$. So the natural rows have pairwise even
cross-sector overlap, and the display is a well-formed state
(`OBL-WELL-FORMEDNESS-PRESERVATION`). The equation is sufficient, not
necessary: an operator can vanish when some $H_i$ is zero, even though the
polynomial does not. The card keeps the equation as the premise, as in the
source.

**Parameters.** $n = \dim C_q = \sum_{|S| = q} \prod_{i \in S} n_i
\prod_{i \notin S} m_i$, exactly, by the label layout. $k$ is the rank
bookkeeping of the display. The source states no general formula for $k$ or
$d$, and none is claimed. No distance rule is attached.

**Special cases (evidence, not cells).** With $p = 2$, $(q, w) = (1, 0)$ and
the single solution $(\{0, 1\}, \{\{0\}, \{1\}\})$, the evaluation is the
hypergraph product `hgp(H₁, H₂ᵀ)` up to a relabeling of qubits and rows. The
tensor complex orients every factor alike, while `L-HGP` transposes its
second factor. The tests check $n$ and $k$ against `L-HGP` on random inputs,
the X-cube code ($k = 6L - 3$ for $(3, 2, 0)$ on three cyclic repetition codes
with two independent solutions), and the 4D toric code ($k = 6$ for $(4, 2, 1)$
with the four degree-1 solutions). The X-cube and 4D-toric values are
`proposed (classical)`.

**Single-valuedness.** The basis order and the row order are fixed by the
card. Duplicate solutions only add rows that the retained display drops. The
retained display and the canonical mint are those of §4.34
(`OBL-PRIMITIVE-DETERMINISM`). No `steps` is read.

**Factorization.** This is not an alias of `A-PRODUCT`. The admitted
`product(e_A, e_B)` is the CSS tensor product of two presented states, while
the $Z$-checks here come from solutions of the bootstrap equation, which are in
general not a tensor product of the inputs' checks.

**Lean.** `StateExpr.bootstrap`, `EvalExpr.bootstrap`, whose premises include
the equation (`bootEquation`) and commutation, `bootState`,
`evalExpr_bootstrap_wf`, `evalExpr_bootstrap_n`, and the instance
`bootstrap_hgp_210`. The implication from the equation to commutation is not
mechanized.

**Machine evidence.** `bootstrap_code` in `machine/constructors.py`, with
tests in `machine/test_gate7_constructors.py` (`BootstrapTests`). ∎

**Instance-contract audit for §4.50–§4.52 (`VERSIONING.md` §4.2).** Each of
`L-BRUHAT`, `L-MONOMIAL` and `L-BOOTSTRAP` is a new expression constructor of
the existing form (§4.1, inventory, patch level).

1. *Taxonomy ID, production, update-ownership row.* The IDs exist
   (`TAXONOMY.md` §3.8a). The productions are in `TERM_LANGUAGE.md` §1, and
   the update-ownership rows are in `STATE_MODEL.md` §4, transcribed in
   `machine/state.json`.
2. *Card and well-formedness:* the §2 cards and §4.50–§4.52
   (`OBL-WELL-FORMEDNESS-PRESERVATION`).
3. *Single-valuedness:* as above (`OBL-PRIMITIVE-DETERMINISM`). Not
   applicable: `OBL-SKIP-IDENTITY`, since these are not commands.
4. *Structural carry cells and `OBL-JUDGMENT-SOUNDNESS` rows.* $n$ is exact
   for all three. $k$ is exact for `L-MONOMIAL` ($|\Gamma|$) and is the rank
   bookkeeping of the display for the other two. $w$, $\kappa$ and $r$ are
   recomputed over the constructed display, and the layout cell is the
   constructor row of `JUDGMENT_LAYER.md` §2d.5. Distance has no automatic
   cell. The $n$ rows are mechanized (`instBruhatN`, `instMonomialN`,
   `instBootstrapN` in `ExpandedSoundness.lean`).
5. *Cell:* not applicable. These are not cells.
6. *Fragment-restricted metatheorems.* The three productions are
   `StateExpr` constructors, so `evalExpr_unique`, `wf_of_evalExpr` and
   `ext_judgment_soundness_of_term` cover them by their new cases. They lie
   outside the fragments of `OBL-ORDER-INDEPENDENT-DELETION`,
   `OBL-CROSS-SECTOR-PERMUTATION`, `OBL-FIXED-NAMESPACE-REACHABILITY`,
   `OBL-PRESENTATION-CONJUGATION`, `OBL-DERIVED-TERM-FACTORIZATION`,
   `OBL-JUDGMENT-TRANSPORT` and `OBL-PRICED-INTERVAL-SOUNDNESS`, as every
   expression constructor does.

## 4.53 Metatheorem re-discharge against the frame-reading gate predicates (§2h Rows C–F)

Dated hand-derivation audit, 2026-11-27. Evidence, not a
machine-checked proof; rung 7 (`mechanized`) stays open for every cell
audited here.

**What is audited.** The fold of the frame-reading predicates into `stdCSS-3` / `v0.3.2`
([`VERSIONING.md`](VERSIONING.md) §5.3) added two things that no §4.40
disposition named: the frame-reading predicates
$\mathsf{preserves}_U(C\mid F)$, $\mathsf{phase}_U(C\mid F)=z$,
$\mathsf{image}_U(C;e)\equiv P$, and $\mathsf{addresses}_U(C;F,A)$
([`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2h, Rows C–F), and the any-angle
`C-ADD-CHECK` cell of Row A (§4.37, Corollary 7.1), which replaced a
`not yet defined` branch. Both are axis-3 assertion-language additions. Each
reads a gate $U$ and, for Rows C–F, a frame $F$ supplied as a parameter of
the predicate. Neither adds a state field, an equality clause, an invariant,
a grammar production, a transition, an `Eval` premise, or a taxonomy
identifier, and neither modifies $C$, a distance interval, or the frame
(§4.37, last paragraph of *Carry derivations for Rows C–F*).

**The rules in scope.** The L3 rules these additions contribute are of two
kinds.

- *At-state rules.* At a well-formed CSS state, the predicate is decided by
  the test of Lemma 7 (Row A), Lemma 9 (Row C), Lemma 10 (Row D), Lemma 11
  (Row E), or Lemma 7 with case 2 of Lemma 11 (Row F), for rational angles
  $\theta_j\in\pi\mathbb{Q}$. Frame consistency (F1, F2), the premise of
  Rows C and D, is decided by the elimination of Lemma 8; well-formedness of
  the frame (W1, W2), the premise of Rows E and F, is decided as in
  [`STATE_MODEL.md`](STATE_MODEL.md) §1a.
- *Carry rules.* The positive cells of the §2h transition tables: Row A at
  `C-SKIP`, at `C-ADD-CHECK` by Corollary 7.1, at `C-DIRECT-SUM` with the gate
  supported on one summand, and by composition at `C-SEQUENCE`; Rows C–F at
  `C-SKIP`, at `C-DIRECT-SUM` with $F_1\oplus F_2$ and $A\subseteq F_1$, at
  `C-ADD-CHECK` in case 3 of §4.37 (Row C iff Corollary 9.1, Row D with the
  same $z$), Row E for every kept entry, Row F iff Corollary 7.1, and by
  composition at `C-SEQUENCE`.

Cells recorded as `[false]` (`C-DELETE-CHECK`; `C-ADD-CHECK` case 2),
`not yet defined` (`C-ADD-CHECK` case 1; every decision at an irrational
angle), or `open` (the conjugation image for a target other than $\pm f_e$
away from $\pi/4$) contribute no rule. `E-GRAFT`, the Gate 6 transitions
(including `E-SPLIT` and split-subset `E-LOCAL-HADAMARD`), `E-GLUE`,
`C-COLUMN-CNOT`, and the expression constructors carry no positive cell for
Row A or Rows C–F (§2h, *Scope of Row A*; §2k records none), so they
contribute no carry rule either. At their outputs, as at any well-formed CSS
state, only the at-state rules apply.

**Audit.** Numbering follows §4.40.

1. **`OBL-WELL-FORMEDNESS-PRESERVATION`** *(unaffected).* The additions
   define no transition, so no output state exists whose invariants need
   checking. §4.40 item 1 stands.
2. **`OBL-PRIMITIVE-DETERMINISM`** *(unaffected).* No transition, constructor,
   or `Eval` rule is added or changed, and the frame is not an input of
   `Eval`. §4.40 item 2 stands, with its restriction.
3. **`OBL-SKIP-IDENTITY`** *(unaffected).* The predicates read $Q$, the
   displayed rows, the gate, and the frame. None reads `steps`
   ([`STATE_MODEL.md`](STATE_MODEL.md) §5). §4.6 holds verbatim.
4. **`OBL-SEQUENCE-ASSOCIATIVITY`** *(unaffected).* The proof is parametric
   in the command language, and the command language is unchanged.
5. **`OBL-DIRECT-SUM-LAWS`** *(discharged through `stdCSS-3`, extended to Rows
   C–F).* The laws are literal equalities $\equiv$ of states. Every predicate
   of Rows A and C–F is a function of the state through $\mathcal{S}(C)$ and
   $\mathcal{V}(C)$ (carrier `span`), so $\equiv$-equal states give equal
   verdicts. A frame enters only through the set of its entries: the list
   order breaks ties in the transport ([`STATE_MODEL.md`](STATE_MODEL.md)
   §1a) and is read by no predicate. So $F_1\oplus F_2$ and $F_2\oplus F_1$
   give equal verdicts on $C_1\oplus C_2\equiv C_2\oplus C_1$. The
   relabeling clause of §4.40 item 5 extends as follows. Let $\sigma$ be a
   permitted qubit relabeling and $P_\sigma$ the induced permutation unitary.
   Write $\sigma P=P_\sigma PP_\sigma^\dagger$ for a Pauli operator, $\sigma U$
   for the gate with generators $\sigma G_j$ and the same signs and angles
   (so $\sigma U=P_\sigma UP_\sigma^\dagger$), and $\sigma F$ for the frame
   with entries $(\sigma v_e,\sigma_e,\varepsilon_e)$. Then
   $\mathcal{S}(\sigma C)=\sigma\mathcal{S}(C)$,
   $\mathcal{V}(\sigma C)=P_\sigma\mathcal{V}(C)$,
   $\mathcal{V}_{\sigma F}(\sigma C)=P_\sigma\mathcal{V}_F(C)$, and W1, W2,
   F1, and F2 are invariant, because $\sigma$ preserves overlaps and spans.
   Hence $(\sigma U)\mathcal{V}_{\sigma F}(\sigma C)=P_\sigma U\mathcal{V}_F(C)$,
   which lies in $P_\sigma\mathcal{V}(C)$ iff $U\mathcal{V}_F(C)\subseteq\mathcal{V}(C)$
   (Row C). $(\sigma U)P_\sigma\psi=P_\sigma U\psi$ gives Row D with the same
   $z$. $(\sigma U)^\dagger(\sigma f_e)(\sigma U)=\sigma(U^\dagger f_eU)$ gives
   Row E with target $\sigma P$. Row F is Row A with Row E. So every verdict
   of Rows A and C–F is invariant under simultaneous relabeling of the state,
   the gate, the frame, and the target. $\square$
6. **`OBL-ORDER-INDEPENDENT-DELETION`** *(unaffected).* Its fragment is pure
   deletion batches. Rows A and C–F carry no positive cell across
   `C-DELETE-CHECK`, so the annotation-transport clause transports none of
   them, and at the final state the at-state rules read only that state,
   which the state-level part shows is order-independent.
7. **`OBL-CROSS-SECTOR-PERMUTATION`**, 8. **`OBL-FIXED-NAMESPACE-REACHABILITY`**,
   9. **`OBL-PRESENTATION-CONJUGATION`**, and 10.
   **`OBL-DERIVED-TERM-FACTORIZATION`** *(unaffected).* Each is a statement
   about `Eval` on its restricted fragment. No transition, premise, or
   minting rule changed, so §4.40 items 7–10 stand verbatim.
11. **`OBL-CERTIFICATE-PATH-KEYING`** *(unaffected).* The additions add no
    certificate variant and no `certificate-checked` judgment. Their verdicts
    are `proved` cells decided by exact rational arithmetic (§4.37, *Angle
    domain*). The frame is a predicate parameter, like the gate, and not a
    certificate.
12. **`OBL-JUDGMENT-SOUNDNESS`** *(discharged by hand derivation through
    `stdCSS-3`, extended to Row A's any-angle cell and Rows C–F; not
    mechanized).* Every rule in scope derives only true judgments.
    - *At-state rules.* Each test is an equivalence: Lemma 7 for Row A,
      Lemma 9 for Row C, Lemma 10 for Row D, Lemma 11 (cases 1 and 2) for
      Row E, and Lemma 7 with case 2 of Lemma 11 for Row F (*Addressability*,
      §4.37). Each rests on Lemmas 5, 6, and 8. Lemma 8 also justifies the
      consistency premise.
    - *`C-SKIP`.* The state and the frame are unchanged.
    - *`C-ADD-CHECK`.* Row A by Corollary 7.1. Row C in case 3 by
      Corollary 9.1. Row D in case 3 because
      $\mathcal{V}_{F'}(C')\subseteq\mathcal{V}_F(C)$ and a scalar restricts
      to a subspace. Row E for kept entries because
      $\mathcal{V}(C')\subseteq\mathcal{V}(C)$, with the transported frame
      well formed on $C'$ (`STATE_MODEL.md` §1a, transport property 1).
      Row F from Row A's cell and Row E.
    - *`C-DIRECT-SUM`.* The tensor factorization of §4.37
      (*Carry derivations for Rows C–F*).
    - *`C-SEQUENCE`.* By composition of the step cells, with the frame
      carried by the transport of §1a.

    The rules that §4.40 item 12 already covered are unchanged. *Explicit
    restrictions:* no rule exists at irrational angles, for the conjugation
    image of a target other than $\pm f_e$ away from $\pi/4$, at a child on
    which the transported frame is not consistent (Rows C and D), or as a
    carry across `C-DELETE-CHECK`, `E-GRAFT`, the Gate 6 transitions,
    `E-GLUE`, `C-COLUMN-CNOT`, or an expression constructor. No Lean
    statement covers Row A or Rows C–F: `ExtDerives` has no rule for them,
    so `ext_judgment_soundness_of_term` does not reach them.
13. **`OBL-JUDGMENT-TRANSPORT`** *(discharged through `stdCSS-3` for
    single-state command sequences, extended to Rows C–F; explicitly
    restricted).* The positive half composes Row A and Rows C–F along a chain
    of `C-SKIP` and `C-ADD-CHECK` steps under `C-SEQUENCE`. The frame is
    carried step by step by the §1a transport. A Row C or Row D claim survives
    a step only in case 3 of §4.37, and a Row E claim only for entries the
    transport keeps. Seam composition of two chains is the `C-SEQUENCE` cell
    at a shared seam state with a shared frame. `C-DIRECT-SUM` enters in
    expression position only, as in §4.40 item 13. The `W13` half is
    unaffected: Rows A and C–F add no generator-referencing claim and no
    distance value. *Explicit restriction:* no Row A or Row C–F claim is
    transported across `C-DELETE-CHECK`, `E-GRAFT`, a unary Gate 6 command
    (including `E-SPLIT`), or `C-COLUMN-CNOT`. At the child of such a step
    the predicate is re-decided by the at-state rules, never carried from the
    parent.
14. **`OBL-PRICED-INTERVAL-SOUNDNESS`** *(unaffected).* Rows A and C–F modify
    no distance interval endpoint, and the consumer ledger does not carry the
    frame (§2h). §4.40 item 14 stands.

**Consequence.** Every §4.40 metatheorem disposition now names Row A's
any-angle `C-ADD-CHECK` cell and Rows C–F. Each is either extended to them
(items 5, 12, 13) or unaffected by them (the others). `discharged-through`
`stdCSS-3`, the current ordinal, therefore reads on the whole `stdCSS-3` /
`v0.3.2` inventory, with the restrictions of §4.40 and of this section. The
no `discharged-through` value is assigned to the Gate 7 reachability results:
the v0.3.2 statement `OBL-ELEMENTARY-COMPLETENESS` is false, and the distinct
`OBL-ELEMENTARY-CODE-REACHABILITY` has no such value. This audit ratifies no gate, promotes no claim
in the `AUTHORITY.md` §B4 sense, and mechanizes nothing. ∎

## 4.54 `L-SHEAF`: output well-formedness and parameters (`OBL-WELL-FORMEDNESS-PRESERVATION`)

Dated hand derivation, 2026-11-27. Evidence, not a
machine-checked proof of the cohomological reading. It covers `L-SHEAF`
($\mathrm{sheaf}(X, F; i)$), admitted on this date as a `transition-defined`
expression constructor (§2 card).

**Setting.** Fix the typed inputs of the card: cells $c_0, \ldots, c_{m-1}$
with dimensions and stalks $F(c_j) = \mathbb{F}_2^{s_j}$, face relations
$(\sigma, \tau, F_{\sigma \to \tau})$ with $\dim \tau = \dim \sigma + 1$, and a
degree $i$. Write $C^d$ for the cochain space and $\delta^d$ for the
coboundary of the card ($\delta^{-1} = 0$ and $C^{-1} = 0$). The natural rows
are the columns of $\delta^{i-1}$ ($X$) and the rows of $\delta^i$ ($Z$), all
over the basis of $C^i$, so the natural check matrices are
$H_X = (\delta^{i-1})^T$ and $H_Z = \delta^i$.

**Orthogonality is the cochain condition.** For a basis vector $x$ of $C^{i-1}$
and a basis vector $z$ of $C^{i+1}$, the overlap of the natural $X$-row $x$
with the natural $Z$-row $z$ is, over $\mathbb{F}_2$,

$$
(H_X H_Z^T)[x, z]
= \sum_{q} \delta^{i-1}[q, x]\, \delta^i[z, q]
= (\delta^i \delta^{i-1})[z, x],
$$

the sum running over the basis vectors $q$ of $C^i$. Hence the natural rows of
the two sectors have pairwise even overlap if and only if
$\delta^i \delta^{i-1} = 0$, which is applicability (ii). The Lean rule
`EvalExpr.sheaf` states the premise in the first form
(`naturalCommuteBool`); by this identity it is the card's premise, not a
weakening of it. (For a functorial sheaf on a regular cell complex the
condition holds in every degree: each entry of $\delta^i \delta^{i-1}$ is a sum
of $F_{\tau \to \rho} F_{\sigma \to \tau} = F_{\sigma \to \rho}$ over the
$i$-cells $\tau$ strictly between $\sigma$ and $\rho$, of which there are
exactly two. That is classical and is **not** used here: the constructor
checks the condition on its input and reads nothing else of $F$, so an input
that is not a sheaf but whose two coboundaries compose to zero is accepted, and
a sheaf presented with an inconsistent restriction map is refused.)

**Output well-formedness.** Every natural row is a subset of
$Q = \{0, \ldots, \dim C^i - 1\}$. By the retained-display theorem of §4.34
(`wf_constructedState`), the retained independent display with canonically
minted identifiers from empty `used` satisfies I1–I5 and ambient containment
whenever the natural rows of the two sectors have pairwise even overlap, which
the previous paragraph reduces to applicability (ii)
(`evalExpr_sheaf_wf` in `ConstructorAssembly.lean`).

**Parameters.** $n = \dim C^i = \sum_{\dim c = i} s_c$ exactly
(`evalExpr_sheaf_n`). The retained display spans the natural rows of each
sector, so $\mathrm{rank}\, X = \mathrm{rank}\, H_X = \mathrm{rank}\, \delta^{i-1}$
and $\mathrm{rank}\, Z = \mathrm{rank}\, \delta^i$, and

$$
k = \dim C^i - \mathrm{rank}\, \delta^{i-1} - \mathrm{rank}\, \delta^i
= \dim \ker \delta^i - \dim \operatorname{im} \delta^{i-1}
= \dim H^i(X; F),
$$

by rank–nullity for $\delta^i$ and $\operatorname{im} \delta^{i-1} \subseteq
\ker \delta^i$ (the cochain condition). Lean mechanizes the rank bookkeeping
(`evalExpr_sheaf_k`: $k$ is $n$ minus the ranks of the two natural-row masks);
the identification with $\dim H^i$ is this hand step. $w$, $\kappa$, and $r$
are recomputed over the constructed display (`JUDGMENT_LAYER.md` §2d.5, §2g).

**Single-valuedness.** The state update is a function of the typed inputs: the
basis order is fixed by the cell list, each coboundary entry is a sum over
$\mathbb{F}_2$ and so independent of the order of the face relations, and the
retained display and canonical mint make no choice. `evalExpr_unique` covers
`StateExpr.sheaf` (`OBL-PRIMITIVE-DETERMINISM`).

**Relation to `L-NESTED-CSS`.** When both coboundary matrices are nonempty,
the natural rows are those of
$\mathrm{nested}((\delta^{i-1})^T, \delta^i)$ in the same order, so the two
evaluations agree row for row (`sheaf_torus2_eq_nested` checks one
instance). `L-SHEAF` adds the input type and the reading $k = \dim H^i$, not
a new class of codes.

**Distance cells.** No constructor computes a distance; the ledger starts at
$[0, +\infty)$ per `JUDGMENT_LAYER.md` §2g. A systolic or expansion bound for a
sheaf code enters only as a supplied priced hypothesis or a validated witness
(`OBL-PRICED-INPUT-SEMANTICS`), never as an automatic cell.

**Instance contract (`VERSIONING.md` §4.2).** `L-SHEAF` is a new expression
constructor of an existing form, admitted as patch-level inventory.

1. *Taxonomy ID, production, update-ownership row.* `L-SHEAF`
   (`TAXONOMY.md` §1, §3.7d); $e ::= \mathrm{sheaf}(X, F; i)$
   (`TERM_LANGUAGE.md` §1–§2); `STATE_MODEL.md` §4 and `machine/state.json`.
2. *Card and well-formedness:* the §2 card and this section
   (`OBL-WELL-FORMEDNESS-PRESERVATION`; Lean `evalExpr_sheaf_wf`).
3. *Single-valuedness:* above (`OBL-PRIMITIVE-DETERMINISM`; Lean
   `evalExpr_unique`). Not applicable: `OBL-SKIP-IDENTITY`, since this is not
   a command.
4. *Structural carry cells and `OBL-JUDGMENT-SOUNDNESS` rows.* $n$ exact and
   $k$ by rank bookkeeping (`JUDGMENT_LAYER.md` §2g; `CLAIMS.md`; Lean
   `ExtDerives.instSheafN`, `ExtDerives.instSheafK`); $w$, $\kappa$, $r$, and
   layout as for every constructor (§2d.5); distance has no automatic cell.
5. *Cell:* not applicable. This is not a cell.
6. *Fragment-restricted metatheorems.* `StateExpr` has the production
   `sheaf`, so the Lean statements that quantify over it cover the instance:
   `evalExpr_unique`, `wf_of_evalExpr`, and `ext_judgment_soundness_of_term`
   through `instSheafN` and `instSheafK`. It lies explicitly outside the
   fragments of `OBL-ORDER-INDEPENDENT-DELETION`,
   `OBL-CROSS-SECTOR-PERMUTATION`, `OBL-FIXED-NAMESPACE-REACHABILITY`,
   `OBL-PRESENTATION-CONJUGATION`, `OBL-DERIVED-TERM-FACTORIZATION`,
   `OBL-JUDGMENT-TRANSPORT` and `OBL-PRICED-INTERVAL-SOUNDNESS`, as every
   expression constructor does (`OBLIGATIONS.md`, *Re-discharge status of
   metatheorems*).

**Machine evidence.** `sheaf_code` in `machine/constructors.py`, with tests in
`machine/test_constructors.py` (`SheafConstructorTests`): the constant sheaf
on the $L \times L$ torus is the toric code ($n = 2L^2$, $k = 2$, exact sector
distances $L$ for $L = 2, 3$, matching `L-HGP` of two cyclic repetition codes),
$k$ equals the Betti numbers $1, 2, 1$ in degrees $0, 1, 2$, a rank-2 local
system with unipotent monodromy gives $k = 1, 2, 1$ against $2, 4, 2$ for the
constant rank-2 sheaf (as its invariants and coinvariants predict), and a
broken restriction map is refused. Kernel-checked instances in
`lean/CodeCalculus/ConstructorInstances.lean` (`sheaf_torus2`,
`sheaf_twisted2`, `sheaf_torus2_eq_nested`). These are evidence about the
transcription, not confirmation of the derivation.

The constructor instance of `OBL-WELL-FORMEDNESS-PRESERVATION` is discharged
by this section for `L-SHEAF`. ∎

## 4.55 `L-CLIFFORD-IMAGE`: output well-formedness and parameters (`OBL-WELL-FORMEDNESS-PRESERVATION`)

Dated hand derivation, 2026-11-27 (option 2). Evidence, not a
machine-checked proof of the Clifford invariance. It covers
`L-CLIFFORD-IMAGE` ($\mathrm{clifford}(n; b; U; S)$), admitted on this date as a
`transition-defined` expression constructor (§2 card).

**Setting.** Fix the typed inputs of the card. Let $\mathcal S = \langle g_1, \ldots, g_r \rangle$
and $\mathcal S' = \langle g'_1, \ldots, g'_r \rangle$ with $g'_t = U g_t$, where $U$
is the block-diagonal map $\mathbb{F}_2^{2n} \to \mathbb{F}_2^{2n}$ with blocks
$M_j$. Let $\langle u, v \rangle = \sum_q (u_{x,q} v_{z,q} + u_{z,q} v_{x,q})$ be
the symplectic form, and $\langle u, v \rangle_b$ its restriction to block
$j$ in the block coordinates.

(a) *$U$ preserves the form.* Since $\langle u, v \rangle = \sum_j \langle u_j, v_j \rangle_b$
and $M_j^{\mathsf T} J_b M_j = J_b$ says that $M_j$ preserves $\langle \cdot, \cdot \rangle_b$,
$\langle Ug, Uh \rangle = \langle g, h \rangle$ for all $g, h$. As $U$ is
invertible ($M_j^{-1} = J_b M_j^{\mathsf T} J_b$), it preserves dimension.

(b) *Commutation transfers.* By (a), $\langle g_t, g_s \rangle = 0$ iff
$\langle g'_t, g'_s \rangle = 0$; the parent generators commute iff the image
generators do.

(c) *The split gives the CSS group.* Under premise (ii) put
$p_t = (x(g'_t), 0)$ and $q_t = (0, z(g'_t))$. Then $p_t, q_t \in \mathcal S'$ and
$g'_t = p_t + q_t$. Let $\mathcal C = \langle p_t, q_t : t \rangle$. Then
$\mathcal C \subseteq \mathcal S'$ by (ii), and $\mathcal S' \subseteq \mathcal C$ because each
generator $g'_t = p_t + q_t$ lies in $\mathcal C$. Hence $\mathcal C = \mathcal S'$,
and $\mathcal C$ is the CSS group whose $X$-generators are the natural $X$-rows and
whose $Z$-generators are the natural $Z$-rows.

(d) *The state is the code.* The state with check matrices $H_X$ and $H_Z$ has
stabilizer group $\langle (x, 0), (0, z) : x \text{ a row of } H_X, z \text{ a row of } H_Z \rangle$,
which is $\mathcal C$ by (c). The retained display keeps a row exactly when it
lies outside the span of the rows of its sector kept before it, which does not
change the span in either sector (§4.34). So the displayed state carries
$\mathcal C = \mathcal S'$, and by (a) it is the image of the parent under $U$.

(e) *Well-formedness.* The rows commute, $H_X H_Z^{\mathsf T} = 0$, which is the
applicability premise (iii) and is exactly the pairwise commutation of the
pure generators $p_t$ and $q_s$, since $\langle p_t, q_s \rangle = x(g'_t) \cdot z(g'_s)$.
Premise (iii) with (c) makes $\mathcal C$ abelian (the pure-$X$ elements commute
with each other, and so do the pure-$Z$ elements), so $\mathcal S'$ is abelian, and
by (b) so is $\mathcal S$. The output is therefore a well-formed presented CSS state,
by the general constructed-state theorem (Lean `wf_constructedState` with
`naturalOrthogonal_of_commuteBool`).

(f) *$n$.* $Q = \{0, \ldots, n - 1\}$ with $n$ the parent's qubit count, exact.

(g) *$k$.* A vector that is both pure-$X$ and pure-$Z$ is $0$, so the pure-$X$
and pure-$Z$ parts of $\mathcal C$ meet trivially and their sum is direct. Hence
$\dim \mathcal C = \mathrm{rank}\,H_X + \mathrm{rank}\,H_Z$ and the state's
$k = n - \mathrm{rank}\,H_X - \mathrm{rank}\,H_Z = n - \dim \mathcal S' = n - \dim \mathcal S = n - \mathrm{rank}\,S$,
the last equality by (a). This is the parent's $k$, the stabilizer-code $k$ of
its phase-insensitive generator group. The Lean statement `evalExpr_cliffordImage_k`
records $k$ in its rank form; the identification with $n - \mathrm{rank}\,S$ is this
hand derivation and the randomized checks in `machine/test_clifford_image.py`.

(h) *Output is an `L-NESTED-CSS` state.* The natural rows are the rows of
`L-NESTED-CSS` on $(H_X, H_Z)$, so every evaluation is the nested CSS code of
its two natural matrices, as every CSS code is (`TAXONOMY.md`, derivation (U)).
The admission adds an input type, a stabilizer code with declared block
Cliffords, not a new class of codes.

(i) *Distances are not derived.* For $b = 1$ a single-qubit Clifford preserves
Pauli weight, so the Pauli distance of the parent and the image agree; for
$b > 1$ the bounds of `TAXONOMY.md` §4.4 hold conditionally on the Clifford
type. Neither is a cell here: no automatic distance rule is attached (§2 card).

**Mechanization.** The production `StateExpr.cliffordImage` (`Term.lean`), the
state update `cliffordImageState` (`Constructors.lean`), and the rule
`EvalExpr.cliffordImage` (`Eval.lean`) carry premises (i)--(iii) as decidable
Boolean checks (`cliffordTyped`, `splitBool`, `naturalCommuteBool`). The
theorems `evalExpr_cliffordImage_wf`, `_n` and `_k` (`ConstructorAssembly.lean`)
give (e), (f) and the rank form of (g); the judgment-soundness instances
`instCliffordImageN` and `instCliffordImageK` (`ExpandedSoundness.lean`) carry
the structural rows under `ext_judgment_soundness_of_term`. The kernel-checked instances
`clifford_hadamard4` ($n = 4$, $b = 1$, a Hadamard on one qubit taking $XXXZ, ZZZX$
to the toric pair $XXXX, ZZZZ$, $k = 2$) and `clifford_block4` ($n = 4$, $b = 2$,
the non-CSS parent $XXXI, ZZIX$ taken by $\mathrm{CNOT} \cdot H_2$ on the second
block to $XXXX, ZZZZ$, $k = 2$) are generated by
`machine/experiments/constructor_lean_instances.py`. Python checks, in
`machine/test_clifford_image.py`, refusals and randomized pullbacks of CSS codes
under random symplectic blocks, recovering the CSS group with $k = n - \mathrm{rank}$.
No `sorry` and no axiom is used. The general identity (g) and the distance
remarks (i) are hand derivations, not Lean theorems.


## 4.56 `P-RELABEL` (`OBL-PRESENTATION-CONJUGATION`, `OBL-WELL-FORMEDNESS-PRESERVATION`)

Dated hand derivation, 2026-11-27. This is evidence, not a proof.
Its Lean counterparts are named at each step. They do not mechanize the
derivation in full.

**Setting.** $\sigma$ is applicable to $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$,
so it is a bijection $Q \to \sigma(Q)$. Write $\sigma C$ for the output of the
§2 card. For a support $S \subseteq Q$ write $\sigma S$ for its image, and for
a vector $v \in \mathbb{F}_2^Q$ write $\sigma v$ for the vector on $\sigma(Q)$
with $(\sigma v)_{\sigma q} = v_q$.

**Lemma A (coordinates).** For every displayed row $r$,
$\mathrm{vec}_{\sigma(Q)}(\sigma r) = \sigma\,\mathrm{vec}_Q(r)$. For any two
supports, $|\sigma S \cap \sigma S'| = |S \cap S'|$, and $|\sigma S| = |S|$.
*Proof.* $\sigma q \in \sigma S$ iff $q \in S$, since $\sigma$ is injective.
That gives the first claim, and the counts follow because $\sigma$ maps
$S \cap S'$ bijectively onto $\sigma S \cap \sigma S'$. $\square$ In Lean, the
namespace is transported position by position, so the two row vectors are
equal lists (`rowVector_relabel`). The overlap count is
`supportIntersectionSize_relabel`.

**Well-formedness.** I1: every overlap parity of an $X$-row with a $Z$-row is
the parent's, by Lemma A. I2: $v \mapsto \sigma v$ is a linear isomorphism, so
span membership and independence transport in both directions. I3:
identifiers are untouched, nothing is minted, and $\mathsf{used}$ is unchanged.
I4: sectors are untouched. I5: the appended `P-RELABEL` record names only
live and retired identifiers already in $\mathsf{used}$. Supports stay inside
the new namespace, stay repeat-free (injectivity), and are re-sorted.
$\square$ This is mechanized as `wf_relabelState` (`GraftWellFormedness.lean`).
It derives the child's well-formedness from the parent's, so the rule carries
no well-formedness premise.

**Determinism.** The update is a function of $C$ and $\sigma$ (`eval_unique`).
It is $\equiv$-input invariant: two $\equiv$-equal inputs have the same
namespace, rows and `used` as sets, and the update acts row by row.

**Carried properties.** Each of the following is exact.

- $n' = n$, since $\sigma$ is a bijection (`eval_relabel_n`).
- $k' = k$: the sector ranks are equal by Lemma A.
- $w' = w$: support sizes are preserved by Lemma A.
- Tanner connectivity: the Tanner graph of $\sigma C$ is the image of the
  parent's under $\sigma$ on qubit nodes and the identity on check nodes. It
  is isomorphic, so the component count carries.
- $d_X$, $d_Z$, $d$: $v \mapsto \sigma v$ maps the $\sigma$-sector logicals of
  $C$ bijectively and weight-preservingly onto those of $\sigma C$, since it
  preserves both spans and every overlap parity.
- $r$: under the transported layout $\lambda' = \lambda \circ \sigma^{-1}$ on
  $\sigma(Q)$, every row's diameter is unchanged, so $r' = r$ and layout
  honesty is preserved. Under any other layout, $r$ is recomputed.

**Ledger.** Every interval endpoint carries. A witness $w$ is carried as
$\sigma w$ and revalidated in the child. A generator claim
$\mathsf{gen}_i(r, \tau, S)$ becomes $\mathsf{gen}_{i+1}(r, \tau, \sigma S)$
(`Derives.genRelabel`). `W13` is untouched, because no identifier is
retired.

**Conjugation (`OBL-PRESENTATION-CONJUGATION`).** Since `P-RELABEL` is now a
command, §4.25's transported-command congruence can be stated inside the
calculus. Let $m$ be a command in the scope below and $\sigma m$ its
transported command. Every command in the scope fixes the namespace of its
child from the input and its argument alone, and that namespace is contained
in the input's: write $Q_m(C) \subseteq Q(C)$ for it. It is $Q(C)$ itself,
except that $\mathrm{graft}_q$ removes $q$, and a sequence removes what its
parts remove. The relabeling after $m$ is $\sigma$ restricted to that
namespace, $\sigma_m = \sigma|_{Q_m(C)}$. Then, for every state $C$ on which
$\sigma$ is applicable,

$$
\mathrm{Eval}(m;\ \mathrm{relabel}_{\sigma_m},\, C,\, T) \iff
\mathrm{Eval}(\mathrm{relabel}_\sigma;\ \sigma m,\, C,\, T).
$$

For a command that keeps the namespace, $\sigma_m = \sigma$, and the law reads
$m;\ \mathrm{relabel}_\sigma$ against $\mathrm{relabel}_\sigma;\ \sigma m$.
The restriction is needed for `E-GRAFT`. Without it the law is **false**. On
the toric code `hypergraph_product(rep_3, rep_3)` with $q = 0$ and
$\sigma(p) = p + 100$, the right side evaluates with $n = 17$. On the left
side, $\mathrm{relabel}_\sigma$ is refused, because its domain is all 18
qubits and the grafted child has 17.

*Proof.* (⇒) Take $C \xrightarrow{m} C_1 \xrightarrow{\sigma_m} T$. Then
$Q(C_1) = Q_m(C)$, so $T$ is $\sigma C_1$, the transport of $C_1$ along
$\sigma$. §4.25 and the clauses below give
$\mathrm{Eval}(\sigma m, \sigma C, \sigma C_1)$, and $\sigma$ is applicable to
$C$ by hypothesis. (⇐) Take
$C \xrightarrow{\sigma} \sigma C \xrightarrow{\sigma m} T$. The backward half
of §4.25 and the clauses below give some $C_1$ with $\mathrm{Eval}(m, C, C_1)$
and $T = \sigma C_1$. Since $Q(C_1) = Q_m(C)$, the domain of $\sigma_m$ is
exactly $Q(C_1)$, so $\mathrm{relabel}_{\sigma_m}$ applies to $C_1$ and gives
$T$. $\square$

The scope is the four kernel commands `C-SKIP`, `C-ADD-CHECK`,
`C-DELETE-CHECK` and `C-SEQUENCE`, plus `E-GRAFT` (all by §4.25), `E-SPLIT`,
and `P-RELABEL` with a permutation of the namespace. `C-DIRECT-SUM` is an
expression constructor, so $m;\ \mathrm{relabel}_\sigma$ does not parse for
it, and it enlarges the namespace. It keeps §4.25's expression-level
congruence and is outside this law.

- **`E-SPLIT`.** It keeps the namespace. The transported command is
  $\mathrm{split}_{\sigma Q_A; R}$, identifier-stable in $R$.
  $Q_A \subseteq Q$ iff $\sigma Q_A \subseteq \sigma Q$. Displayedness is
  identifier-stable. A row crosses $Q_A$ iff its image crosses $\sigma Q_A$, by
  bijectivity. `deleteAll` commutes with the row-wise transport.
- **`P-RELABEL` with a permutation $\tau$ of $Q$** (that is, $\tau(Q) = Q$).
  It keeps the namespace. The transported command is
  $\mathrm{relabel}_{\sigma\tau\sigma^{-1}}$, whose domain is $\sigma(Q)$.
  Both sides send label $p$ to $\sigma(\tau(p))$, and each support $S$ to
  $\sigma\tau S$, so they reach the same state. A $\tau$ with
  $\tau(Q) \ne Q$ is outside the law: $\sigma$ is not defined on $\tau(Q)$, so
  the left side is refused.

The following is a separate law about relabelings, not an instance of the
displayed one. $\mathrm{relabel}_\sigma;\ \mathrm{relabel}_\tau$ has the same
evaluations as $\mathrm{relabel}_{\tau\circ\sigma}$ whenever
$\mathrm{dom}(\tau) = \sigma(Q)$, because the image of a sorted image is the
image. In particular $\mathrm{relabel}_\sigma;\ \mathrm{relabel}_{\sigma^{-1}}$
has the same evaluations as $\mathrm{skip}$, which is the partial inverse of
the operation (`TAXONOMY.md` §1.1).

The scope **excludes** `C-COLUMN-CNOT`. Its argument is positional, and a
$\sigma$ that does not preserve the order of $Q$ conjugates $U$ by the
re-sorting permutation, which is not stated here. It also excludes
`E-DECOUPLE`, the other Gate 6 cells, `P-REBASE`, and every expression
constructor. Those exclusions are `open`, not `false`.

**Mechanization.** The deletion clause is mechanized as a law about commands:
`relabel_delete_comm`, from the two-way simulation `eval_delete_relabel` /
`eval_delete_of_relabel` (`Relabel.lean`). Deletion keeps the namespace, so
no restriction enters it. The `C-SKIP` and `C-SEQUENCE` clauses are mechanized
for commands that keep the namespace (`relabelConj_skip`, `relabelConj_seq`,
2026-11-28). The addition, graft, split, and permutation clauses are
hand-derived only. Lean derives the child's
well-formedness with no premise (`wf_relabelState`), but its ledger theorems
use the sound reset for `relabel`, not the exact carry stated under *Ledger*
above. That carry is hand-derived only. ∎

## 4.57 `E-DECOUPLE` (`OBL-WELL-FORMEDNESS-PRESERVATION`, `OBL-JUDGMENT-SOUNDNESS`)

Dated hand derivation, 2026-11-27. This is evidence, not a proof.
`design/DECOUPLING_CONSTRUCTOR.md` §4 is the earlier candidate form of the
same cells.

**Factorization.** By the §2 card, $\mathrm{Eval}(\mathrm{decouple}, C, C')$
holds iff the typed premises and the certificate hold and
$\mathrm{Eval}(\mathrm{extend}_{\Delta;\vec a};\ \mathrm{cnotSwap}_{U_\gamma}, C, C')$.
So well-formedness of $C'$ is that of the two factors (§4.30, §4.42), and
determinism follows from theirs (`eval_unique`, `eval_deterministic`). The
ancilla rows always pass the extension's applicability premises: each lives on
a fresh qubit, so it commutes with every opposite-sector row and lies outside
its own sector's span.

**$n$ and $k$ (exact).** The extension adds $|\Delta| = |A|\,|G|$ qubits and
as many rows. Each row is independent of everything before it, because it is
the only row touching its qubit. So $k$ after the extension is
$k + |\Delta| - |\Delta| = k$. The column map keeps the namespace and $k$
(§4.42). Hence $n' = n + |A|\,|G|$ and $k' = k$. Mechanized as
`eval_decouple_n` and `eval_decouple_k` (`ExpandedSoundness.lean`), from `eval_extend_n`,
`eval_extend_k`, `eval_cnotSwap_n`, and `eval_cnotSwap_k`.

**Distances (window, not equality).** Write $C^+$ for the extended state.

1. *Ancillas.* Let an ancilla carry the row $X_a$. A $Z$-logical commutes with
   it, so it avoids $a$. An $X$-logical can be multiplied by $X_a$ to avoid $a$
   without gaining weight. In both sectors the least-weight logical classes of
   $C^+$ are those of $C$, so $d_\sigma(C^+) = d_\sigma(C)$. The $Z$ ancilla is
   the same with the sectors exchanged.
2. *Circuit.* $\mathrm{cnotSwap}_{U_\gamma}$ is the §4.42 transformation, so
   $\lceil d_\sigma(C)/\rho_\sigma^- \rceil \le d_\sigma(C') \le
   \rho_\sigma\, d_\sigma(C)$, with the four norms of `JUDGMENT_LAYER.md` §2k
   computed from $U_\gamma$. They are decidable from the term and are never
   supplied.

The full distance follows the sector minima. These are the cells of
`JUDGMENT_LAYER.md` §2m. They are hand-derived only.

**Displayed properties.** $w$ and the Tanner components are recomputed on the
output display. The namespace changes, so $r$ needs a layout supplied on
$Q \cup \Delta$, as for `E-EXTEND` (§4.30).

**Ledger and claims.** Carried rows keep their identifiers, so `W13` is
unchanged. Generator claims on the output are sourced by the step
(`Derives.genDecouple`). Parent witnesses are not carried; only child-valid
witnesses tighten an upper endpoint.

**What the certificate establishes, and what it does not.** On acceptance,
the output's stabilizer group in each sector is the target display's. The
consumer may therefore read the output as the target, for example a stack of
higher-form toric codes with ancillas, together with the exact $n$, $k$ and
the window above. It establishes nothing about the source paper's criterion
(translations acting trivially, vanishing gluing). That criterion stays the
source's account of *when* a certificate exists. Nothing runs the source's
algorithm. A rejected certificate is a `no_derivation` about that circuit, not
a claim that the code does not decouple. ∎

## 4.58 `A-QUOTIENT`, CSS-preserving instance (`OBL-WELL-FORMEDNESS-PRESERVATION`, `OBL-JUDGMENT-SOUNDNESS`)

Dated hand derivation, 2026-11-27. This is evidence, not a proof.

**Setting.** $G$ acts freely on $Q$ by permutations. Write $o(q)$ for the orbit
of $q$ and $\pi_* r$ for the projection of the §2 card.

**Lemma B (projected rows commute).** For an $X$-row $x$ and a $Z$-row $z$,
$\langle \pi_* x, \pi_* z\rangle$ is even. *Proof.* Modulo 2,
$\langle \pi_* x, \pi_* z\rangle = \sum_o |x \cap o|\,|z \cap o| =
\#\{(a, b) : a \in x,\ b \in z,\ b \in o(a)\}$. By freeness each such pair has
exactly one $g$ with $b = g a$. So the count is
$\sum_{g \in G} |x \cap g^{-1} z|$, where $g^{-1} z$ is the image of $z$ under
$g^{-1}$. By $G$-invariance $g^{-1} z$ lies in the $Z$ span. By I1, extended
bilinearly to the span, every term is even. $\square$ The rule keeps the
commutation premise explicit, as for `A-PULLBACK` and `A-PUSHOUT`, so it is
decided rather than assumed. Lemma B says that it never fails once freeness
and invariance hold.

**Well-formedness.** The output is the retained independent display of
commuting projected rows on a fresh namespace, with canonically minted
identifiers. I1–I5 hold by the §4.34 argument for retained displays.
Mechanized as `evalExpr_quotient_wf` (`ConstructorAssembly.lean`) through
`wf_constructedState`.

**Determinism.** `evalExpr_unique`. The output depends on the parent display
order, through which projected rows are retained and which identifiers they
receive. So, like `A-PRODUCT` and `A-DOUBLE`, it is not $\equiv$-input
invariant as a display. Its row spaces, $n$, and $k$ are.

**$n$ (exact).** Every orbit has $|G|$ elements by freeness, so
$n' = |Q|/|G|$. Lean records $n'$ as the number of orbit representatives
(`evalExpr_quotient_n`).

**$k$ (exact rank bookkeeping).** $k' = n' - \mathrm{rank}\,\pi_* X -
\mathrm{rank}\,\pi_* Z$, computed on the display. No closed form in $k$ of the
parent is claimed: the transfer theorem's logical count stays the conditional
slot of `JUDGMENT_LAYER.md` §2i, with no usable formula. Lean records this
bookkeeping as `evalExpr_quotient_k_gen`, with the ranks read from the
projected natural rows.

**$w$ (non-increase), Tanner components, $r$.** A projected support has at
most the parent's weight, since $|\mathsf{supp}\,\pi_* r| \le |\mathsf{supp}\,r|$
and retained rows are projected rows. So $w' \le w$, and $w'$ is recomputed
exactly. Tanner components are recomputed on the display. $r$ needs a layout
supplied for the quotient namespace (§2d.3).

**Distances.** No automatic cell. The constructed ledger starts at
$[0, +\infty)$ and rises only through a sourced bound or a validated witness
(`JUDGMENT_LAYER.md` §2g). The §2i slot stays as it was.

**The instance boundary.** Only CSS-preserving actions are admitted: pure
permutations, possibly with sector-preserving Cliffords, which act only on
phases for qubits. Sector-swapping and sector-mixing actions route as
`TAXONOMY.md` §2.15 records. Non-free actions are `no_derivation`.
Self-zipping and set-level coequalizers are handled by the separate
`coequalize(e; f, g)` production (§4.62, admitted 2026-12-03) for
single-code self-zipping and by `A-PUSHOUT` (§4.43) for two-code coequalizers. ∎

## 4.59 Elementary reachability and completeness boundaries (`OBL-ELEMENTARY-CODE-REACHABILITY`)

Dated hand derivation, 2026-11-28. Theorems 1 and 2, Corollary 1,
Lemma 1, Lemma 2, Proposition 1, and Proposition 2 are mechanized in
`lean/CodeCalculus/Reachability.lean`. Theorem 3 and Proposition 5 are
mechanized in `lean/CodeCalculus/FamilyPaths.lean` (2026-12-02),
Theorem 3 with one hypothesis that the hand derivation takes from I3 (stated
after its proof). Proposition 6 is mechanized in
`lean/CodeCalculus/HgpNonReachability.lean` (2026-12-02),
Proposition 7 in `lean/CodeCalculus/FamilyTransitions.lean` (2026-12-02),
and Theorem 4 in `lean/CodeCalculus/ExactReachability.lean`
(2026-12-02). Propositions 3, 4, and 8, Lemma 3, and Corollary 2
are hand-derived only. This is evidence in the repository, not a soundness
result, and it concerns code-level reachability, never distance.

**Setting.** $N = 70{,}000$ is the size of the identifier enumeration
(`STATE_MODEL.md` I3, capacity premise H-4). For a well-formed state $C$,
$Q(C)$ is its namespace, $\rho(C)$ is its number of displayed rows, and
$\mathsf{used}(C)$ is its identifier history. By I2, $\rho(C) = \dim X + \dim Z$.
Two states *agree on display*, written $C' \simeq C$, when $Q(C') = Q(C)$ as
sets and the displayed rows of $C'$, read in display order, have the same
sectors and supports as those of $C$. Agreement on display implies equal row
spaces in each sector. It ignores identifiers and `used`, so it is weaker than
`≡`.

The *elementary fragment* $\mathcal{E}$ is the set of commands built by
`C-SEQUENCE` from `C-SKIP`, `C-DELETE-CHECK`, `C-ADD-CHECK`, `E-PUNCTURE`, and
`E-EXTEND` with one new qubit and no added row. The *generating fragment*
$\mathcal{G} \subseteq \mathcal{E}$ omits `C-DELETE-CHECK` and `E-PUNCTURE`.

**Lemma 1.** For every finite identifier history $U$, the canonical mint of
$U$ has rank at most $|U|$.

*Proof.* The canonical mint is the least rank $c$ not in $U$. Every rank below
$c$ is in $U$, and these are $c$ distinct elements of $U$, so $c \le |U|$.
$\square$ (`canonicalMint_le_length`.)

**Lemma 2.** Let $S$ and $S_1, \ldots, S_m$ be supports in a namespace $Q$.
Then $S$ is in the $\mathbb{F}_2$-span of $S_1, \ldots, S_m$ exactly when some
index set $J \subseteq \{1, \ldots, m\}$ satisfies, for every $q \in Q$, that
$q \in S$ if and only if $q$ lies in an odd number of the $S_j$ with
$j \in J$. The condition reads $Q$ as a set and the rows through their
supports only. (`inSpanRows_rowVector_iff`, `inSpanRows_transfer`.)

The Lean state holds $Q$ as a list, and `E-EXTEND` re-sorts it. Lemma 2 is what
lets an independence premise stated over one ordering of $Q$ be read over
another.

**Theorem 1.** Let $C_1$ and $C_2$ be well-formed with
$|\mathsf{used}(C_1)| + \rho(C_2) \le N$. Then there are a command
$m \in \mathcal{E}$ and a well-formed state $T$ with $\mathrm{Eval}(m, C_1, T)$,
$T \simeq C_2$, and $\mathsf{used}(T)$ equal to $\mathsf{used}(C_1)$ together
with the $\rho(C_2)$ successive canonical mints over $\mathsf{used}(C_1)$.

*Proof.* The command has four phases.

1. *Delete.* Delete the displayed rows of $C_1$ one at a time. `C-DELETE-CHECK`
   needs the row displayed and independent. I2 gives independence, and
   deletion preserves well-formedness (§4.7), so I2 holds at every
   intermediate state. The phase mints nothing and ends at the check-free
   state on $Q(C_1)$ with history $\mathsf{used}(C_1)$.
2. *Puncture.* Puncture the qubits of $Q(C_1)$ one at a time. On a check-free
   state `E-PUNCTURE` at $q$ needs only $q$ in the namespace, and its output is
   check-free, so I1–I5 hold vacuously (§4.29). The phase ends at the state
   with empty namespace, no rows, and history $\mathsf{used}(C_1)$.
3. *Extend.* Add the qubits of $Q(C_2)$ one at a time by `E-EXTEND` with no
   added row. The premise is that the new label is not in the namespace, which
   holds because $Q(C_2)$ has no repeated label. Nothing is minted (§4.30). The
   phase ends at the check-free state on $Q(C_2)$.
4. *Add.* Add the rows of $C_2$ in display order. Suppose the first $j$ rows
   have been added, and let the next row have sector $\sigma$ and support $S$.
   The support premises of `C-ADD-CHECK` ($S \subseteq Q(C_2)$, no repeats,
   sorted) hold by the well-formedness of $C_2$. The displayed rows of the
   opposite sector have the supports of rows of $C_2$, so I1 of $C_2$ gives
   commutation. The displayed rows of sector $\sigma$ have the supports of a
   subfamily of the other $\sigma$-rows of $C_2$. I2 of $C_2$ says $S$ is not
   in the span of all of those, so it is not in the span of the subfamily, and
   Lemma 2 carries that across the ordering of the namespace. The history has
   $|\mathsf{used}(C_1)| + j < N$ elements, so by Lemma 1 the mint is inside
   the enumeration. The addition preserves well-formedness (§4.7).

After $\rho(C_2)$ additions the display agrees with that of $C_2$. $\square$
(`elementary_transition_complete`, from `delete_all_reach`,
`puncture_all_reach`, `extend_all_reach`, and `add_all_reach`.)

The feasibility sketch of 2026-11-25 punctures only $Q(C_1) \setminus Q(C_2)$
and extends only by $Q(C_2) \setminus Q(C_1)$. Both routes are valid. The one
above is the one mechanized.

**Theorem 2.** Let $C$ be well-formed with $\rho(C) \le N$. Then there are a
command $m \in \mathcal{G}$ and a well-formed state $T$ with
$\mathrm{EvalTerm}(m \triangleright \mathrm{empty}, T)$, $T \simeq C$, and
$\mathsf{used}(T)$ the first $\rho(C)$ ranks of the enumeration.

*Proof.* Phases 3 and 4 of Theorem 1, started at the value of `empty`.
$\square$ (`elementary_generation_complete`.) The term has $|Q(C)| + \rho(C)$
atomic commands.

**Corollary 1.** Let $e$ be a state expression whose base states are
well-formed, with $\mathrm{EvalExpr}(e, C)$ and $\rho(C) \le N$. Then the
conclusion of Theorem 2 holds for $C$.

*Proof.* $C$ is well-formed (§4.34 to §4.36 and the later constructor
derivations; `wf_of_evalExpr`). $\square$ (`constructor_reachable`.) So the
output of every admitted constructor is generated from `empty` by elementary
moves, up to $\simeq$. This is not a factorization of the constructor in the
sense of `OBL-DERIVED-TERM-FACTORIZATION`, since the identifiers differ.

**The v0.3.2 statement is false.** `OBL-ELEMENTARY-COMPLETENESS`, as recorded
in `stdCSS-3` / `v0.3.2`, listed the fragment without `C-SKIP`. Every command
of $\mathcal{G}$ without
`C-SKIP` strictly increases $|Q| + \rho$ (`generating_noSkip_grows`), so none
evaluates `empty` to a state that agrees on display with the empty code
(`empty_needs_skip`). The original clause 1 is therefore false at $n = 0$.
The two clauses proved below belong to the distinct obligation
`OBL-ELEMENTARY-CODE-REACHABILITY`; they also replace exact $Q$, $X$, and $Z$
equality with agreement on display.

**Theorem 3.** Say that a closed term *expresses* the class of
its value under $\simeq$. The closed terms $m \triangleright \mathrm{empty}$
with $m \in \mathcal{G}$ express exactly the well-formed presented CSS states
with at most $N$ displayed rows, and no closed term of the admitted language
expresses anything else.

*Proof.* Theorem 2 gives one inclusion. For the other, every value of a
closed term is well-formed (`OBL-WELL-FORMEDNESS-PRESERVATION`), and its
displayed rows carry distinct identifiers of the enumeration by I3, so it has
at most $N$ of them. $\square$

In Lean the first sentence of the theorem is `expressivity`: for a well-formed
$C$, some term $m \triangleright \mathrm{empty}$ with $m \in \mathcal{G}$ has a
value that agrees with $C$ on display exactly when $\rho(C) \le N$. The second
is `expressivity_of_term`, from `evalTerm_rows_le`. The Lean well-formedness
predicate does not bound identifier ranks, so "identifiers of the enumeration"
enters as a hypothesis: the identifier history of the value of the term's
expression lies below $N$. Every command preserves that
(`eval_used_within_capacity`), and it holds for `empty`. It is not derived in
Lean for the other expression constructors, whose rules carry a mint-capacity
premise from which it should follow.

The capacity bounds are these. Clause 1 needs $\rho(C) \le N$, which every
well-formed state satisfies. Clause 2 needs
$|\mathsf{used}(C_1)| + \rho(C_2) \le N$. That bound is necessary when $C_1$
is check-free: by Proposition 1 below, a state reached from $C_1$ keeps
$\mathsf{used}(C_1)$, and each of its rows was minted along the way, outside
$\mathsf{used}(C_1)$ and inside the enumeration. When $C_1$ displays rows that
$C_2$ also displays, a shorter path may need fewer mints, and no bound for
that case is claimed.

**Proposition 1.** For every command $m$ of the admitted
language, $\mathrm{Eval}(m, C, T)$ implies
$\mathsf{used}(C) \subseteq \mathsf{used}(T)$.

*Proof.* By induction on the derivation. Each transition either leaves `used`
unchanged or appends its mints (§2 cards). $\square$ (`used_subset_of_eval`,
over every `Command` constructor.)

**Proposition 2.** If $\mathrm{Eval}(m, C_1, T)$
and $T \equiv C_2$, then $\mathsf{used}(C_1) \subseteq \mathsf{used}(C_2)$.
In particular there are well-formed states $C_1 \simeq C_2$ such that no
command evaluates $C_1$ to a state `≡` to $C_2$.

*Proof.* The first claim is Proposition 1 with the `used` clause of `≡`
(`equiv_reach_needs_used`). For the second, add a check to the free code on
one qubit and delete it. The result has no rows and history $\{a_1\}$, the
free code has no rows and empty history, and the two agree on display.
$\square$ (`exact_reachability_fails`, with the empty namespace.)

The inclusion is necessary, not sufficient: a target row must also carry the
identifier the canonical mint produces at the step that adds it. Theorem 4
characterizes the `≡`-reachable pairs for the elementary fragment.

**Theorem 4 (2026-12-02).** An identifier is its rank in the
enumeration of `STATE_MODEL.md` I3, and "smaller" compares ranks. Let $C_1$
and $C_2$ be well-formed. There are a command $m \in \mathcal{E}$ and a state
$T$ with $\mathrm{Eval}(m, C_1, T)$ and $T \equiv C_2$ if and only if the
following three conditions hold.

1. $\mathsf{used}(C_1) \subseteq \mathsf{used}(C_2)$.
2. Every identifier of $\mathsf{used}(C_2) \setminus \mathsf{used}(C_1)$ has
   rank below $N$, and every smaller identifier is in $\mathsf{used}(C_2)$.
3. Every displayed row of $C_2$ whose identifier is in $\mathsf{used}(C_1)$ is
   a displayed row of $C_1$, with the same identifier, sector, and support.

Conditions 1 and 2 say that $\mathsf{used}(C_2) \setminus \mathsf{used}(C_1)$
is the set of the first $j$ canonical mints over $\mathsf{used}(C_1)$, for
$j$ its size, all inside the enumeration. No condition relates $Q(C_1)$ to
$Q(C_2)$.

*Proof.* Necessity. Call the three conditions, read between a source $S$ and
a result $T$ of an evaluation, the invariant. It holds between a state and
itself, and it is transitive: if $x \in \mathsf{used}(T)$ is not in
$\mathsf{used}(S)$, then either $x$ is in the history of the intermediate
state, and the first evaluation supplies the bound and the smaller
identifiers, or it is not, and the second does; a row of $T$ with identifier
in $\mathsf{used}(S)$ is a row of the intermediate state and then of $S$.
`C-DELETE-CHECK` and `E-PUNCTURE` keep `used` and remove rows, and `E-EXTEND`
with no added row keeps both. `C-ADD-CHECK` appends the canonical mint $c$ of
$\mathsf{used}(S)$, which is below $N$ by the capacity premise, has every
smaller identifier in $\mathsf{used}(S)$, and is not in $\mathsf{used}(S)$,
so the added row is not one whose identifier is in $\mathsf{used}(S)$. By
induction the invariant holds along every command of $\mathcal{E}$, and the
three clauses of `≡` carry it from $T$ to $C_2$.

Sufficiency. Assume the three conditions. The command has four phases, and
every state it passes through is well-formed.

1. *Delete.* Delete each displayed row of $C_1$ that is not a displayed row
   of $C_2$ (I2 gives the premise). The rows that remain are the rows common
   to both displays.
2. *Extend.* Extend by each label of $Q(C_2)$ that is not in the namespace.
   The display is unchanged, and a display stays well-formed over a larger
   namespace: I2 over the larger namespace restricts to I2 over the smaller
   one, because no row has a label outside the smaller one (Lemma 2).
3. *Puncture.* Puncture each label of the namespace that is not in $Q(C_2)$.
   Every remaining row is a row of $C_2$, so its support lies in $Q(C_2)$ and
   no puncture removes it. The state now has the namespace of $C_2$, the rows
   common to both displays, and the history $\mathsf{used}(C_1)$. By
   condition 3 its rows are exactly the rows of $C_2$ whose identifier is in
   its history.
4. *Mint.* Repeat while some identifier of $\mathsf{used}(C_2)$ is missing
   from the history $U$ of the current state $S$. Let $c$ be the canonical
   mint of $U$ and $y$ a missing identifier. Then $c \le y$, since every
   identifier smaller than $c$ is in $U$. By condition 2, $y < N$ and every
   identifier smaller than $y$ is in $\mathsf{used}(C_2)$, so $c < N$ and
   $c \in \mathsf{used}(C_2)$. If a displayed row $r$ of $C_2$ has identifier
   $c$, apply `C-ADD-CHECK` with its sector and support. The premises hold:
   the support lies in $Q(C_2)$; it has even overlap with the opposite-sector
   rows of $S$, which are rows of $C_2$ (I1 of $C_2$); and it is outside the
   span of the same-sector rows of $S$, which are rows of $C_2$ other than
   $r$ (I2 of $C_2$, a span of a subset being inside the span of the set).
   The added row is $r$. Otherwise no row of $C_2$ has identifier $c$. Extend
   by a label $q$ outside the namespace, add the $X$-check $\{q\}$, which
   commutes with every row and is independent of them because no row
   contains $q$, and puncture $q$. The namespace and the display are those of
   $S$, and the history has gained $c$. In both cases the rows of the new
   state are again the rows of $C_2$ whose identifier is in its history, and
   the canonical mint has strictly increased, so the loop ends after at most
   $N$ rounds.

When the loop ends the state has the namespace of $C_2$, a history equal to
$\mathsf{used}(C_2)$ as a set (condition 1 and the loop's exit), and the rows
of $C_2$ whose identifier is in that history, which are all of them. So it is
`≡` to $C_2$. $\square$ (`exact_reach_iff`; necessity
`exact_reach_necessary`, sufficiency `exact_reach_sufficient`.)

Three points the statement settles. The order of the identifiers among the
newly added rows adds no constraint beyond condition 2, since the rows of a
well-formed target can be added in any order. A retained row is never
punctured, since its support lies in $Q(C_2)$. An identifier of
$\mathsf{used}(C_2)$ that no row of $C_2$ carries is minted and retired on a
scratch qubit, which is always available. The theorem is about
$\mathcal{E}$ only: a command that changes a row while keeping its
identifier is outside it.

**Proposition 5.** For an integer $c \ge 0$, let $\mathrm{CSS}_{\ge c}$ be the
set of well-formed states with at least $c$ qubits (`TAXONOMY.md`, derivation
(U)). Let $C_1$ and $C_2$ be in $\mathrm{CSS}_{\ge c}$ with
$|\mathsf{used}(C_1)| + \rho(C_2) \le N$. Then the command $m$ of Theorem 1 can
be chosen so that every state its evaluation passes through, after each atomic
command, is in $\mathrm{CSS}_{\ge c}$.

*Proof.* Reorder the phases of Theorem 1: delete the rows of $C_1$, extend by
the qubits of $Q(C_2) \setminus Q(C_1)$, puncture the qubits of
$Q(C_1) \setminus Q(C_2)$, then add the rows of $C_2$. The premises are those
checked in Theorem 1, since the extension and puncture phases act on
check-free states. The namespace is $Q(C_1)$ through the deletions, contains
$Q(C_1)$ through the extensions, contains $Q(C_2)$ through the punctures, and
is $Q(C_2)$ through the additions, so it never has fewer than $c$ labels.
Every intermediate state is well-formed. $\square$

Proposition 5 is mechanized as `elementary_transition_inside` and, with the
threshold $c$, `elementary_transition_inside_ge` (`FamilyPaths.lean`). The
states an evaluation passes through are those of `Trace`, one per atomic
command. The Lean statement is that each of them is well-formed and has at
least as many qubits as $C_1$ or as $C_2$. The identification of a family with
$\mathrm{CSS}_{\ge c}$ is derivation (U), which is hand-derived, so no
family-level row is machine-checked by it. It makes each family that derivation (U)
identifies with some $\mathrm{CSS}_{\ge c}$ transition complete for the
elementary fragment (`TAXONOMY.md`, *Family-internal transition
completeness*).

**Proposition 6 (2026-11-29).** The HGP family $F_{\text{L-HGP}}$
is not transition complete for the elementary fragment $\mathcal{E}$.

*Proof.* Let $C_1$ be the value of $\mathrm{hgp}([1], [1])$: by the `L-HGP`
card, $Q = \{0, 1\}$, one $X$-row and one $Z$-row, each with support
$\{0, 1\}$. Let $C_2$ be the value of $\mathrm{hgp}([0], [0])$: the
check-free state on $Q$. Both are members. We show that every atomic command
of $\mathcal{E}$ other than `C-SKIP` that applies to $C_1$ yields a state
outside the family, so every $\mathcal{E}$-path inside the family from $C_1$
evaluates to $C_1$ itself, whose row spaces are not those of $C_2$.

Membership on $n$ qubits needs an input with $n_1 n_2 + m_1 m_2 = n$ and
$m_i, n_i \ge 1$, so every member has $n \ge 2$, and for $n = 2$ the inputs
are the four pairs of $1 \times 1$ matrices. Their values have $X$ and $Z$
row spaces of equal rank (both $0$ for $([0], [0])$; $\{0\}$ and $\{1\}$,
$\{1\}$ and $\{0\}$, and $\{0,1\}$ twice, each of rank 1, for the other
three).

- `C-DELETE-CHECK` removes one of the two rows. The result has row spaces of
  ranks 1 and 0 on two qubits, so it is not a member.
- `C-ADD-CHECK` has no instance. The only nonzero vector of
  $\mathbb{F}_2^{Q}$ that commutes with the row $\{0, 1\}$ is $\{0, 1\}$
  itself, which lies in the span of either sector, so the premise $r \notin X$
  (resp. $r \notin Z$) fails.
- `E-PUNCTURE` leaves one qubit, and no member has fewer than two.
- `E-EXTEND` by one new qubit $p$ and no row gives a state on three qubits
  whose $X$ and $Z$ row spaces are each spanned by one vector of weight 2.
  Every member on three qubits has $(n_1 n_2, m_1 m_2) \in \{(1, 2), (2, 1)\}$.
  For $(n_1, n_2, m_1, m_2) = (1, 1, 2, 1)$ the value has two independent
  $X$-rows when $H_2 = [1]$, and $X$-rows supported on the single left qubit
  when $H_2 = [0]$; for $(1, 1, 1, 2)$ the same holds with the sectors
  exchanged and $H_1$ in place of $H_2$. For $(2, 1, 1, 1)$ the value has two
  independent $Z$-rows when $H_2 = [1]$, and $Z$-rows supported on the single
  right qubit when $H_2 = [0]$; for $(1, 2, 1, 1)$ the same holds for the
  $X$-rows with $H_1$ in place of $H_2$. In every case some sector has rank 2
  or a span containing no vector of weight 2, so the state is not a member,
  under any bijection of the qubits.

$\square$ The result is code-level: it holds for every presentation of
$C_1$, since both of its sectors have rank 1 and so a single possible
display. The finite cases are also checked by exhaustive enumeration in
`machine/experiments/hgp_transition_search.py` (`machine/test_hgp_transition_search.py`).
Mechanized as `hgp_not_elementary_transition_complete`
(`lean/CodeCalculus/HgpNonReachability.lean`, 2026-12-02): no elementary
command evaluates the value of $\mathrm{hgp}([1],[1])$ to a state with the code
of $\mathrm{hgp}([0],[0])$ while every state of its `Trace` is a member. The
Lean membership predicate `HgpMember` is the code-level one of `TAXONOMY.md`:
some `hgp` input evaluates to a state that a bijection of the qubits carries,
row space by row space, onto the given one. The finite cases are a
kernel-checked `decide` over the 26 binary matrices with at most two rows and
two columns (`hgp_small_sigs`), and the script above is a cross-check of that
enumeration, not part of the proof. The counterexample is the smallest
member, of $k = 0$. Whether the family is transition complete on the members
with $k \ge 1$, or on those above some size, is not settled here; the same
script finds members of every size up to six from which no path of deletions
and punctures alone reaches a check-free state inside the family, which is
evidence about such restricted statements and not a refutation of them.
Corollary 2 below refutes both restricted statements.

**Restricted statements.** For a family $F$ and a subset $F' \subseteq F$,
say that $F'$ is transition complete for $\mathcal{E}$ when every two members
of $F'$ are joined by an $\mathcal{E}$-path that passes only through members
of $F'$. Such a path is an $\mathcal{E}$-path inside $F$. So two members of
$F'$ that are joined by no $\mathcal{E}$-path inside $F$ refute the statement
for $F'$.

A state is *check-free* when it displays no row, so that both of its row
spaces are zero.

**Lemma 3 (2026-12-02).** Let $C$ be a member of the HGP family
$F_{\text{L-HGP}}$ or of the lifted family $F_{\text{L-LIFTED}}$. Then the
$X$ row space of $C$ is zero if and only if its $Z$ row space is zero.

*Proof.* A bijection of the qubits maps a zero row space to a zero row space,
so by the definition of membership it is enough to treat the value of a
well-typed input. The row space of a sector of that value is the span of the
natural rows of the sector, since the retained display spans what the natural
rows span (§4.34). So a sector's row space is zero exactly when every natural
row of the sector has empty support.

For $\mathrm{hgp}(H_1, H_2)$, the natural $X$-row $(a, j)$ has support
$\{(i, j) : H_1[a, i] = 1\} \cup \{(a, b) : H_2[b, j] = 1\}$. If
$H_1[a, i] = 1$, the row $(a, j)$ contains the left qubit $(i, j)$ for each
of the $n_2 \ge 1$ values of $j$. If $H_2[b, j] = 1$, the row $(a, j)$
contains the right qubit $(a, b)$ for each of the $m_1 \ge 1$ values of $a$.
So every natural $X$-row is empty exactly when $H_1 = 0$ and $H_2 = 0$. The
natural $Z$-row $(i, b)$ has support
$\{(i, j) : H_2[b, j] = 1\} \cup \{(a, b) : H_1[a, i] = 1\}$, and the same
argument with $n_1 \ge 1$ and $m_2 \ge 1$ gives that every natural $Z$-row is
empty exactly when $H_1 = 0$ and $H_2 = 0$.

For $\mathrm{lift}_G(A, B)$, the natural $X$-row $(a, j, h)$ carries row $h$
of $L(A[a, i])$ on the left block $(i, j)$ and row $h$ of $R(B[b, j]^{*})$ on
the right block $(a, b)$. Each pair $(a, i)$ and each pair $(b, j)$ occurs in
some natural $X$-row, the matrix dimensions being at least 1. So every natural
$X$-row is empty exactly when $L(A[a, i]) = 0$ for all $a$ and $i$ and
$R(B[b, j]^{*}) = 0$ for all $b$ and $j$. The natural $Z$-row $(i, b, h)$
carries row $h$ of $R(B[b, j])$ and row $h$ of $L(A[a, i]^{*})$, so every
natural $Z$-row is empty exactly when $R(B[b, j]) = 0$ and
$L(A[a, i]^{*}) = 0$ for all indices. By the `L-LIFTED` card,
$L(x^{*}) = L(x)^{T}$ and $R(y^{*}) = R(y)^{T}$, and a matrix is zero exactly
when its transpose is. The two conditions are therefore the same. With a
subgroup argument the matrices are $L_H$ and $R_H$ of §4.49, which satisfy
the same two transpose identities, and the argument is unchanged. There
$L_H(x)$ can be zero for $x \ne 0$, which is why the condition is stated on
the matrices and not on $A$ and $B$. $\square$

**Proposition 7 (2026-12-02).** Let $F$ be a set of well-formed
states in each of which the $X$ row space is zero if and only if the $Z$ row
space is zero. Let $C_1 \in F$ be check-free. Then every state that an
$\mathcal{E}$-path inside $F$ from $C_1$ passes through is check-free. So
$C_1$ is joined inside $F$ to no member that has a nonzero row space.

*Proof.* Let $T$ be a check-free state and apply one atomic command of
$\mathcal{E}$ to it. `C-SKIP` returns $T$. `C-DELETE-CHECK` has no instance,
since $T$ displays no row. `E-PUNCTURE` and `E-EXTEND` with no added row
display no row. `C-ADD-CHECK` in sector $\sigma$ displays exactly one row, so
its child has a nonzero $\sigma$ row space and a zero row space in the other
sector, and it is not in $F$. By induction on the atomic commands of the
path, every state the path passes through is check-free. The path ends at a
state with the row spaces of its target, so the target is check-free.
$\square$

Proposition 7 is mechanized as `not_joined_of_rowless`
(`lean/CodeCalculus/FamilyTransitions.lean`), over `Trace`, with the
hypothesis on $F$ stated on displayed rows (`SectorsTogether`). Lemma 3, which
supplies that hypothesis for two families, is not mechanized, so no
family-level row is machine-checked.

**Corollary 2 (2026-12-02).** Fix $n_0 \ge 0$. Neither the HGP
family nor the lifted family is transition complete for $\mathcal{E}$, and
neither is its subset of members with $k \ge 1$, its subset of members with
at least $n_0$ qubits, or the intersection of those two subsets.

*Proof.* For $n \ge 2$ the check-free state on $n$ qubits is the value of
$\mathrm{hgp}(H_1, H_2)$ with $H_1$ the zero matrix of size $1 \times (n-1)$
and $H_2 = [0]$, since $n_1 n_2 + m_1 m_2 = (n - 1) + 1$. It has $k = n$. For
$p \ge 2$ let $R_p$ be the $(p-1) \times p$ matrix whose row $a$ has ones in
columns $a$ and $a + 1$. The value $S_p$ of $\mathrm{hgp}(R_p, R_p)$ has
$p^2 + (p-1)^2$ qubits, displays rows, and has $k = 1$ by the closed form
$k = (n_1 - r_1)(n_2 - r_2) + (m_1 - r_1)(m_2 - r_2)$ with $r_1 = r_2 = p - 1$
(`hgpState_k_closed`, `lean/CodeCalculus/ClosedK.lean`). Choose
$n \ge \max(n_0, 2)$ and $p$ with $p^2 + (p-1)^2 \ge n_0$. The check-free
state on $n$ qubits and $S_p$ are members of the HGP family with $k \ge 1$ and
at least $n_0$ qubits. Over the trivial group `lift` is `hgp` (the `L-LIFTED`
card), so both are members of the lifted family. By Lemma 3 each family
satisfies the hypothesis of Proposition 7, so the two states are joined by no
$\mathcal{E}$-path inside either family. $\square$

**The balanced family.** Lemma 3 fails for $F_{\text{L-BALANCED}}$. Take
$G = \mathbb{Z}_2$, $H_1$ the $2 \times 1$ matrix of ones with the generator
exchanging its two rows, and $H_2 = [1\ 1]$ with the generator exchanging its
two columns. Both are equivariant. The left pairs $(0, 0)$ and $(0, 1)$ form
one orbit and the right pairs $(0, 0)$ and $(1, 0)$ form one orbit, so
$n = 2$. The pairs $(a, j)$ form the two orbits $\{(0,0), (1,1)\}$ and
$\{(0,1), (1,0)\}$, and by the `L-BALANCED` card each gives the natural
$X$-row that contains both qubits. The pairs $(i, b)$ form the single orbit
$\{(0, 0)\}$, and $\zeta(0, 0)$ meets each qubit orbit in two qubits, so the
natural $Z$-row is empty. The value has the single $X$-row $\{0, 1\}$ and no
$Z$-row. So Proposition 7 does not apply to the balanced family. The
counterexample of Proposition 6 does not transfer either: deleting the
$Z$-row of the value of $\mathrm{hgp}([1], [1])$ leaves that same state, a
balanced member. Transition completeness of the balanced family for
$\mathcal{E}$ is `open`. `machine/experiments/family_transition_checks.py`
enumerates the balanced products over $\mathbb{Z}_2$ of matrices with at most
two rows and two columns: they give 5 of the 9 CSS codes on two qubits up to
a bijection, 2 of them with exactly one sector displayed. A bounded
enumeration is evidence about the family. It does not decide membership of
the remaining codes, since a larger group or larger matrices may give them,
and it is neither a proof nor a refutation of the statement.

**Proposition 8 (2026-12-02).** Let $F_c$ be the family of an
expression constructor $c$ that takes states as inputs (`TAXONOMY.md`,
*Family-internal transition completeness*).

1. Every well-formed state with at least one qubit is in
   $F_{\text{A-CONCAT}}$.
2. Every well-formed state is in $F_{\text{A-PRODUCT}}$.
3. Every member of $F_{\text{A-DOUBLE}}$ has an even number of qubits, and
   $F_{\text{A-DOUBLE}}$ is not transition complete for $\mathcal{E}$.

*Proof.* Write $I$ for the value of $\mathrm{free}(\{0\})$: one qubit, no
row, $k = 1$.

1. Let $O$ be well-formed on $N \ge 1$ qubits and take
   $\mathrm{concat}(O, I; \vec B)$ with $\vec B$ the singletons of the labels
   of $O$ in increasing order. Here $n_{\mathrm{in}} = k_{\mathrm{in}} = 1$,
   and the representatives of the one logical are the $X$-vector $\{0\}$ and
   the $Z$-vector $\{0\}$. By the `A-CONCAT` card the output has the qubits
   $0, \ldots, N - 1$, copy $j$ at label $j$, no inner row, and for each row
   $h$ of $O$ the row of the same sector whose support is the set of $j$ with
   the label of $B_j$ in $h$. That is $O$ under the bijection that sends the
   label of $B_j$ to $j$.
2. Let $A$ be well-formed and take $\mathrm{product}(A, I)$. Here
   $m_X^B = m_Z^B = 0$ and $n_B = 1$, so by the `A-PRODUCT` card the qubits
   are the pairs $(i, 0)$ and $n = n_A$. The natural $X$-rows are one per
   $X$-row $x$ of $A$, with support the pairs $(i, 0)$ for $i \in x$, and the
   natural $Z$-rows are one per $Z$-row $z$ of $A$, with support the pairs
   $(i, 0)$ for $i \in z$. That is $A$ under the bijection that sends $i$ to
   $(i, 0)$.
3. By the `A-DOUBLE` card $n = 2 n_C$. For $m \in \{1, 2\}$ the value of
   $\mathrm{double}(\mathrm{free}(\{0, \ldots, m - 1\}))$ with the empty
   wiring is the check-free state on $2m$ qubits, so the check-free states on
   2 and on 4 qubits are members. An atomic command of $\mathcal{E}$ changes
   the number of qubits by at most one: `E-EXTEND` adds one, `E-PUNCTURE`
   removes one, and the others keep the namespace. An $\mathcal{E}$-path from
   the first state to the second therefore passes through a state on 3
   qubits, which is not a member. $\square$

Every output of an expression constructor is a well-formed state, so by
items 1 and 2 $F_{\text{A-PRODUCT}} = \mathrm{CSS}_{\ge 0}$, and
$F_{\text{A-CONCAT}}$ is $\mathrm{CSS}_{\ge 1}$ or $\mathrm{CSS}_{\ge 0}$
according to whether the empty state with the empty block list is an input.
The card admits it, since the empty list partitions the empty namespace, and
the consumer refuses an empty block list. In either case Proposition 5 makes
the family transition complete for $\mathcal{E}$ under the H-4 capacity
bound. The finite checks of items 1 to 3 are in
`machine/experiments/family_transition_checks.py`
(`machine/test_family_transition_checks.py`).

**Judgment completeness.** Fix a property $P$ of `JUDGMENT_LAYER.md` §7.1 and a
set $\mathcal{T}$ of closed terms. The rule system is *complete for $P$ on
$\mathcal{T}$* when, for every $t \in \mathcal{T}$ with value $T$, every true
claim about $P(T)$ in the assertion language has a derivation that uses no
supplied hypothesis. It is *relatively complete* when the derivation may use
supplied priced hypotheses that are true.

**Proposition 3.** The `stdCSS-3` rule system, as of 2026-11-28, is not
complete for the sector distances on any $\mathcal{T}$ that contains a term
ending in an unpriced `C-DELETE-CHECK`.

*Proof.* The value has a sector distance, so a true claim of its exact value
exists. No rule concludes an exact post-deletion distance without a supplied
price (`JUDGMENT_LAYER.md` §2 carry table and §3; the cell is `unavailable`).
$\square$

This is the recorded `unavailable` cell read as a completeness statement. It
says that no derivation closes in this rule system, not that none could in a
later one (`JUDGMENT_LAYER.md` §4).

**Proposition 4.** Read the capacity $N$ as a parameter. Let $D$ be a sound
rule system for lower-bound claims $d_\sigma(t) \ge w$ on closed terms $t$,
where $d_\sigma$ is a sector distance, whose derivations can be checked in
time polynomial in the size of $t$ and of the derivation. If $D$ is complete
on the terms $m \triangleright \mathrm{empty}$ with $m \in \mathcal{G}$, with
derivations of size polynomial in the size of the term, then
$\mathrm{NP} = \mathrm{coNP}$.

*Proof.* Let $H$ be a binary matrix with independent rows and $w$ a positive
integer. The state $C_H$ whose rows of one sector are the rows of $H$, with no
row of the other sector, is well-formed. By Theorem 2 it is the value of a
term $t_H$ computed in polynomial time. The logical representatives of the
sector with no rows are the nonzero vectors of $\ker H$, so the corresponding
sector distance is at least $w + 1$ exactly when $\ker H$ has no nonzero
vector of weight at most $w$. Deciding whether such a vector exists is
NP-complete (Vardy, 1997; `design/PRIOR_ART.md`), and restricting to
independent rows does not change the kernel. A system $D$ as in the statement
would give polynomial certificates for the complement. $\square$

At the fixed $N = 70{,}000$ the set of terms is finite and Proposition 4 says
nothing. It is recorded as the reason a complete lower-bound calculus with
short derivations is not a target, not as a property of `stdCSS-3`.

**The boundary.**

| Claims | Completeness |
| --- | --- |
| generator claims $\mathsf{gen}_i(r, \sigma, S)$ at a displayed row | complete on chains of single steps over the kernel, `E-GRAFT`, and the five unary Gate 6 moves (`derives_gen_of_displayed`, `ext_derives_gen_of_displayed`) |
| generator claims at a retired identifier | no denotation, so no true claim is missed (the `W13` half) |
| derived properties with no opacity ($n$, $k$, $w$, $\kappa$, well-formedness) | the value is a function of the evaluated state; a derivation exists wherever the instance row does, and the rows missing for the 2026-11-26 and 2026-11-27 admissions are tracked as open work |
| exact sector distance after an unpriced move | not complete (Proposition 3); `unavailable` by design |
| distance lower bounds in general | not complete with short derivations unless $\mathrm{NP} = \mathrm{coNP}$ (Proposition 4) |
| exact distance relative to supplied prices | `open`: no derivation shows that true exact prices make the exact distance derivable across every admitted move |

**What this does not establish.** No distance-preserving path: the
intermediate states of Theorem 1 are check-free, where the distance is at
most 1. No family-internal path for
HGP, lifted, or balanced codes (`TAXONOMY.md`, *Family-internal transition
completeness*).
No statement about bounded-weight codes. No change to any judgment cell, and
no `discharged-through` value for a soundness metatheorem. ∎

## 4.60 Covers of two-block codes (`L-GROUP-ALGEBRA`, logical dimension)

Dated hand derivation, 2026-12-03. It is evidence in the
repository, not a machine-checked proof, and it concerns $k$ only: no
distance statement is derived. It applies to `L-GROUP-ALGEBRA` on finite
abelian groups. No `A-DOUBLE` evaluation appears in it.

**Setting.** Let $G$ be a finite abelian group with $\ell = |G|$, let
$R = \mathbb{F}_2[G]$ be its group algebra, and let $a, b \in R$. The code
$\mathrm{twoblock}_G(a, b)$ has $n = 2\ell$ and
$k = 2(\ell - \mathrm{rank}[L(a) \mid L(b)])$ (§4.34). The column space of
$[L(a) \mid L(b)]$ is the image of the map $R^2 \to R$ that sends $(u, v)$ to
$au + bv$, which is the ideal $(a, b)$ of $R$. So

$$
    k = 2 \dim_{\mathbb{F}_2} R / (a, b). \qquad (1)
$$

A *cover* of $G$ is a surjective homomorphism $\varphi : G' \to G$ of finite
abelian groups, with kernel $K$. It extends linearly to a surjective algebra
homomorphism from $R' = \mathbb{F}_2[G']$ onto $R$, also written $\varphi$.
Write $I_K$ for the ideal of $R'$ generated by the elements $1 + g$ with
$g \in K$. A *lift* of $(a, b)$ is a pair $a', b' \in R'$ with
$\varphi(a') = a$ and $\varphi(b') = b$. For $G = \mathbb{Z}_l \times \mathbb{Z}_m$
with generators $x$ and $y$, a cover $G' = \mathbb{Z}_{N} \times \mathbb{Z}_{M}$
with $l \mid N$ and $m \mid M$, and $\varphi$ the reduction of exponents, the
*same-support lift* writes each term $x^p y^q$ of $a$ or $b$, with
$0 \le p < l$ and $0 \le q < m$, as the same monomial in $R'$. This is the
lift that the challenge's cover screens use.

**Lemma 1.** The kernel of $\varphi : R' \to R$ is $I_K$, and $I_K$ is
generated by the elements $1 + g$ with $g$ in any generating set of $K$.

*Derivation.* $\varphi(1 + g) = 0$ for $g \in K$, so $I_K$ lies in the kernel.
Choose one element $g_h$ of each fiber $\varphi^{-1}(h)$, for $h \in G$. An
element $g$ of that fiber is $g_h c$ with $c \in K$, and
$g + g_h = g_h (1 + c) \in I_K$. So every $u \in R'$ is congruent modulo
$I_K$ to $\sum_{h} \epsilon_h g_h$, where $\epsilon_h \in \mathbb{F}_2$ is
the parity of the number of terms of $u$ in the fiber of $h$, and
$\varphi(u) = \sum_h \epsilon_h h$. If $\varphi(u) = 0$, every $\epsilon_h$
is $0$ and $u \in I_K$. For the second claim, let $J$ be the ideal generated
by the elements $1 + c$ with $c$ in a generating set of $K$. The identities
$1 + c c' = (1 + c) + c (1 + c')$ and $1 + c^{-1} = c^{-1} (1 + c)$ show that
the set of $g \in K$ with $1 + g \in J$ is closed under products and
inverses, so it is $K$, and $J = I_K$. ∎

**Proposition 1.** Let $\varphi : G' \to G$ be a cover with kernel $K$,
$(a', b')$ a lift of $(a, b)$, and $k$ and $k'$ the logical dimensions of
$\mathrm{twoblock}_G(a, b)$ and $\mathrm{twoblock}_{G'}(a', b')$. Then

$$
    k' = k + 2 \dim_{\mathbb{F}_2} \big( (a', b') + I_K \big) / (a', b').
$$

In particular $k' \ge k$, and $k' = k$ exactly when $1 + g \in (a', b')$ for
every $g$ in a generating set of $K$.

*Derivation.* By Lemma 1, $\varphi$ induces an isomorphism $R' / I_K \to R$
that carries the image of $(a', b')$ onto $(a, b)$, so $R / (a, b)$ is
isomorphic to $R' / ((a', b') + I_K)$. By (1) for both codes,
$k' - k = 2 \big( \dim R' / (a', b') - \dim R' / ((a', b') + I_K) \big)$,
which is twice the dimension in the display. That quotient is zero exactly
when $I_K \subseteq (a', b')$, which by Lemma 1 holds exactly when the stated
generators lie in $(a', b')$. ∎

For the free $\mathbb{Z}_2$ cover
$\mathbb{Z}_{2l} \times \mathbb{Z}_m \to \mathbb{Z}_l \times \mathbb{Z}_m$,
$K$ is generated by $x^l$, so $k' = k$ exactly when $1 + x^l$ lies in the
ideal $(a', b')$ of $\mathbb{F}_2[x, y] / (x^{2l} - 1, y^m - 1)$. In $R$
itself $1 + x^l = 0$, so the condition is read in the cover's ring. It holds
for every lift, not only the same-support lift.

**Proposition 2.** Let $l$, $m$, and $s$ be odd,
$G = \mathbb{Z}_l \times \mathbb{Z}_m$, $G' = \mathbb{Z}_{sl} \times \mathbb{Z}_{sm}$,
and $(a', b')$ the same-support lift of $(a, b)$. Let $\overline{\mathbb{F}}$
be an algebraic closure of $\mathbb{F}_2$ and, for odd $N$, let
$\mu_N \subseteq \overline{\mathbb{F}}$ be the group of $N$-th roots of unity,
which has $N$ elements. An element of $R$ is a polynomial in $x$ and $y$ taken
modulo $x^l - 1$ and $y^m - 1$, so it has a well-defined value at each point
of $\mu_l \times \mu_m$. Let $T \subseteq \mu_l \times \mu_m$ be the set of
points where $a$ and $b$ both vanish, let
$T' \subseteq \mu_{sl} \times \mu_{sm}$ be the same set for $a'$ and $b'$,
and let $\Delta Z = T' \setminus T$. Then $k = 2|T|$, $k' = 2|T'|$,
$T \subseteq T'$, and

$$
    k' = k + 2 |\Delta Z|.
$$

*Derivation.* For odd $N$ the polynomial $x^N - 1$ has $N$ distinct roots in
$\overline{\mathbb{F}}$, because its derivative $N x^{N-1} = x^{N-1}$ has no
root in common with it. By the Chinese remainder theorem, evaluation is an
isomorphism of $\overline{\mathbb{F}}$-algebras from
$\overline{\mathbb{F}} \otimes R$ onto the algebra of functions
$\mu_l \times \mu_m \to \overline{\mathbb{F}}$. In that algebra the ideal
generated by two functions is the set of functions that vanish wherever both
do, so the quotient by the ideal generated by $a$ and $b$ has dimension
$|T|$. Base change preserves dimension and commutes with the quotient, so
$\dim_{\mathbb{F}_2} R / (a, b) = |T|$, and $k = 2|T|$ by (1). The same
argument on $G'$ gives $k' = 2|T'|$. A point of $\mu_l \times \mu_m$ lies in
$\mu_{sl} \times \mu_{sm}$, and $a'$ and $b'$ are the same polynomials as $a$
and $b$, so $T \subseteq T'$, and $|T'| = |T| + |\Delta Z|$. ∎

Proposition 2 is the cover dimension law of the qLDPC challenge's spectral
screen, which attributes it to an external paper that was not read for this
section; the derivation above does not depend on it. The equality case
$\Delta Z = \varnothing$ is the *dimension-static* cover.

**Scope.** Proposition 1 has no parity hypothesis. Proposition 2 needs $l$
and $m$ odd: on an even grid $x^l - 1$ has repeated roots, evaluation is not
injective, and the number of distinct common zeros undercounts $k$. For the
base $a = x^3 + y + y^2$, $b = y^3 + x + x^2$ on
$\mathbb{Z}_6 \times \mathbb{Z}_6$, $k = 12$, while $a$ and $b$ vanish
together at the $4$ points of $\mu_3 \times \mu_3$ where both coordinates
are primitive cube roots, and $2 \times 4 = 8$. Neither proposition says
anything about distance, and the distances of a cover depend on the lift.
The cover is the evaluation of the `L-GROUP-ALGEBRA` card on $G'$, not an
evaluation of `A-DOUBLE` on the base: the natural $X$-rows of
$\mathrm{twoblock}_G(a, b)$ are independent exactly when $k = 0$, so by the
comparison in §4.35 the free $\mathbb{Z}_2$ cover of a base with $k \ge 1$
carries rows that the double of its display does not.

*Evidence.* `machine/experiments/group_cover_k.py` compares both propositions
with the matrix-rank $k$ of the consumer's `two_block_code`. On 202 free
$\mathbb{Z}_2$ covers (two bases from the challenge fieldnotes and 200 random
weight-3 bases with $k \ge 1$ on grids up to $8 \times 8$), $k'$ equals the
right side of Proposition 1 in every case, and $k' = k$ exactly when
$1 + x^l \in (a', b')$; $k$ grows in 18 of them, among them the
$[[108, 8, 10]]$ base on $\mathbb{Z}_9 \times \mathbb{Z}_6$, whose cover has
$k' = 12$. On 61 odd covers with $s = 3$ and $k' \ge 1$, $k = 2|T|$,
$k' = 2|T'|$, and
Proposition 2 hold in every case; 12 are dimension-static, among them the
$[[90, 8, 10]]$ base on $\mathbb{Z}_{15} \times \mathbb{Z}_3$, and $k$ grows
in the other 49. `machine/test_group_cover_k.py` runs a reduced sweep and the
even-grid count above. Agreement is evidence, never confirmation.

## 4.61 `E-PEEL` at a qubit whose unit vector lies in the selected row space (`OBL-GATE6-CSS-EXTENSIONS`)

Dated hand derivation, 2026-12-03. This is evidence in the
repository, not a machine-checked proof. The statements are replayed against
the exhaustive oracle on random codes of at most 8 qubits by
`machine/experiments/disentangling_peel.py` and
`machine/test_disentangling_peel.py`, and that agreement is evidence, not
confirmation.

**Setting.** Let $C$ be a well-formed state, $\tau\in\{X,Z\}$ a sector with
opposite sector $\sigma$, and $q\in Q(C)$. Write $S_\tau$ and $S_\sigma$ for
the row spaces of the displayed $\tau$- and $\sigma$-rows, $e_q$ for the unit
vector of $\mathbb{F}_2^{Q}$ at $q$, and, as in §4.28,
$L_\tau(C)=S_\sigma^\perp\setminus S_\tau$ and
$L_\sigma(C)=S_\tau^\perp\setminus S_\sigma$ for the parent's $\tau$- and
$\sigma$-logicals. The avoidance minimum $w_{\mathrm{avoid},\tau}(q)$ and the
exposure price $w_{\mathrm{expose},\sigma}(q)$ are those of §4.28. The premise
of this section is

$$
    e_q\in S_\tau. \tag{U}
$$

It reads the display alone: (U) holds exactly when appending $e_q$ to the
displayed $\tau$-rows leaves their rank unchanged, which elimination over
$\mathbb{F}_2$ decides (`peel_unit_in_span`, `machine/intervals.py`). No
distance and no supplied input enters it.

**Lemma 1.** *Under (U), every vector of $S_\tau^\perp$ has $q$-coordinate
$0$. In particular no displayed $\sigma$-row and no parent $\sigma$-logical
contains $q$, and $w_{\mathrm{expose},\sigma}(q)=+\infty$.*

*Proof.* By (U), $S_\tau^\perp\subseteq e_q^\perp=\{v : v_q=0\}$. The
displayed $\sigma$-rows lie in $S_\tau^\perp$ by I1, and
$L_\sigma(C)\subseteq S_\tau^\perp$ by definition. The exposure price is a
minimum over the parent $\sigma$-logicals $u$ with $u_q=1$, which form the
empty set. $\square$

**Lemma 2.** *Under (U) and $k(C)\ge 1$,
$w_{\mathrm{avoid},\tau}(q)=d_\tau(C)$.*

*Proof.* The avoidance minimum is a minimum over a subset of $L_\tau(C)$, so
it is at least $d_\tau(C)$. Let $v\in L_\tau(C)$ have $v_q=1$. Lemma 1 puts
every $\sigma$-row at $q$-coordinate $0$, so $e_q\in S_\sigma^\perp$ and
$v+e_q\in S_\sigma^\perp$. Since $v\notin S_\tau$ and $e_q\in S_\tau$,
$v+e_q\notin S_\tau$. Hence $v+e_q$ is a $\tau$-logical avoiding $q$ of
weight $|v|-1$. A minimum-weight $\tau$-logical therefore avoids $q$, and the
avoidance minimum equals $d_\tau(C)$. $\square$

**Theorem 1.** *Let $\mathrm{E\text{-}PEEL}(q,\tau,r)$ be applicable at $C$,
with result $C'$. Under (U), $k(C')=k(C)$, $d_\tau(C')=d_\tau(C)$,
$d_\sigma(C')=d_\sigma(C)$, and $d(C')=d(C)$.*

*Proof.* $k(C')=k(C)$ is §4.28. When $k(C)=0$, both states have no logicals
and every distance is $+\infty$ on both sides. Otherwise §4.28 gives
$d_\tau(C')=w_{\mathrm{avoid},\tau}(q)$ and
$d_\sigma(C')=\min(d_\sigma(C),w_{\mathrm{expose},\sigma}(q))$, which
Lemma 2 and Lemma 1 turn into $d_\tau(C)$ and $d_\sigma(C)$. The full
distance is the minimum of the two sector distances. $\square$

The peeled row $r$ need not be $e_q$ itself. On $Q=\{0,1,2,3\}$ with $X$
rows $\{0,1,2\}$ and $\{1,2\}$ and $Z$ row $\{1,2,3\}$, the vector $e_0$ is
the sum of the two $X$ rows, only $\{0,1,2\}$ contains $0$, and the peel at
$0$ in sector $X$ keeps $(d_X,d_Z)=(2,1)$. Without (U) the theorem fails:
§4.28's witness has $e_2\notin S_Z$ and its peel moves $(d_X,d_Z)$ from
$(2,1)$ to $(1,2)$.

**The cell.** By Theorem 1 the transformer carries every interval unchanged:
the two sector intervals and the full-distance interval of the parent are
the child's, and child-valid witnesses may tighten the upper endpoints as for
every move. It is sound because each parent interval contains the parent's
exact value, which Theorem 1 equates with the child's, and it is monotone
because it is the identity on intervals. Against the unpriced §4.28 carry it
keeps the selected sector's upper endpoint and the opposite sector's lower
endpoint, which that carry resets and lowers by one. A supplied `peel_price`
is refused under (U): the cell needs no price, and a finite exposure price
contradicts Lemma 1. Without the parent state the consumer cannot read (U)
and applies the §4.28 rule, which is sound and weaker.

**Corollary 1.** *Let (U) hold, let $R_1,\dots,R_m$ be the displayed
$\tau$-rows in the order the `P-REBASE` card fixes, and let $c\in
\mathbb{F}_2^m$ satisfy $\sum_j c_jR_j=e_q$. There is $j_0$ with $c_{j_0}=1$
and $q\in R_{j_0}$. Let $M\in\mathrm{GL}(m,2)$ have row $j_0$ equal to $c$,
row $i$ equal to $e_i+c$ for every other $i$ with $q\in R_i$, and row $i$
equal to $e_i$ otherwise. Then $\mathrm{rebase}_{\tau;M}$ followed by
$\mathrm{E\text{-}PEEL}$ at $q$ of the rebased row $e_q$ preserves $k$, both
sector distances, and the full distance, and every surviving row's support
is a subset of the support of a parent row.*

*Proof.* The $q$-coordinate of $\sum_j c_jR_j$ is $1$, so some $j$ with
$c_j=1$ has $q\in R_j$. Replacing row $j_0$ of the identity by $c$ is
invertible because $c_{j_0}=1$, and adding the new row $j_0$ to row $i$ is
invertible, so $M\in\mathrm{GL}(m,2)$. The rebased rows are $e_q$, $R_i+e_q$
for the other rows through $q$, and the rows avoiding $q$; only $e_q$
contains $q$, so the peel's unique-touch premise holds, and its zero-check
guard cannot bind (§4.28). `P-REBASE` leaves $S_\tau$ unchanged (§4.26), so
(U) holds after it, and Theorem 1 applies to the peel. Its interval
transformer is the identity (§4.26), so the composite carries every interval
unchanged. The surviving $\tau$-rows are $R_i+e_q=R_i\setminus\{q\}$ and
the rows avoiding $q$, and the $\sigma$-rows are unchanged by Lemma 1.
$\square$

In particular no row gains weight, and no row's diameter rises in the
restricted layout (`JUDGMENT_LAYER.md` §2d). This is the $|S|=1$ case of the
challenge's disentangling move (recorded in the `qldpc-challenge` board repository):
its step "add $S$ into every other row meeting $a$" is the rebase
$R_i\mapsto R_i+e_q$, and its CNOT fan-out from $a$ to $T\setminus\{a\}$ is
over the empty set.

**`E-GRAFT` does not apply.** Under (U) no displayed $\sigma$-row contains
$q$ (Lemma 1), and the `E-GRAFT` card (§2) requires the grafted qubit to
belong to at least one opposite-sector row. Every instance of (U) is outside
the graft's domain, so the cell is not a record under `E-GRAFT`.

**Proposition 1.** *Let $S=e_a+e_b\in S_\tau$ with $a\ne b$ and $e_a\notin
S_\tau$. Consider the move that rebases so that $S$ is displayed and every
other $\tau$-row $R$ through $a$ becomes $R+S$, applies the column map of the
CNOT fan-out from $a$ to $b$ (`C-COLUMN-CNOT`, §4.42), under which $S$
becomes $e_a$ and every $\sigma$-row containing $b$ toggles $a$, and peels
the row $e_a$ at $a$. The move preserves $k$, and every surviving row's
weight is at most the weight of the parent row it comes from.*

*Proof.* A row $R$ through $a$ becomes $R+S$, which drops $a$ and toggles
$b$, so its weight changes by $-2$ or $0$. The $\tau$-rows avoiding $a$ are
left alone by the rebase and by the fan-out, which changes a $\tau$-row only
at $b$ and only when the row contains $a$. A $\sigma$-row meets $S$ evenly by
I1, so it contains both $a$ and $b$ or neither, and the fan-out removes $a$
from it or leaves it alone. After the fan-out $e_a$ is displayed, so the
peel is under (U): it removes the row $e_a$, shortens no $\sigma$-row
(Lemma 1), and keeps $k$ (§4.28). `P-REBASE` and `C-COLUMN-CNOT` keep $k$
(§4.26, §4.42). $\square$

Proposition 1 concerns weights only. The final peel is priced exactly by
Theorem 1, so any distance change of the move is the fan-out's, which the
`C-COLUMN-CNOT` window of `JUDGMENT_LAYER.md` §2k bounds without fixing. The
distance is not preserved: on $Q=\{0,\dots,4\}$ with $X$ rows
$\{0,2,3,4\}$, $\{0,1,2,4\}$, and $\{1,4\}$ and $Z$ row $\{0,1,2,3,4\}$, the
move with $S=\{0,2\}$ lowers $d$ from $2$ to $1$. In the 222 random instances
the script draws with its default seed (at most 8 qubits), the distance fell
twice and never rose. That it cannot rise
is not claimed. For $|S|\ge3$ the rebased rows can gain weight, and nothing
is claimed.

**Cross-check against the challenge's $[[944,105,4]]$.** At
`../qldpc-challenge` commit `d099b6e37e36a37cdf9566276ac5c45700a7f37a`, no
qubit of `codes/957-105-4.json` or of `codes/944-105-4.json` satisfies (U)
in either sector (`ChallengeInstanceTests`, run when `QLDPC_CHALLENGE_DIR`
names a checkout). The reduction's endpoints are therefore outside this
section. The note does not record the intermediate states of its 13 moves,
so whether any of them had $|S|=1$ is unknown. Its distance $4$ is the
note's random-search reading, not a consequence of Theorem 1. Each move ends
in a peel that Theorem 1 prices exactly, and the distance change of a move
with $|S|\ge2$ is its fan-out's.

**What this does not establish.** No distance statement for $|S|\ge2$, no
exact price for `C-COLUMN-CNOT`, and no change to the unpriced §4.28 carry
when (U) fails. ∎

## Disposition (2026-11-10)

The following were accepted for work in v0.2 and are not discharged by this
disposition:

- **Re-exposure hardness in constrained splits**: landed
 2026-11-11 as §4.33 and `OBL-GLUE-RE-EXPOSURE`: under the
 admitted `E-GLUE` no class is re-exposed, so the quantity is $+\infty$
 there and the polynomiality question does not arise; the NP-hardness
 boundary stays recorded against shared-interface splits, which the
 calculus does not admit.
- **Distance-increasing constructor admission**: `L-HGP`,
 `L-LIFTED`, `L-BALANCED`, `L-GROUP-ALGEBRA`, `L-TANNER`, `L-TILE`,
 `A-CONCAT`, `A-PRODUCT`, `A-DOUBLE` as typed constructors with explicit
 distance hypotheses; typed signatures already recorded in
 `CONSTRUCTOR_SIGNATURES.md`. Partially landed 2026-11-11: `L-HGP`, `L-LIFTED`, `L-GROUP-ALGEBRA`, and `A-CONCAT` have
 expression productions (`TERM_LANGUAGE.md` §2), §2 cards, and the §4.34
 derivation, at `transition-defined`. Landed in full 2026-11-11: `L-BALANCED`, `L-TANNER`, `L-TILE`, `A-PRODUCT`, and `A-DOUBLE` have
 productions, §2 cards, and the §4.35 derivation, at `transition-defined`.
- **Gluing promotion**: promote `E-GLUE` from conditional
 lower-bound connector to a licensed connected-code composition with
 seam-certificate equality, once the logical-witness prerequisite lands.
- **Sector-swap exploitation**: consumer support for
 `E-LOCAL-HADAMARD` (`T=Q`) targeting, plus a derived cell if needed.

## 4.62 `A-QUOTIENT`, self-zipping coequalizer instance (`OBL-WELL-FORMEDNESS-PRESERVATION`, `OBL-JUDGMENT-SOUNDNESS`)

Dated hand derivation, 2026-12-03. This is evidence, not a proof.

**Setting.** $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ is a well-formed CSS
state and $\mathsf{pairs} = [(q_1, q_2), \dots] \subseteq Q \times Q$ represents
parallel maps $f, g : I \to Q$. Let $\sim$ be the smallest equivalence relation on
$Q$ generated by $q_1 \sim q_2$ for $(q_1, q_2) \in \mathsf{pairs}$, with classes
$Q/\!\sim$ ordered by least element and relabeled $0, \dots, n' - 1$.

**Well-formedness.** Under the explicit applicability premise $\pi_* X \perp \pi_* Z$,
the output is the retained independent display of commuting projected rows on
$Q' = \{0, \dots, n' - 1\}$ with canonically minted identifiers from empty `used`.
I1–I5 hold by the §4.34 argument for retained displays, mechanized as
`evalExpr_coequalize_wf` (`ConstructorAssembly.lean`) via `wf_constructedState`.

**Determinism.** `evalExpr_unique`. Like `quotient(e; α)` and `A-PUSHOUT`, the
retained display depends on parent display order, while its row spaces, $n'$, and
$k'$ are invariant.

**$n$ (exact).** $n' = |Q/\!\sim|$, the number of equivalence classes
(`evalExpr_coequalize_n` in Lean).

**$k$ (exact rank bookkeeping).** $k' = n' - \mathrm{rank}\,\pi_* X -
\mathrm{rank}\,\pi_* Z$, computed on the retained display.

**$w$ (non-increase), Tanner components, $r$.** Each projected support satisfies
$|\mathsf{supp}\,\pi_* r| \le |\mathsf{supp}\,r|$ because each qubit in $\mathsf{supp}(r)$
maps to at most one class, so $w' \le w$ carries and $w'$ is recomputed exactly.
Tanner components are recomputed on the display; $r$ requires a supplied honest
layout on $Q'$ (`JUDGMENT_LAYER.md` §2d.3).

**Distances.** No automatic distance cell is admitted. Like `quotient(e; α)`
(§4.58), the constructed ledger starts at $[0, +\infty)$ and rises only through
a sourced lower bound or a validated witness (`JUDGMENT_LAYER.md` §2g). The
1-complex homological separation bound $d(Q) \ge \min(d_A, \Delta(f, g))$
(`TAXONOMY.md` §2.15) stays a candidate with no conditional cell admitted here. ∎

## 5. What the semantics deliberately does not do

- **It does not compute distance.** The transition relation has no exact-distance
 search. Unpriced exact post-deletion values are **`unavailable`**; exact
 post-addition values remain `open` except for the conditional strict
 improvement cell. See [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md).
- **It does not exhibit a residual.** An inapplicable command has no derivation;
 the semantics is big-step, so nothing says *where* a sequence got stuck.
- **It does not read `steps`.** No premise and no judgment consults provenance.
- **It does not quotient by presentation.** `P-RELABEL` is a command (admitted
 2026-11-27, §4.56), and its commutation with the other commands is a law to be
 *proved* (`OBL-PRESENTATION-CONJUGATION`), not a built-in equality.

## 6. What this document does not claim

**It does not claim the semantics is mechanized.** The hand derivations in §4
are evidence in this repository, not kernel-checked results. A Lean development
exists under `lean/`; what it covers and the trust basis it rests on are
recorded once, at [`../lean/README.md`](../lean/README.md), with
per-obligation progress under each obligation's *Intended mechanization
status* in `spec/OBLIGATIONS.md`. What is mechanized there does not verify
these hand derivations in full, and the transcription is subordinate to this
document: where the two disagree, this document wins and the transcription is
fixed.

Nor does it claim machine-checked soundness. The soundness metatheorem is
`OBL-JUDGMENT-SOUNDNESS`: its evidence status is `proved` (hand derivation §4.11,
2026-10-20); its Lean forms `judgment_soundness` / `judgment_soundness_of_term`
(`lean/CodeCalculus/TermSoundness.lean`, over the `Nat`-valued sentinel
reading) and `ext_judgment_soundness` (`lean/CodeCalculus/ExpandedSoundness.lean`, over `ExtNat`) are stated for a well-formed evaluation chain, with
the `k` cells discharged via `ranksFit_of_wf` and the distance cells taking
`MeasureMonotone` (discharged for the exact sector distance in
`judgment_soundness_exact` / `extMeasureLaws_exact`); and promoted
remains a review disposition. The obligations themselves
are tracked in [`OBLIGATIONS.md`](OBLIGATIONS.md); it is their ledger, and this
section does not restate it.
