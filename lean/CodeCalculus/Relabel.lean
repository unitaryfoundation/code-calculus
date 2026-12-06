import CodeCalculus.ExpandedSoundness

/-!
# `P-RELABEL`, `E-DECOUPLE`, and `A-QUOTIENT`

The three admissions of 2026-11-27 (`spec/OPERATIONAL_SEMANTICS.md` §4.56,
§4.57, §4.58).

* **`P-RELABEL`.** Well-formedness preservation is `wf_relabelState`
  (`GraftWellFormedness.lean`). This module proves the structural carries of
  `used` and of the identifiers, and clauses of the presentation-conjugation
  law of `OBL-PRESENTATION-CONJUGATION` as statements about commands.
  Deletion: `delete_r ; relabel_σ` and `relabel_σ ; delete_r` have the same
  evaluations on a well-formed state (`relabel_delete_comm`), which rests on
  the two-way simulation `eval_delete_relabel` / `eval_delete_of_relabel`.
  Skip and sequence: `relabelConj_skip` and `relabelConj_seq`, over the
  predicate `RelabelConj` for commands that keep the namespace, so no
  restriction of `σ` enters these clauses. The other clauses of §4.25/§4.56
  (addition, graft, split, permutation) are hand derivations and are not
  mechanized here; the graft clause needs `σ` restricted to the child's
  namespace. The `n` and `k` carries (`eval_relabel_n`, `eval_relabel_k`) are
  in `ExpandedSoundness.lean`.
* **`E-DECOUPLE`.** The exact cells `n' = n + |Δ|` and `k' = k`
  (`eval_decouple_n`, `eval_decouple_k`, in `ExpandedSoundness.lean`) come
  from the factorization `extend(Δ; ancillas) ; cnotSwap(U_γ)`. This module
  holds no `E-DECOUPLE` theorem. The distance window of §4.57 is the
  `C-COLUMN-CNOT` window of §4.42 and is hand-derived only.
* **`A-QUOTIENT`.** Well-formedness is `evalExpr_quotient_wf`
  (`ConstructorAssembly.lean`); `n` and `k` are `evalExpr_quotient_n` and
  `evalExpr_quotient_k_gen` (`ExpandedSoundness.lean`). This module records a
  worked instance.
-/

namespace CodeCalculus

/-! ## `P-RELABEL` -/

theorem relabelState_used (s : CodeState) (σ : List (Nat × Nat)) :
    (relabelState s σ).used = s.used := rfl

/-- Identifiers are untouched: the transported display has the parent's
    identifier list, in order. -/
theorem relabelState_ids (s : CodeState) (σ : List (Nat × Nat)) :
    (relabelState s σ).rows.map Row.id = s.rows.map Row.id := by
  show (s.rows.map (relabelRow σ)).map Row.id = s.rows.map Row.id
  rw [List.map_map]
  rfl

/-- Deletion commutes with the relabeling on states. -/
theorem relabelState_deleteState (s : CodeState) (σ : List (Nat × Nat)) (r : Nat) :
    relabelState (deleteState s r) σ = deleteState (relabelState s σ) r := by
  show CodeState.mk (s.Q.map (relabelLabel σ))
      ((s.rows.filter (fun row => row.id ≠ r)).map (relabelRow σ)) s.used =
    CodeState.mk (s.Q.map (relabelLabel σ))
      ((s.rows.map (relabelRow σ)).filter (fun row => row.id ≠ r)) s.used
  rw [List.filter_map]
  rfl

/-- Displayedness is identifier-stable under the relabeling. -/
theorem displayed_relabel (s : CodeState) (σ : List (Nat × Nat)) (r : Nat) :
    DisplayedGenerator r (relabelState s σ) ↔ DisplayedGenerator r s := by
  constructor
  · intro h
    obtain ⟨row, hrow, hid⟩ := h
    obtain ⟨a, ha, hra⟩ := List.mem_map.mp hrow
    refine ⟨a, ha, ?_⟩
    rw [← hra] at hid
    exact hid
  · intro h
    obtain ⟨row, hrow, hid⟩ := h
    exact ⟨relabelRow σ row, List.mem_map.mpr ⟨row, hrow, rfl⟩, hid⟩

/-- Independence of a displayed generator is invariant under the relabeling
    (span membership is read on identical row vectors, `rowVector_relabel`). -/
theorem independent_relabel {s : CodeState} {σ : List (Nat × Nat)}
    (hwf : EncodingWellFormed s) (hok : relabel_ok s σ) {row : Row} (hrow : row ∈ s.rows) :
    IndependentGenerator row.id (relabelState s σ) ↔ IndependentGenerator row.id s := by
  have hsub := wf_support_sub hwf
  have hids : (s.rows.map Row.id).Nodup := hwf.2.1
  have hids' : ((relabelState s σ).rows.map Row.id).Nodup := by
    rw [relabelState_ids]
    exact hids
  have hrow' : relabelRow σ row ∈ (relabelState s σ).rows := List.mem_map.mpr ⟨row, hrow, rfl⟩
  have hfilter : (s.rows.map (relabelRow σ)).filter (fun r' =>
        r'.sector = (relabelRow σ row).sector ∧ r'.id ≠ (relabelRow σ row).id) =
      (s.rows.filter (fun r' => r'.sector = row.sector ∧ r'.id ≠ row.id)).map (relabelRow σ) := by
    rw [List.filter_map]
    rfl
  refine (independentGenerator_iff (relabelState s σ) hids' (relabelRow σ row) hrow').trans ?_
  refine Iff.trans ?_ (independentGenerator_iff s hids row hrow).symm
  show (¬ inSpanRows (s.Q.map (relabelLabel σ))
      ((s.rows.map (relabelRow σ)).filter (fun r' =>
        r'.sector = (relabelRow σ row).sector ∧ r'.id ≠ (relabelRow σ row).id))
      (rowVector (s.Q.map (relabelLabel σ)) (relabelRow σ row))) ↔ _
  rw [hfilter, rowVector_relabel hok (hsub row hrow),
    inSpanRows_relabel hok (fun r hr => hsub r (List.mem_filter.mp hr).1)]

/-- `OBL-PRESENTATION-CONJUGATION`, deletion clause, forward: a deletion of
    `S` is a deletion of `σ S` with the same identifier and the transported
    output. -/
theorem eval_delete_relabel {s t : CodeState} {σ : List (Nat × Nat)} {r : Nat}
    (hwf : EncodingWellFormed s) (hok : relabel_ok s σ)
    (h : Eval (Command.delete r) s t) :
    Eval (Command.delete r) (relabelState s σ) (relabelState t σ) := by
  cases h with
  | delete hgen hind hs' =>
      subst hs'
      obtain ⟨row, hrow, hid⟩ := hgen
      subst hid
      exact Eval.delete ((displayed_relabel s σ row.id).mpr ⟨row, hrow, rfl⟩)
        ((independent_relabel hwf hok hrow).mpr hind) (relabelState_deleteState s σ row.id)

/-- Deletion clause, backward: every deletion of `σ S` is the transport of a
    deletion of `S`. -/
theorem eval_delete_of_relabel {s t' : CodeState} {σ : List (Nat × Nat)} {r : Nat}
    (hwf : EncodingWellFormed s) (hok : relabel_ok s σ)
    (h : Eval (Command.delete r) (relabelState s σ) t') :
    ∃ t, Eval (Command.delete r) s t ∧ t' = relabelState t σ := by
  cases h with
  | delete hgen hind hs' =>
      obtain ⟨row, hrow, hid⟩ := (displayed_relabel s σ r).mp hgen
      subst hid
      refine ⟨deleteState s row.id,
        Eval.delete ⟨row, hrow, rfl⟩ ((independent_relabel hwf hok hrow).mp hind) rfl, ?_⟩
      rw [hs', relabelState_deleteState]

/-- The conjugation law as a statement about commands (§4.56): on a
    well-formed state, `delete_r ; relabel_σ` and `relabel_σ ; delete_r` have
    the same evaluations. -/
theorem relabel_delete_comm {s t : CodeState} {σ : List (Nat × Nat)} {r : Nat}
    (hwf : EncodingWellFormed s) :
    Eval (Command.seq (Command.delete r) (Command.relabel σ)) s t ↔
      Eval (Command.seq (Command.relabel σ) (Command.delete r)) s t := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1 with
        | delete hgen hind hs1 =>
            subst hs1
            cases h2 with
            | relabel hok hs2 =>
                subst hs2
                have hok0 : relabel_ok s σ := hok
                exact Eval.seq (Eval.relabel hok0 rfl)
                  (eval_delete_relabel hwf hok0 (Eval.delete hgen hind rfl))
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1 with
        | relabel hok hs1 =>
            subst hs1
            obtain ⟨t0, h0, ht⟩ := eval_delete_of_relabel hwf hok h2
            subst ht
            cases h0 with
            | delete hgen hind hs0 =>
                subst hs0
                have hok0 : relabel_ok (deleteState s r) σ := hok
                exact Eval.seq (Eval.delete hgen hind rfl) (Eval.relabel hok0 rfl)

/-- The conjugation law for a command `m` and its transported command `m'`
    (§4.56), for a command that keeps the namespace: on a well-formed state,
    `m ; relabel_σ` and `relabel_σ ; m'` have the same evaluations. -/
def RelabelConj (σ : List (Nat × Nat)) (m m' : Command) : Prop :=
  ∀ s t, EncodingWellFormed s →
    (Eval (Command.seq m (Command.relabel σ)) s t ↔
      Eval (Command.seq (Command.relabel σ) m') s t)

/-- The `C-DELETE-CHECK` clause: identifiers are stable, so the transported
    command is the same deletion. -/
theorem relabelConj_delete (σ : List (Nat × Nat)) (r : Nat) :
    RelabelConj σ (Command.delete r) (Command.delete r) :=
  fun _ _ hwf => relabel_delete_comm hwf

/-- The `C-SKIP` clause. -/
theorem relabelConj_skip (σ : List (Nat × Nat)) :
    RelabelConj σ Command.skip Command.skip := by
  intro s t _
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1 with
        | skip => exact Eval.seq h2 (Eval.skip _)
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h2 with
        | skip => exact Eval.seq (Eval.skip _) h1

/-- The `C-SEQUENCE` clause: the law for two commands gives the law for their
    sequence, with the transported command the sequence of the transported
    parts. -/
theorem relabelConj_seq {σ : List (Nat × Nat)} {m1 m1' m2 m2' : Command}
    (h1 : RelabelConj σ m1 m1') (h2 : RelabelConj σ m2 m2') :
    RelabelConj σ (Command.seq m1 m2) (Command.seq m1' m2') := by
  intro s t hwf
  constructor
  · intro h
    cases h with
    | seq h12 hr =>
        cases h12 with
        | seq ha hb =>
            have hwfa := wf_of_eval_all ha hwf
            have h2' := (h2 _ t hwfa).mp (Eval.seq hb hr)
            cases h2' with
            | seq hr2 hb' =>
                have h1' := (h1 s _ hwf).mp (Eval.seq ha hr2)
                cases h1' with
                | seq hr1 ha' => exact Eval.seq hr1 (Eval.seq ha' hb')
  · intro h
    cases h with
    | seq hr h12 =>
        cases h12 with
        | seq ha' hb' =>
            have h1b := (h1 s _ hwf).mpr (Eval.seq hr ha')
            cases h1b with
            | seq ha hr2 =>
                have hwfa := wf_of_eval_all ha hwf
                have h2b := (h2 _ t hwfa).mpr (Eval.seq hr2 hb')
                cases h2b with
                | seq hb hr3 => exact Eval.seq (Eval.seq ha hb) hr3

/-- A worked instance: the transport of a two-row state along `0 ↦ 5, 1 ↦ 3`. -/
def relabelExampleState : CodeState :=
  { Q := [0, 1], rows := [⟨0, Sector.X, [0, 1]⟩, ⟨1, Sector.Z, [0, 1]⟩], used := [0, 1] }

theorem relabelExample_state :
    relabelState relabelExampleState [(0, 5), (1, 3)] =
      { Q := [5, 3], rows := [⟨0, Sector.X, [3, 5]⟩, ⟨1, Sector.Z, [3, 5]⟩], used := [0, 1] } := by
  decide

theorem relabelExample_eval :
    Eval (Command.relabel [(0, 5), (1, 3)]) relabelExampleState
      (relabelState relabelExampleState [(0, 5), (1, 3)]) :=
  Eval.relabel ⟨by decide, by decide, fun q => by
    show q ∈ [0, 1] ↔ q ∈ [0, 1]
    exact Iff.rfl⟩ rfl

/-- Inapplicability: a relabeling whose sources miss a qubit has no
    derivation. -/
theorem not_eval_relabel_short_domain (t : CodeState) :
    ¬ Eval (Command.relabel [(0, 5)]) relabelExampleState t := by
  intro h
  cases h with
  | relabel hok _ =>
      have h1 : (1 : Nat) ∈ ([(0, 5)] : List (Nat × Nat)).map Prod.fst :=
        (hok.2.2 1).mpr (by decide)
      exact absurd h1 (by decide)

/-! ## `A-QUOTIENT` -/

/-- Two disjoint weight-2 `X` checks swapped by a free `Z₂` action. -/
def quotientExampleState : CodeState :=
  { Q := [0, 1, 2, 3], rows := [⟨0, Sector.X, [0, 1]⟩, ⟨1, Sector.X, [2, 3]⟩], used := [0, 1] }

/-- The action `{id, (0 2)(1 3)}`. -/
def quotientExampleAction : List (List (Nat × Nat)) :=
  [[(0, 0), (1, 1), (2, 2), (3, 3)], [(0, 2), (1, 3), (2, 0), (3, 1)]]

/-- The quotient is a two-qubit state with the one `X` check `{0, 1}`: both
    parent rows project to it and the second is dropped as dependent. -/
theorem quotientExample_state :
    quotientState quotientExampleState quotientExampleAction =
      { Q := [0, 1], rows := [⟨0, Sector.X, [0, 1]⟩], used := [0] } := by
  decide

theorem quotientExample_eval :
    EvalExpr (StateExpr.quotient (StateExpr.base quotientExampleState) quotientExampleAction)
      (quotientState quotientExampleState quotientExampleAction) :=
  EvalExpr.quotient ((wellFormedBool_iff _).mp (by decide)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (EvalExpr.base _)

/-- A non-free action (a transposition fixing qubits `2` and `3`) has no
    derivation. -/
theorem not_evalExpr_quotient_not_free (t : CodeState) :
    ¬ EvalExpr (StateExpr.quotient (StateExpr.base quotientExampleState)
      [[(0, 0), (1, 1), (2, 2), (3, 3)], [(0, 1), (1, 0), (2, 2), (3, 3)]]) t := by
  intro h
  cases h with
  | quotient _ _ hfree _ _ _ he0 =>
      cases he0
      exact absurd hfree (by decide)

end CodeCalculus
