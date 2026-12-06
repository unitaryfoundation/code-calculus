import CodeCalculus.Gate6Soundness

namespace CodeCalculus

/-!
# The `E-EXTEND` distance-loss conditional cell

The Lean counterpart of `OBL-EXTEND-DISTANCE-LOSS`
(`spec/OPERATIONAL_SEMANTICS.md` §4.30, *Distance-loss cell*;
`spec/JUDGMENT_LAYER.md` §2a), in the shape of the per-cell theorems of
`Gate6Soundness.lean`.

For `E-EXTEND` with `Δ ≠ ∅` and a supplied loss `ℓ_τ`, read as
`d'_τ ≥ d_τ - ℓ_τ`, the child lower endpoint of sector `τ` is
`max(0, L_τ - ℓ_τ)`, where `L_τ` is the parent's carried lower endpoint.
Upper endpoints are left at `+∞`, as for the unpriced reset, and the lower
endpoint of the full distance is the minimum of the two sector lower
endpoints.

`extend_loss_transformer_sound` is conditional on the supplied relation. It
does not prove the relation, and nothing here computes a loss. The consumer
refuses a loss for a sector whose parent lower endpoint is `+∞`. The
transformer below returns the reset endpoint `0` in that case, which is
sound and coarser.
-/

/-- `d - ℓ` on `Option Nat`, with `none` (`+∞`) fixed. -/
def subOpt : Option Nat → Nat → Option Nat
  | none, _ => none
  | some d, l => some (d - l)

/-- The child lower endpoint of one sector: `L - ℓ` (truncated at `0`) when
    the parent endpoint is finite and a loss is supplied, and the reset `0`
    otherwise. -/
def lossLower : Option Nat → Option Nat → Option Nat
  | some l, some loss => some (l - loss)
  | _, _ => some 0

/-- §4.30's distance-loss transformer. -/
def extendLossLedger (L : DistanceLedger) (lossX lossZ : Option Nat) : DistanceLedger :=
  { full := Interval.mk (minOpt (lossLower L.x.lower lossX) (lossLower L.z.lower lossZ)) none
  , x := Interval.mk (lossLower L.x.lower lossX) none
  , z := Interval.mk (lossLower L.z.lower lossZ) none }

theorem lossLower_sound {lower d d' : Option Nat} {loss : Option Nat}
    (hlow : leOpt lower d)
    (hloss : ∀ l, loss = some l → leOpt (subOpt d l) d') :
    leOpt (lossLower lower loss) d' := by
  cases lower with
  | none => exact some_zero_leOpt _
  | some a =>
      cases loss with
      | none => exact some_zero_leOpt _
      | some l =>
          have h := hloss l rfl
          cases d with
          | none =>
              cases d' with
              | none => trivial
              | some e => exact absurd h (by simp [subOpt, leOpt])
          | some dd =>
              cases d' with
              | none => trivial
              | some e =>
                  have h1 : a ≤ dd := hlow
                  have h2 : dd - l ≤ e := h
                  show a - l ≤ e
                  omega

/-- The distance-loss transformer is sound under the supplied relation
    `d'_τ ≥ d_τ - ℓ_τ` for each priced sector. -/
theorem extend_loss_transformer_sound (δ : CodeState → ExactDist) {s s' : CodeState}
    (hmin : (δ s').full = minOpt (δ s').x (δ s').z)
    (lossX lossZ : Option Nat)
    (hX : ∀ l, lossX = some l → leOpt (subOpt (δ s).x l) (δ s').x)
    (hZ : ∀ l, lossZ = some l → leOpt (subOpt (δ s).z l) (δ s').z)
    (L : DistanceLedger) (hL : LedgerSound (δ s) L) :
    LedgerSound (δ s') (extendLossLedger L lossX lossZ) := by
  have hx := lossLower_sound hL.2.1.1 hX
  have hz := lossLower_sound hL.2.2.1 hZ
  refine ⟨⟨?_, leOpt_none _⟩, ⟨hx, leOpt_none _⟩, ⟨hz, leOpt_none _⟩⟩
  show leOpt (minOpt (lossLower L.x.lower lossX) (lossLower L.z.lower lossZ)) (δ s').full
  rw [hmin]
  exact minOpt_monotone hx hz

/-- With no loss supplied the transformer is the reset. -/
theorem extendLossLedger_none (L : DistanceLedger) :
    extendLossLedger L none none = resetLedger := by
  cases hx : L.x.lower <;> cases hz : L.z.lower <;>
    simp [extendLossLedger, lossLower, resetLedger, minOpt, hx, hz]

end CodeCalculus
