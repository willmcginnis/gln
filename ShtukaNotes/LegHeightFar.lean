import GaussianModel.AllRanks.Heights.FarHeight.Flow
import GaussianModel.AllRanks.Heights.FarHeight.SmallDirections
import ShtukaNotes.LegHeightNoGo

/-!
Notes file of this folder (ShtukaNotes), added 2027-01-01. Compiled at gln 9924a353 (Lean 4.34.1); the axiom
reports list only `propext`, `Classical.choice`, `Quot.sound`. Posted in upstream issue 288.
-/

/-! The library's far heights give a height on `Sht` that is not invariant and restricts along the legs:
zero along the first leg, `ht / c` along the second, for a constant `c ≥ 1`. -/

namespace LegHeightFar
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]

/-- For a far height of constant excess `c`, the second-leg image of a bounded member of the leg field is
bounded, of height `ht Z / c`. -/
theorem ht_emb_leg₂ (H : FarHeight (matrices L) n) {c : ℝ} (e : ∀ k, H.excess k = c) {Z : L.Sub ι} (z : legField L n Z)
    (b : Bdl Z) : Bdl (H.emb (Sht.leg₂ L n Z)) ∧ ht (H.emb (Sht.leg₂ L n Z)) = ht Z / c := by
  have cpos : 0 < c := e 0 ▸ H.excess_pos 0
  have up : Bdl (H.emb (Sht.leg₂ L n Z)) ∧ ht (H.emb (Sht.leg₂ L n Z)) ≤ ht Z / c :=
    hasSize_zero.1 ((H.hasSize_leg₂ z e).2 (hasSize_zero.2 ⟨b, by rw [mul_div_cancel₀ _ cpos.ne']⟩))
  have down : ht Z ≤ c * ht (H.emb (Sht.leg₂ L n Z)) :=
    (hasSize_zero.1 ((H.hasSize_leg₂ z e).1 (hasSize_zero.2 ⟨up.1, le_rfl⟩))).2
  exact ⟨up.1, le_antisymm up.2 ((div_le_iff₀' cpos).2 down)⟩

/-- There is an embedding of `Sht` into an object with a `World` structure, and a constant `c ≥ 1`, such that
first-leg images of leg-field members have height zero and second-leg images of bounded ones have height `ht Z / c`. -/
theorem exists_far_height (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n] :
    ∃ (H : FarHeight (matrices L) n) (c : ℝ), 1 ≤ c ∧ ∀ Z : L.Sub Unit, legField L n Z →
      Neutral (H.emb (Sht.leg₁ L n Z)) ∧ (Bdl Z → Bdl (H.emb (Sht.leg₂ L n Z)) ∧ ht (H.emb (Sht.leg₂ L n Z)) = ht Z / c) := by
  obtain ⟨H, c, e, -⟩ := Grand.exists_small (W := matrices L) n
  exact ⟨H, c, e 0 ▸ H.one_le_excess 0, fun Z z => ⟨H.neutral_leg₁ z, fun b => ht_emb_leg₂ H e z b⟩⟩

/-- Such a height is not invariant under `linearGL n` (by the no-go of `LegHeightNoGo.lean`). -/
theorem far_height_not_invariant (H : FarHeight (matrices L) n) {c : ℝ} (e : ∀ k, H.excess k = c) :
    ¬ ∀ g ∈ linearGL n, ∀ X : (Sht (matrices L) n).Sub Unit, ht (H.emb (Sht.act _ g X)) = ht (H.emb X) := fun inv =>
  have cpos : 0 < c := e 0 ▸ H.excess_pos 0
  LegHeightNoGo.no_act_invariant_leg₂ (fun X => c * ht (H.emb X))
    (fun Z z b => by rw [(ht_emb_leg₂ H e z b).2, mul_div_cancel₀ _ cpos.ne'])
    (fun g m X => by simp only [inv g m X])

end LegHeightFar

#print axioms LegHeightFar.ht_emb_leg₂
#print axioms LegHeightFar.exists_far_height
#print axioms LegHeightFar.far_height_not_invariant
