import GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Involution
import ShtukaNotes.LegHeightFar

/-!
Notes file of this folder (ShtukaNotes), added 2027-01-01. Compiled at gln 9924a353 (Lean 4.34.1); the axiom
reports list only `propext`, `Classical.choice`, `Quot.sound`. Posted in upstream issue 288.
-/

/-! Two real-valued functions on `Sht` built from a library far height of constant excess: one that is `0`
along the first leg and `ht` along the second, and one (using the library's `mirror`) that is `ht` along
both legs. These are bare functions, not `World` structures. -/

namespace LegHeightBoth
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far FormsAsCovers.Blur.Contact

variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n]

/-- Rescaling removes the constant: a function that is `0` on first-leg images of leg-field members and
`ht Z` on second-leg images of bounded ones. -/
theorem exists_second_leg_height :
    ∃ F : (Sht (matrices L) n).Sub Unit → ℝ, ∀ Z : L.Sub Unit, legField L n Z →
      F (Sht.leg₁ L n Z) = 0 ∧ (Bdl Z → F (Sht.leg₂ L n Z) = ht Z) := by
  obtain ⟨H, c, e, -⟩ := Grand.exists_small (W := matrices L) n
  have cpos : 0 < c := e 0 ▸ H.excess_pos 0
  refine ⟨fun X => c * ht (H.emb X), fun Z z => ⟨?_, fun b => ?_⟩⟩
  · show c * ht (H.emb (Sht.leg₁ L n Z)) = 0
    rw [(H.neutral_leg₁ z).2, mul_zero]
  · show c * ht (H.emb (Sht.leg₂ L n Z)) = ht Z
    rw [(LegHeightFar.ht_emb_leg₂ H e z b).2, mul_div_cancel₀ _ cpos.ne']

/-- Adding the mirror image gives a function equal to `ht Z` on both leg images of every bounded member of
the leg field. -/
theorem exists_both_legs_height :
    ∃ F : (Sht (matrices L) n).Sub Unit → ℝ, ∀ Z : L.Sub Unit, legField L n Z → Bdl Z →
      F (Sht.leg₁ L n Z) = ht Z ∧ F (Sht.leg₂ L n Z) = ht Z := by
  obtain ⟨H, c, e, -⟩ := Grand.exists_small (W := matrices L) n
  have cpos : 0 < c := e 0 ▸ H.excess_pos 0
  refine ⟨fun X => c * (ht (H.emb X) + ht (H.emb (mirror L n X))), fun Z z b => ⟨?_, ?_⟩⟩
  · show c * (ht (H.emb (Sht.leg₁ L n Z)) + ht (H.emb (mirror L n (Sht.leg₁ L n Z)))) = ht Z
    rw [mirror_leg₁ z, (H.neutral_leg₁ z).2, zero_add, (LegHeightFar.ht_emb_leg₂ H e z b).2,
      mul_div_cancel₀ _ cpos.ne']
  · show c * (ht (H.emb (Sht.leg₂ L n Z)) + ht (H.emb (mirror L n (Sht.leg₂ L n Z)))) = ht Z
    rw [mirror_leg₂ z, (H.neutral_leg₁ z).2, add_zero, (LegHeightFar.ht_emb_leg₂ H e z b).2,
      mul_div_cancel₀ _ cpos.ne']

end LegHeightBoth

#print axioms LegHeightBoth.exists_second_leg_height
#print axioms LegHeightBoth.exists_both_legs_height
