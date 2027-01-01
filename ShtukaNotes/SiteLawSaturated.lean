import GaussianModel.Foundations.Sheaves.Basic

/-! The site law for saturated layers of the library's sheaf lattice.

Read the saturation of a sheaf `F` as `sheaf (sat F)`. Its fixed points are exactly the sheaves of
bundles, and for those the library's `height_inf_ideal` is the law
`height (F ⊓ ideal) = height F + rank * degree` for every nonnegative divisor. -/

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} {ι : Type} [Finite ι] [World L] [Core L] {F : L.Sheaf ι} {X : L.Sub ι} {V : L.Div}

/-- A sheaf fixed by `F ↦ sheaf (sat F)` has the height of its bundle. -/
theorem height_eq_ht_sat (fix : sheaf (sat F) = F) : height F = ht (sat F) := by
  rw [← height_sheaf (isBundle_sat F), fix]

/-- The site law for every saturated layer and every nonnegative divisor. -/
theorem height_inf_ideal_of_saturated (hV : 0 ≤ V) (fix : sheaf (sat F) = F) :
    height (F ⊓ (ideal V).pow ι) = height F + rk (sat F) * ddeg V := by
  have h := height_inf_ideal (ι := ι) hV (isBundle_sat F)
  rw [fix] at h
  rw [h, height_eq_ht_sat fix]

/-- The saturated layers are exactly the sheaves of bundles. -/
theorem saturated_iff : sheaf (sat F) = F ↔ ∃ X : L.Sub ι, Bdl X ∧ sheaf X = F :=
  ⟨fun fix => ⟨sat F, isBundle_sat F, fix⟩, fun ⟨X, b, e⟩ => by rw [← e, sat_sheaf b]⟩

end GaussianFoundations.Sheaf

#print axioms GaussianFoundations.Sheaf.height_eq_ht_sat
#print axioms GaussianFoundations.Sheaf.height_inf_ideal_of_saturated
#print axioms GaussianFoundations.Sheaf.saturated_iff
