import NonGalois277

open GaussianFoundations Grand
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]
  {ι : Type} [Finite ι]

-- A consumer states the original question without a Galois or infinite-place instance.
theorem check277 (X : (Sht (matrices L) n).Sub ι) :
    LegsProductNotes.legGen L n X ↔ LegsRankOne.NormOneFixed L n X :=
  LegsToOne.legGen_iff_normOneFixed277 X

theorem check277_expanded (X : (Sht (matrices L) n).Sub ι) :
    (LegsProductNotes.legGen L n).Mem X ↔
      (FormsAsCovers.Blur.Dense.legFunctions (matrices L) n).Mem X ∧
      ∀ g ∈ linearGL n, Real.log (Grand.𝔸.absDet g) = 0 → Sht.act (matrices L) g X = X :=
  LegsToOne.issue277 X

#check @check277_expanded
#print axioms check277
#print axioms check277_expanded

-- Instantiate the library's datum with an arbitrary number field and positive rank.
-- Expand both the generated subfield and the fixed-point condition.
theorem check277_anyField (K : Type) [Field K] [NumberField K] (r : ℕ) (hr : 0 < r) :
    let d := r * Module.finrank ℚ K
    let _ : HasField d := HasField.of K r hr
    let _ : NeZero d := HasField.neZero d
    ∀ X : (Grand.Sht (Grand.matrices L) d).Sub ι,
      ((LegsProductNotes.legFst L d).range ⊔ (LegsProductNotes.legSnd L d).range).Mem X ↔
        (FormsAsCovers.Blur.Dense.legFunctions (Grand.matrices L) d).Mem X ∧
        ∀ g ∈ Grand.linearGL d, Real.log (Grand.𝔸.absDet g) = 0 →
          Grand.Sht.act (Grand.matrices L) g X = X := by
  intro d datum nz X
  exact LegsToOne.issue277 X

#check @check277_anyField
#print axioms check277_anyField
