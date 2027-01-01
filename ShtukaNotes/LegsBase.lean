import ShtukaNotes.LegsRankOne
import GaussianModel.FormsAsCovers.Cover.ClassField.Abelian

/-!
Notes file of this folder (ShtukaNotes), added 2027-01-01. Compiled at gln 9924a353 (Lean 4.34.1); the axiom
reports list only `propext`, `Classical.choice`, `Quot.sound`. Not posted upstream; the `base n` case of `LegsToOne.lean` by a second route.
-/

/-! Over `base n`, when `Fld n` has a single infinite place, the two legs generate exactly the part of the
rank-one shtuka fixed by the elements of `linearGL (base n)` with `log |det| = 0`.

One inclusion is `LegsRankOne.normOneFixed_of_legGen`. The other is the library's `radial_le`
(`Cover/ClassField/Abelian.lean`): an element fixed by those `g` is fixed by the norm-one idele classes
under `shift`, that is, it lies in `radial L n`. -/

namespace LegsBase
open LegsProductNotes LegsRankOne FormsAsCovers.Cover.ClassField Grand GaussianFoundations GaussianFoundations.Galois
  Maass Filter Topology 𝔸 Far
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι]

/-- Fixed by every `g ∈ linearGL (base n)` with `log |det g| = 0` implies fixed by the norm-one idele classes. -/
theorem radial_of_fixed {X : (RankOneShtuka L n).Sub ι}
    (h : ∀ g ∈ linearGL (base n), (absDet g).log = 0 → Sht.act (matrices L) g X = X) : radial L n X := by
  rw [radial, Action.fixed_apply]
  rintro ⟨c, hc⟩
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective c
  show shift L n z X = X
  rw [shift_mk]
  refine h _ (inv_mem (ideleGL_mem ..)) ?_
  have d : absDet (ideleGL (base n) z)⁻¹ = density (ideleGL (base n) z) := by simp [density]
  rw [d, log_density_ideleGL]; exact hc

variable [Subsingleton (NumberField.InfinitePlace (Fld n))]

/-- **Over `base n`, one infinite place**: what the two legs generate is exactly the leg functions fixed by
the norm-one part of `linearGL (base n)`. -/
theorem legGen_iff_normOneFixed (X : (RankOneShtuka L n).Sub ι) : legGen L (base n) X ↔ NormOneFixed L (base n) X := by
  refine ⟨normOneFixed_of_legGen, fun h => ?_⟩
  refine (radial_le (D := legGen L (base n)) fun κ _ Z m => ?_) (radial_of_fixed h.2)
  obtain ⟨Y, rfl⟩ := (legField L (base n)).exists_incl m
  exact ⟨legFst_apply (L := L) (n := base n) Y ▸ legFst_mem Y, legSnd_apply (L := L) (n := base n) Y ▸ legSnd_mem Y⟩

end LegsBase

#print axioms LegsBase.radial_of_fixed
#print axioms LegsBase.legGen_iff_normOneFixed
