import ShtukaNotes.LegsRankOne
import GaussianModel.FormsAsCovers.Cover.ClassField.Abelian
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Legs.Defs

/-!
Notes file of this folder (ShtukaNotes), added 2027-01-01. Compiled at gln 9924a353 (Lean 4.34.1); the axiom
reports list only `propext`, `Classical.choice`, `Quot.sound`. Posted in a comment on upstream issue 277.
-/

/-! When `Fld n` has a single infinite place, what the two legs generate is exactly the leg functions fixed by
the elements of `linearGL n` with `log |det| = 0`, in every rank.

One inclusion is `LegsRankOne.normOneFixed_of_legGen` (no hypothesis on the places). For the other, the
library's `toOne` (`MainTheorem/PiecesTheorem/Legs/Defs.lean`) carries such a leg function into `radial L n`,
the part of the rank-one shtuka fixed by the norm-one idele classes, and the library's `radial_le`
(`Cover/ClassField/Abelian.lean`, which is where the hypothesis on the places is used) puts `radial L n`
inside the image of what the legs generate. -/

namespace LegsToOne
open LegsProductNotes LegsRankOne FormsAsCovers.Cover.ClassField FormsAsCovers.Summit.LegFunctions Grand GaussianFoundations
  GaussianFoundations.Galois Maass Filter Topology 𝔸 Far FormsAsCovers.Powers FormsAsCovers.Powers.Joint FormsAsCovers.Powers.Points
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]

/-- In every rank, `toOne` carries a leg function fixed by the norm-one part of `linearGL n` into `radial L n`. -/
theorem radial_toOne {X : (Sht (matrices L) n).Sub ι} (h : NormOneFixed L n X) : radial L n (toOne L n X) := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  rw [radial, Action.fixed_apply]
  rintro ⟨c, hc⟩
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨A, e⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin (frank n)) z⁻¹
  show shift L n z (toOne L n X) = toOne L n X
  have zc : (QuotientGroup.mk z : IdeleClass₂ n) = QuotientGroup.mk A.det⁻¹ := by rw [e, inv_inv]
  have k : detGL n A = ideleGL (base n) A.det := by rw [detGL_eq, ideleGL_eq]; rfl
  have d : (density (resGL n A)).log = 0 := by
    rw [← density_detGL, k, log_density_ideleGL, e]
    have p : Ideles.pos (QuotientGroup.mk z : IdeleClass₂ n) = 0 := hc
    simpa using p
  have a : (absDet (resGL n A)).log = 0 := by simpa [density, Real.log_inv] using d
  rw [zc, ← act_detGL, ← toOne_act h.1, h.2 _ (restrictScalarsGL_mem ..) a]

variable (L n) in
/-- `toOne` on what the two legs generate, as an embedding of that object into the rank-one shtuka. -/
noncomputable def genToOne : SitedFieldEmbedding (LegProd L n) (RankOneShtuka L n) :=
  (toOne L n).after (legGen L n).incl fun _ _ Y => legGen_le_legFunctions ((legGen L n).incl_mem Y)

theorem genToOne_apply (Y : (LegProd L n).Sub ι) : genToOne L n Y = toOne L n ((legGen L n).incl Y) :=
  PartialFieldEmb.after_apply ..

variable [Subsingleton (NumberField.InfinitePlace (Fld n))]

/-- **One infinite place, every rank**: what the two legs generate is exactly the leg functions fixed by the
norm-one part of `linearGL n`. -/
theorem legGen_iff_normOneFixed (X : (Sht (matrices L) n).Sub ι) : legGen L n X ↔ NormOneFixed L n X := by
  refine ⟨normOneFixed_of_legGen, fun h => ?_⟩
  have le : radial L n ≤ (genToOne L n).range := radial_le fun κ _ Z m => by
    have z : legField L n Z := legField_base.le m
    obtain ⟨Y, rfl⟩ := (legField L n).exists_incl z
    refine ⟨(SitedFieldEmbedding.range_apply _).2 ⟨fst₀ L n Y, ?_⟩, (SitedFieldEmbedding.range_apply _).2 ⟨snd₀ L n Y, ?_⟩⟩
    · rw [genToOne_apply, incl_fst₀, legFst_apply]; exact (toOne_legs z).1
    · rw [genToOne_apply, incl_snd₀, legSnd_apply]; exact (toOne_legs z).2
  obtain ⟨Y, e⟩ := (SitedFieldEmbedding.range_apply _).1 (le (radial_toOne h))
  rw [genToOne_apply] at e
  have k : (legGen L n).incl Y = X :=
    ((toOne L n).toPartialRankEmbedding.eq_iff (legGen_le_legFunctions ((legGen L n).incl_mem Y)) h.1).1 e
  exact k ▸ (legGen L n).incl_mem Y

end LegsToOne

#print axioms LegsToOne.radial_toOne
#print axioms LegsToOne.legGen_iff_normOneFixed
