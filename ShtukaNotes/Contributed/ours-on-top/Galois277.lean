import GapConj
import Pack277
import ShtukaNotes.LegsToOne

/-! Issue 277, Galois base fields with any number of infinite places, every rank. Follows the written proof in
itzikgolo's `277-Galois.md`. Imports: `GapConj` (our `exists_conjugate_gap`), `Pack277` and `Orbit277` (itzikgolo's
abstract group lemmas, unmodified), `ShtukaNotes.LegsToOne` (our one-place file, for `radial_toOne`, `genToOne`). -/

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points NumberField
open CoverField (toPow ext_legs)
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Ideles (Idele)
open FormsAsCovers.Graph (base)
open Shtuka (Kbar)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {F : CoverField L}

/-- The rational matrix of a field automorphism conjugates multiplication by `b` to multiplication by `κ b`. -/
theorem rat_conj {γ : GL (Fin (base n)) ℚ} {c : (Fin (base n) → ℚ) ≃ₗ[ℚ] Fld (base n)} {κ : Fld (base n) ≃ₐ[ℚ] Fld (base n)}
    (mulc : ∀ b s, c ((mult (base n) b).mulVec s) = b * c s) (mul : ∀ t, c (γ.1.mulVec t) = κ (c t)) (b : (Fld (base n))ˣ) :
    γ * unitsMulGL (base n) b = unitsMulGL (base n) (Units.map κ.toAlgHom.toMonoidHom b) * γ := by
  refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => c.injective ?_))
  simp only [Units.val_mul, val_unitsMulGL, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply]
  rw [mul, mulc, mulc, mul, map_mul]; rfl

/-- Conjugation by that rational matrix preserves `linearGL`. -/
theorem conj_mem {γ : GL (Fin (base n)) ℚ} {c : (Fin (base n) → ℚ) ≃ₗ[ℚ] Fld (base n)} {κ : Fld (base n) ≃ₐ[ℚ] Fld (base n)}
    (mulc : ∀ b s, c ((mult (base n) b).mulVec s) = b * c s) (mul : ∀ t, c (γ.1.mulVec t) = κ (c t)) {g : GL (Fin (base n)) 𝔸}
    (m : g ∈ linearGL (base n)) : (ratGL γ)⁻¹ * g * ratGL γ ∈ linearGL (base n) := mem_linearGL.2 fun b => by
  have h1 : ratGL γ * multGL (base n) b = multGL (base n) (Units.map κ.toAlgHom.toMonoidHom b) * ratGL γ := by
    rw [multGL_eq, multGL_eq, ← map_mul, ← map_mul, rat_conj mulc mul b]
  have h2 := mem_linearGL.1 m (Units.map κ.toAlgHom.toMonoidHom b)
  have h3 : (ratGL γ)⁻¹ * multGL (base n) (Units.map κ.toAlgHom.toMonoidHom b) = multGL (base n) b * (ratGL γ)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, mul_assoc, mul_inv_cancel, mul_one]
  calc (ratGL γ)⁻¹ * g * ratGL γ * multGL (base n) b = (ratGL γ)⁻¹ * g * (ratGL γ * multGL (base n) b) := by group
    _ = (ratGL γ)⁻¹ * (g * multGL (base n) (Units.map κ.toAlgHom.toMonoidHom b)) * ratGL γ := by rw [h1]; group
    _ = (ratGL γ)⁻¹ * multGL (base n) (Units.map κ.toAlgHom.toMonoidHom b) * g * ratGL γ := by rw [h2]; group
    _ = multGL (base n) b * ((ratGL γ)⁻¹ * g * ratGL γ) := by rw [h3]; group

/-- Stage (a): an object whose gaps are those of a radial object, read through a rational matrix of a field
automorphism, is radial. -/
theorem radial_of_gap {X Y : (RankOneShtuka L n).Sub ι} (rad : radial L n X) {γ : GL (Fin (base n)) ℚ}
    {c : (Fin (base n) → ℚ) ≃ₗ[ℚ] Fld (base n)} {κ : Fld (base n) ≃ₐ[ℚ] Fld (base n)}
    (mulc : ∀ b s, c ((mult (base n) b).mulVec s) = b * c s) (mul : ∀ t, c (γ.1.mulVec t) = κ (c t))
    (gap : ∀ e : FarFormula L _ ι, Sht.gap Y (e.act (ratGL γ)) = Sht.gap X e) : radial L n Y := radial_iff.2 fun d pos => by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective d
  rw [shift_mk]
  have gm : (ideleGL (base n) z)⁻¹ ∈ linearGL (base n) := inv_mem (ideleGL_mem ..)
  have um := conj_mem mulc mul gm
  obtain ⟨y, ey⟩ := exists_idele um
  have hz : (density (ideleGL (base n) z)).log = 0 := (log_density_ideleGL z).trans pos
  have fixX : Sht.act _ ((ratGL γ)⁻¹ * (ideleGL (base n) z)⁻¹ * ratGL γ) X = X := by
    have := radial_iff.1 rad ((y⁻¹ : Idele _) : IdeleClass₂ n) (by
      rw [← log_density_ideleGL, map_inv, ey]
      simpa [density, map_mul] using hz)
    rwa [shift_mk, map_inv, inv_inv, ey] at this
  by_contra ne
  have dpos : 0 < dist (Sht.act _ (ideleGL (base n) z)⁻¹ Y) Y := dist_pos.2 ne
  obtain ⟨e, lt⟩ := Sht.exists_gap_lt X (half_pos dpos)
  have a : Sht.gap (Sht.act _ (ideleGL (base n) z)⁻¹ Y) ((e.act (ratGL γ)).act (ideleGL (base n) z)⁻¹) = Sht.gap X e := by
    rw [Sht.gap_act Y gm, gap]
  have b : Sht.gap Y ((e.act (ratGL γ)).act (ideleGL (base n) z)⁻¹) = Sht.gap X e := by
    have e1 : Sht.gap Y ((e.act (ratGL γ)).act (ideleGL (base n) z)⁻¹) =
        Sht.gap Y ((e.act ((ratGL γ)⁻¹ * (ideleGL (base n) z)⁻¹ * ratGL γ)).act (ratGL γ)) := by
      simp only [Sht.gap, Formula.gap_act, FarModel.act_act]
      congr 2; group
    rw [e1, gap]
    nth_rw 1 [← fixX]
    exact Sht.gap_act X um e
  have := Sht.dist_le_gap (Sht.act _ (ideleGL (base n) z)⁻¹ Y) Y ((e.act (ratGL γ)).act (ideleGL (base n) z)⁻¹)
  rw [a, b] at this
  linarith

end FormsAsCovers.Cover.ClassField
#print axioms FormsAsCovers.Cover.ClassField.radial_of_gap

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points NumberField
open CoverField (toPow ext_legs)
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Graph (base)
open Shtuka (Kbar)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {F : CoverField L}

/-- `Receives.exists_diag` of the library, keeping that the diagonal translate of a radial object is radial. -/
theorem Receives.exists_diag_radial [IsGalois ℚ (Fld (base n))] (h : Receives n F) (G : Weil F) (g : G.Z.ker)
    {X : (RankOneShtuka L n).Sub ι} (rad : radial L n X) : ∃ Y, radial L n Y ∧ h.emb Y = G.pair g g (h.emb X) := by
  obtain ⟨f, onto, pos, res⟩ := G.exists_restrict (absolute L) (le_bar F)
  obtain ⟨w, e⟩ := onto g
  obtain ⟨γ, Y, c, κ, mulc, mul, eq, gap⟩ := exists_conjugate_gap ⟨w, (pos w).symm.trans (e ▸ g.2)⟩ X
  refine ⟨Y, radial_of_gap rad mulc mul gap, h.emb_eq (eq.trans ?_)⟩
  rw [← h.toPow_emb]
  refine ext_legs ((((absolute L).act w).upow _).comp (toPow (le_bar F) graphs.far)) ((toPow (le_bar F) graphs.far).comp (G.pair g g))
    (fun _ _ Z => ?_) (fun _ _ Z => ?_) (h.emb X) <;>
    simp only [SitedFieldEmbedding.comp_apply, Weil.pair_leg₁, Weil.pair_leg₂, CoverField.toPow_leg₁, CoverField.toPow_leg₂, ← ulim_const_eq_ultrapowerDiagonal, ultrapower_ultralimit, ← e, res, Weil.act_flow]

instance finiteArity (ι : {ι : Type // Finite ι}) : Finite ι.1 := ι.2

/-- Objects of the square over the algebraic closure, of any finite arity. -/
abbrev Obj (L : Lin) [World L] [Arith L] := Σ ι : {ι : Type // Finite ι}, (Kbar L).Sq.Sub ι.1

variable (L n) in
/-- The library's square as an instance of the abstract structure of `Orbit277.lean`. -/
def sq277 [IsGalois ℚ (Fld (base n))] : Orbit277.Square (absolute L).Z.ker (Obj L) where
  H := (absolute L).overLeg (base n)
  R a := ∃ X : (RankOneShtuka L n).Sub a.1.1, radial L n X ∧ (receives_bar L n).emb X = a.2
  D x a := ⟨a.1, (absolute L).pair x x a.2⟩
  U z a := ⟨a.1, (absolute L).second z a.2⟩
  D1 := fun ⟨ι, A⟩ => Sigma.ext rfl (heq_of_eq (by simpa [Weil.second_eq] using ((absolute L).second).one_apply A))
  DD := fun x y ⟨ι, A⟩ => Sigma.ext rfl (heq_of_eq (by simp [Weil.pair_pair]))
  UU := fun x y ⟨ι, A⟩ => Sigma.ext rfl (heq_of_eq (by simp [Action.mul_apply]))
  DU := fun x g ⟨ι, A⟩ => Sigma.ext rfl (heq_of_eq (by simp [Weil.second_eq, Weil.pair_pair, mul_assoc]))
  stable := fun x ⟨ι, A⟩ ⟨X, rad, e⟩ => by
    obtain ⟨Y, radY, eY⟩ := (receives_bar L n).exists_diag_radial (absolute L) x rad
    exact ⟨Y, radY, eY.trans (by rw [e])⟩
  diag := fun h hh ⟨ι, A⟩ ⟨X, rad, e⟩ => Sigma.ext rfl (heq_of_eq (by
    have := (receives_bar L n).pair_diag X hh
    rwa [e] at this))
  marker := fun t out => by
    have := mt Weil.mem_overLeg.2 out
    push Not at this
    obtain ⟨κ, fin, Z, m, ne⟩ := this
    refine ⟨⟨⟨κ, fin⟩, (Kbar L).leg₂ Z⟩, ⟨Sht.leg₂ L _ ((Kbar L).incl Z), radial_leg₂ m, (receives_bar L n).emb_leg₂ m⟩, fun h hh => ?_, fun e => ?_, fun e => ?_⟩
    · exact Sigma.ext rfl (heq_of_eq (by simp [Weil.mem_overLeg.1 hh m]))
    · exact ne ((Kbar L).leg₂.eq_iff.1 (by simpa using eq_of_heq (Sigma.mk.inj e).2))
    · exact ne ((Kbar L).leg₂.eq_iff.1 (by simpa using eq_of_heq (Sigma.mk.inj e).2))
  reps := by
    have fi : ((absolute L).overLeg (base n)).FiniteIndex := ⟨by rw [(absolute L).index_overLeg (base n)]; exact Module.finrank_pos.ne'⟩
    refine ⟨Set.range fun q : (absolute L).Z.ker ⧸ (absolute L).overLeg (base n) => (q.out)⁻¹, Set.finite_range _, fun x => ?_⟩
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul ((absolute L).overLeg (base n)) x⁻¹
    refine ⟨_, ⟨((x⁻¹ : (absolute L).Z.ker) : (absolute L).Z.ker ⧸ (absolute L).overLeg (base n)), rfl⟩, h, h.2, ?_⟩
    show x = h * (Quotient.out _)⁻¹
    rw [e]; group

theorem pack277 [IsGalois ℚ (Fld (base n))] : (sq277 L n).Pack where
  empty := by
    have m : legField L (base n) ((Kbar L).incl (⊤ : (Kbar L).lin.Sub Unit)) := by simp
    exact ⟨⟨⟨Unit, inferInstance⟩, (Kbar L).leg₁ ⊤⟩, ⟨Sht.leg₁ L _ ((Kbar L).incl ⊤), radial_leg₁ m, (receives_bar L n).emb_leg₁ m⟩,
      fun z => Sigma.ext rfl (heq_of_eq ((absolute L).second_leg₁ z ⊤))⟩
  append := fun ⟨ι, A⟩ ⟨κ, B⟩ ⟨X, rad, e⟩ ⟨X', rad', e'⟩ => by
    have split {A A' : (Kbar L).Sq.Sub ι.1} {B B' : (Kbar L).Sq.Sub κ.1} (e : A.prod B = A'.prod B') : A = A' ∧ B = B' :=
      ⟨by simpa using congr(($e).map .fst), by simpa using congr(($e).map .snd)⟩
    refine ⟨(⟨⟨ι.1 ⊕ κ.1, inferInstance⟩, A.prod B⟩ : Obj L), ⟨X.prod X', Class.prod _ rad rad', by rw [Lax.map_prod, e, e']⟩, fun z => ?_⟩
    show (⟨(⟨ι.1 ⊕ κ.1, inferInstance⟩ : {ι : Type // Finite ι}), (absolute L).second z (A.prod B)⟩ : Obj L) = ⟨(⟨ι.1 ⊕ κ.1, inferInstance⟩ : {ι : Type // Finite ι}), A.prod B⟩ ↔ (⟨ι, (absolute L).second z A⟩ : Obj L) = ⟨ι, A⟩ ∧ (⟨κ, (absolute L).second z B⟩ : Obj L) = ⟨κ, B⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Lax.map_prod]
    exact ⟨split, fun ⟨a, b⟩ => by rw [a, b]⟩

theorem single277 [IsGalois ℚ (Fld (base n))] : (sq277 L n).Single := fun normal ⟨ι, A⟩ ⟨X, rad, e⟩ pin g hg => by
  have h := receives_bar L n
  obtain ⟨S⟩ : Nonempty (Stage L n) := inferInstance
  have key {ι : Type} [Finite ι] (z) (X : Lin.Sub _ ι) : S.ρ z (S.j (Both.one L n X)) = S.j (Both.one L n X) ↔ (absolute L).second z (h.emb X) = h.emb X := by
    rw [show Both.one L n X = Both.sq L n (h.emb X) from cover_ext (by rw [Both.incl_sq, h.toPow_emb, incl_coverOne]), ← (S.j.comp (Both.sq L n)).eq_iff (X := (absolute L).second z _)]
    exact Eq.congr_left (ext_legs ((S.ρ z).comp (S.j.comp (Both.sq L n))) ((S.j.comp (Both.sq L n)).comp ((absolute L).second z))
      (by simp [S.const z (S.leg₁ _)]) (by simp [S.leg₂]) _)
  haveI : ((absolute L).overLeg (base n)).Normal := normal
  have cheb := S.chebotarev (S := (absolute L).overLeg (base n)) rad ((absolute L).index_overLeg (base n))
  simp only [key] at cheb
  rw [show h.emb X = A from e] at cheb
  obtain ⟨x, fix⟩ := cheb (fun z e => pin z (Sigma.ext rfl (heq_of_eq e))) g hg
  exact ⟨x, Sigma.ext rfl (heq_of_eq fix)⟩

/-- Stage (b) and the first part of (c): `second_bar` of the library for a Galois base field, with no hypothesis on
the infinite places. -/
theorem second_bar_galois [IsGalois ℚ (Fld (base n))] {X : (RankOneShtuka L n).Sub ι} (rad : radial L n X) {g}
    (mem : g ∈ (absolute L).overLeg (base n)) : (absolute L).second g ((receives_bar L n).emb X) = (receives_bar L n).emb X := by
  have := (sq277 L n).conclusion pack277 single277 ⟨⟨ι, ‹_›⟩, (receives_bar L n).emb X⟩ ⟨X, rad, rfl⟩ g mem
  exact eq_of_heq (Sigma.mk.inj this).2

end FormsAsCovers.Cover.ClassField
#print axioms FormsAsCovers.Cover.ClassField.Receives.exists_diag_radial
#print axioms FormsAsCovers.Cover.ClassField.second_bar_galois

/-! Stage (c): the library's `radial_le` and `radial_eq`, and our `legGen_iff_normOneFixed`, for a Galois base
field with any number of infinite places. The proofs are the library's and ours, with `second_bar_galois` in place
of `second_bar`. -/

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points NumberField
open CoverField (toPow ext_legs)
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Graph (base)
open Shtuka (Kbar)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {F : CoverField L} [IsGalois ℚ (Fld (base n))]

theorem radial_le_galois {D : SubField (RankOneShtuka L n)}
    (mem : ∀ ⦃ι : Type⦄ [Finite ι] ⦃Z : L.Sub ι⦄, legField L (base n) Z → D (Sht.leg₁ L _ Z) ∧ D (Sht.leg₂ L _ Z)) : radial L n ≤ D := fun _ _ X rad => by
  have h := receives_bar L n
  have legs {ι : Type} [Finite ι] {Z : (Kbar L).lin.Sub ι} (m : legField L (base n) ((Kbar L).incl Z)) : D.image h.emb ((Kbar L).leg₁ Z) ∧ D.image h.emb ((Kbar L).leg₂ Z) :=
    ⟨SubField.image_apply.2 ⟨_, (mem m).1, h.emb_leg₁ m⟩, SubField.image_apply.2 ⟨_, (mem m).2, h.emb_leg₂ m⟩⟩
  rw [← D.preimage_image h.emb, SubField.preimage_apply]
  refine (absolute L).mem_of_fixed (fun _ _ _ m => legs (intField_le_legField L _ m)) fun y z fix => ?_
  have a : y ∈ (absolute L).overLeg (base n) := Weil.mem_overLeg.2 fun _ _ _ m => by simpa using fix (legs m).1
  have b : z ∈ (absolute L).overLeg (base n) := Weil.mem_overLeg.2 fun _ _ _ m => by simpa using fix (legs m).2
  exact (h.pair_emb X a z).trans (second_bar_galois (g := y⁻¹ * z) rad (mul_mem (inv_mem a) b))

variable (L n) in
theorem radial_eq_galois : radial L n = (Sht.leg₁ L (base n)).range ⊔ (Sht.leg₂ L (base n)).range :=
  (radial_le_galois fun _ _ _ m => ⟨SubField.sup_left (PartialFieldEmb.range_self _ m), SubField.sup_right (PartialFieldEmb.range_self _ m)⟩).antisymm
    (sup_le ((PartialFieldEmb.range_le _).2 fun _ _ _ => radial_leg₁) ((PartialFieldEmb.range_le _).2 fun _ _ _ => radial_leg₂))

end FormsAsCovers.Cover.ClassField

namespace LegsToOne
open LegsProductNotes LegsRankOne FormsAsCovers.Cover.ClassField FormsAsCovers.Summit.LegFunctions Grand GaussianFoundations
  GaussianFoundations.Galois Maass Filter Topology 𝔸 Far FormsAsCovers.Powers FormsAsCovers.Powers.Joint FormsAsCovers.Powers.Points
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]

/-- **Galois base field, any number of infinite places, every rank**: what the two legs generate is exactly the leg
functions fixed by the norm-one part of `linearGL n`. -/
theorem legGen_iff_normOneFixed_galois [IsGalois ℚ (Fld (base n))] (X : (Sht (matrices L) n).Sub ι) : legGen L n X ↔ NormOneFixed L n X := by
  refine ⟨normOneFixed_of_legGen, fun h => ?_⟩
  have le : radial L n ≤ (genToOne L n).range := radial_le_galois fun κ _ Z m => by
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

/-- The same with the hypothesis stated on `Fld n` itself. -/
theorem legGen_iff_normOneFixed_of_isGalois [IsGalois ℚ (Fld n)] (X : (Sht (matrices L) n).Sub ι) : legGen L n X ↔ NormOneFixed L n X :=
  haveI : IsGalois ℚ (Fld (base n)) := ‹IsGalois ℚ (Fld n)›
  legGen_iff_normOneFixed_galois X

end LegsToOne

#print axioms FormsAsCovers.Cover.ClassField.radial_le_galois
#print axioms FormsAsCovers.Cover.ClassField.radial_eq_galois
#print axioms LegsToOne.legGen_iff_normOneFixed_galois
#print axioms LegsToOne.legGen_iff_normOneFixed_of_isGalois
