import GaussianModel.FormsAsCovers.Cover.ClassField.Square

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points NumberField
open CoverField (toPow ext_legs)
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Graph (base)
open Shtuka (Kbar)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {F : CoverField L}

/-- `exists_conjugate` of the library with its gap identity kept for every test formula. The proof is the
library's, with the formula left arbitrary. -/
theorem exists_conjugate_gap [IsGalois ℚ (Fld (base n))] (w : (absolute L).Z.ker) (X : (RankOneShtuka L n).Sub ι) :
    ∃ (γ : GL (Fin (base n)) ℚ) (Y : (RankOneShtuka L n).Sub ι) (c : (Fin (base n) → ℚ) ≃ₗ[ℚ] Fld (base n))
      (κ : Fld (base n) ≃ₐ[ℚ] Fld (base n)),
      (∀ b s, c ((mult (base n) b).mulVec s) = b * c s) ∧ (∀ t, c (γ.1.mulVec t) = κ (c t)) ∧
      (rankOne L n graphs).emb Y = ((absolute L).act w).upow _ ((rankOne L n graphs).emb X) ∧
      ∀ e : FarFormula L _ ι, Sht.gap Y (e.act (ratGL γ)) = Sht.gap X e := by
  obtain ⟨k, i, comp⟩ := (RankTwoForms.Planes.Adm.eventually_layer (embeddingInAlgebraicClosure₂ (base n))).exists
  replace comp (c) : (i c : Motives.Qbar) = embeddingInAlgebraicClosure₂ (base n) c := congr($comp c)
  obtain ⟨f, conj⟩ := (Conjugates.galExt L k).conjugate (.refl _) (((absolute L).N.act w).restrict ((coverField_le_closure L _).trans (absolute L).eq.ge))
    fun _ _ _ => (absolute L).N.galExt.fixes w
  obtain ⟨κ, eq⟩ : ∃ κ : Fld (base n) ≃ₐ[ℚ] Fld (base n), ∀ c, i (κ c) = f⁻¹ (i c) :=
    letI := i.toAlgebra; ⟨f⁻¹.restrictNormal _, f⁻¹.restrictNormal_commutes _⟩
  obtain ⟨c, sum, mulc⟩ := exists_coord (m := base n) rfl
  obtain ⟨γ, mul⟩ : ∃ γ : GL (Fin (base n)) ℚ, ∀ t, c (γ.1.mulVec t) = κ (c t) :=
    ⟨Matrix.GeneralLinearGroup.toLin.symm (.ofLinearEquiv (c ≪≫ₗ κ.toLinearEquiv ≪≫ₗ c.symm)), fun t => c.eq_symm_apply.1 (LinearMap.toMatrix'_mulVec _ t)⟩
  let α (a) := i (unitDir (base n) a)
  have old (g) : Conjugates.point g α = onePoint g := FarPoint.ext rfl (funext fun _ => comp _)
  have new (s) : (Conjugates.point (std n s) (f⁻¹ • α)).model (matrices L) = (model L n (std n s)).act (ratGL γ) := by
    rw [FarPoint.model_act, ← FarPoint.model_mul_rat _ ⟨(ratGL γ)⁻¹ * _, _⟩ γ]
    refine congrArg _ (FarPoint.ext (by simp [std, mul_assoc, shrink_comm]) (funext fun a => ?_))
    have := congrArg (embeddingInAlgebraicClosure₂ (base n)) (mul (Pi.single a 1))
    simpa [sum, α, ← eq, comp, Matrix.vecMul, dotProduct, mul_comm, Pi.single_apply, apply_ite] using this.symm
  have lim (e : FarFormula L _ ι) : (e.act (ratGL γ)).gap (rankOne L n graphs).generic.const (rankOne L n graphs).generic.model
      (ulim graphs.𝒰 fun j => (absolute L).N.act w (value X (graphs.ξ j))) = Sht.gap X e := by
    refine tendsto_nhds_unique ((rankOne L n graphs).generic.tendsto_gap _ _) (((tendsto_gap X e).comp graphs.tendsto).congr fun j => ?_)
    have m : Conjugates.field L k (value X (graphs.ξ j)) := FarPoint.invariants_le_coverField _ (fun _ => ⟨_, comp _⟩) (invariant_value X _)
    have := Conjugates.gap_conj (std n (graphs.ξ j)) α f⁻¹ m e
    rw [old, new] at this
    rw [Formula.gap_act]; exact this.symm.trans (congrArg _ (conj m).symm)
  have : invariants (rankOne L n graphs).generic.const (rankOne L n graphs).generic.model (ulim graphs.𝒰 fun j => (absolute L).N.act w (value X (graphs.ξ j))) := fun ε pos => by
    obtain ⟨e, gap⟩ := Sht.exists_gap_lt X pos
    exact ⟨e.act (ratGL γ), (lim e).trans_lt gap⟩
  obtain ⟨Y, e⟩ := (SitedFieldEmbedding.range_apply _).1 ((rankOne L n graphs).generic.isGeneric.range_emb.ge this)
  refine ⟨γ, Y, c, κ, mulc, mul, ((Kbar L).incl.upow _).eq_iff.1 (((rankOne L n graphs).incl_emb Y).trans (e.trans ?_)), fun e' => ?_⟩
  · simp only [rankOne_eq, ultrapower_ultralimit, Weil.incl_act, (Kbar L).field.incl_toLin (closure_value X _)]
  · rw [← lim e', ← e]
    exact ((rankOne L n graphs).generic.isGeneric.gap_emb Y _).symm

end FormsAsCovers.Cover.ClassField
#print axioms FormsAsCovers.Cover.ClassField.exists_conjugate_gap
