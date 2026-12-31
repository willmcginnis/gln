-- Modified by Will McGinnis on 2026-12-31: one line of the original changed (line 101 there, lines 103 and 104 here); see PATCHES.md.
-- The original, unmodified, is ../native/SLNative.lean. Everything else in this file is the author's.
/-
SPDX-License-Identifier: Apache-2.0
Written with AI assistance.

Companion for Will McGinnis's ShtukaNotes, item 12. Requires the full gln
Lake tree at 9924a353b78b2920c20fdf585ae0e302d6206451 with the notes'
ShtukaNotes/Moved.lean at 2562e873cf8eb413466d36b07b0b165e3524d13c.
The first two proofs and the good-set estimate adapt
GaussianModel/FormsAsCovers/ShtukaSquare/Density/Values.lean:69–129
from constantterm/gln. Changes include independent formulas and arguments,
prescribed determinants, and a central generic-point comparison.
-/
import SLCheck
import ShtukaNotes.Moved

noncomputable section
namespace SpecialMover277
open FormsAsCovers.Blur.Dense Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix Far
open scoped NumberField
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)
open RamanujanBound.Cusp (GA global)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

section Comparison
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} [HasField n]
  {ι : Type} [Finite ι] {ε : ℝ}

/-- A mixed-formula variant of Finer.dist_le. -/
theorem mixed_dist_le (𝓕 : Finer n) (e e' : FarFormula L n ι) (p : 0 < ε) : ∃ S ∈ recedingFilter n, ∀ g ∈ S, ∀ g' ∈ S, g ∈ linearGL n → g' ∈ linearGL n → ∀ X X' Z Z',
    dist Z Z' ≤ e.gap (constants L).incl ((𝓕.pt g).model W) Z + e'.gap (constants L).incl ((𝓕.pt g').model W) Z' + irregularity W e ((𝓕.pt g).model W) +
      irregularity W e' ((𝓕.pt g').model W) + Sht.gap X e + Sht.gap X' e' + dist (Sht.act W g⁻¹ X) (Sht.act W g'⁻¹ X') + 2 * ε := by
  obtain ⟨S, s, h⟩ := 𝓕.genericCount_le W (e.inf e').domain p
  refine ⟨S, s, fun g m g' m' lin lin' X X' Z Z' => ?_⟩
  have model (g h) : ((𝓕.pt h).model W).act g⁻¹ = (𝓕.pt (g * h)).model W := by rw [FarPoint.model_act, inv_inv]
  replace h := h (Sum.elim (fun _ => g) fun _ => g') (Sum.forall.2 ⟨fun _ => m, fun _ => m'⟩) ((e.act g⁻¹).inf (e'.act g'⁻¹)).domain fun h =>
    congrArg (solCount (e.inf e').frame _) <| funext fun
      | .inl s => congrFun₂ (model g h) (e.kind (e.frame s)) (e.label s)
      | .inr s => congrFun₂ (model g' h) (e'.kind (e'.frame s)) (e'.label s)
  obtain ⟨c, eq⟩ := exists_apart_eq (e.act g⁻¹) (e'.act g'⁻¹)
  obtain ⟨x⟩ : Nonempty (GenericPoint W n) := inferInstance
  have move (e : FarFormula L n ι) {Ω : Lin} [Sited Ω] (j : SitedFieldEmbedding _ Ω) (T g) : (e.act g).domain.value j T + (e.act g).kernel.value j T =
    e.domain.value j (FarModel.act g T) + e.kernel.value j (FarModel.act g T) := rfl
  have a := eq (constants L).incl ((𝓕.pt 1).model W)
  have b := eq x.const x.model
  rw [move, move, model, model, mul_one, mul_one] at a
  rw [move, move, x.isGeneric.act (inv_mem lin), x.isGeneric.act (inv_mem lin), x.isGeneric.act (inv_mem lin'), x.isGeneric.act (inv_mem lin'), x.isGeneric] at b
  have hi := (e.act g⁻¹).apart_le_gap (e'.act g'⁻¹) x.const x.model (x.emb (Sht.act W g⁻¹ X))
  grw [(e'.act g'⁻¹).gap_le_dist _ _ _ (x.emb (Sht.act W g'⁻¹ X'))] at hi
  rw [IsGeneric.gap_emb, IsGeneric.gap_emb, Sht.gap_act _ (inv_mem lin), Sht.gap_act _ (inv_mem lin'), x.emb.isometry.dist_eq] at hi
  have lo := (e.act g⁻¹).gap_le_apart (e'.act g'⁻¹) (constants L).incl ((𝓕.pt 1).model W) Z
  rw [e.gap_act, e'.gap_act, model, model, mul_one, mul_one] at lo
  unfold irregularity; unfold FarPoint.count at h
  linarith [e'.dist_le_gap (constants L).incl ((𝓕.pt g').model W) Z Z']

/-- A normalization with any prescribed global determinant. -/
theorem exists_model_det (𝓕 : Finer n) (two : 2 ≤ frank n) (r : (Fld n)ˣ) {g δ A} {α : Fin n → 𝓞 (Fld n)} (e : g * ratGL δ = resGL n A) (m : intDir α ∈ linearAt g) (z : intDir α ≠ 0) :
    ∃ γ : GL (Fin (frank n)) (Fld n), γ.det = r ∧ (𝓕.pt (resGL n (A * global γ))).model W = FarPoint.model W ⟨g, intDir α⟩ := by
  have cast (β : Fin n → Fld n) (M : Matrix (Fin n) (Fin n) ℚ) : (embeddingInAlgebraicClosure₂ n <| β ·) ᵥ* M.map (↑) = fun j => embeddingInAlgebraicClosure₂ n ((β ᵥ* M.map (↑)) j) := by ext; simp [vecMul, dotProduct]
  replace m := (isStable_mul_rat.1 (e ▸ isStable_of_mem (restrictScalarsGL_mem n A))).vecMul_mem m δ
  replace z : intDir α ᵥ* δ.1.map (↑) ≠ 0 := fun h => z <| by
    simpa [← map_cast_mul] using congrArg (· ᵥ* δ⁻¹.1.map (↑)) h
  rw [← FarPoint.model_mul_rat W ⟨g, _⟩ δ]; dsimp only
  rw [e, linearAt_of_mem (restrictScalarsGL_mem n A), mem_linearAt_one] at m
  rw [e]; unfold intDir at m z ⊢; rw [cast] at m z ⊢
  generalize (fun i => (α i : Fld n)) ᵥ* δ.1.map (↑) = β at m z
  obtain ⟨b, rfl⟩ : IsLinDir n β := ⟨headDir n β, funext fun i => (embeddingInAlgebraicClosure₂ n).injective ((map_linDir n (Algebra.ofId _ Qbar) _ i).trans (congrFun m.eq i))⟩
  obtain ⟨γ, d, h⟩ := normalizeRow_det two (b := b) (by rintro rfl; exact z (by ext; simp)) 𝓕.a r
  refine ⟨γ, d, ?_⟩
  rw [← FarPoint.model_mul_rat W ⟨resGL n A, _⟩ (restrictScalarsRat₂ n γ), map_mul, restrictScalarsGL_global]; dsimp only
  suffices linDir n b ᵥ* (restrictScalarsRat₂ n γ).1.map (↑) = linDir n (b ᵥ* γ.1) by rw [cast, this, h]
  have sum (x) (b : Fin (frank n) → Fld n) : ∑ i, restrictionCoordinates n x i * linDir n b i = b ⬝ᵥ x := by simpa [Rat.smul_def, dotProduct, mul_comm] using sum_linDir n x b
  ext j
  obtain ⟨x, s⟩ := (restrictionCoordinates n).surjective (Pi.single j 1)
  have := sum_mulVec_mul (restrictScalarsRat₂ n γ).1 (restrictionCoordinates n x) (linDir n b)
  rw [show (restrictScalarsRat₂ n γ).1 *ᵥ restrictionCoordinates n x = restrictionCoordinates n (γ.1 *ᵥ x) from resMatQ_restrictionCoordinates .., sum, dotProduct_mulVec, ← sum, s] at this
  simpa [Pi.single_apply, apply_ite Rat.cast] using this.symm

end Comparison

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]
  {ι : Type} [Finite ι] {ε : ℝ}

theorem model_in_linear_frame (𝓕 : Finer n) (two : 2 ≤ frank n) (r : (Fld n)ˣ)
    {g : GL (Fin n) 𝔸} {α : Fin n → 𝓞 (Fld n)}
    (lin : g ∈ linearGL n) (m : intDir α ∈ linearAt g) (z : intDir α ≠ 0) :
    ∃ γ : GL (Fin (frank n)) (Fld n), γ.det = r ∧
      (𝓕.pt (g * resGL n (global γ))).model (matrices L) =
        FarPoint.model (matrices L) ⟨g, intDir α⟩ := by
  obtain ⟨A, rA⟩ := exists_restrictScalarsGL_eq lin
  obtain ⟨γ, d, h⟩ := exists_model_det (matrices L) 𝓕 two r (g := g) (δ := 1) (A := A)
    (by rw [map_one, mul_one, rA]) m z
  rw [map_mul, rA] at h
  exact ⟨γ, d, h⟩

/-- A generic point supported on central frames with nonzero integral directions. -/
theorem central_generic :
    ∃ x : GenericPoint (matrices L) n, ∀ i, ∃ (t : ℝ) (α : Fin n → 𝓞 (Fld n)),
      (⟨shrink n t, intDir α⟩ : FarPoint n) = x.pt i ∧ intDir α ≠ 0 := by
  refine GenericPoint.exists_of_frequently (W := matrices L) (n := n) (P := fun y => ∃ (t : ℝ) (α : Fin n → 𝓞 (Fld n)),
      (⟨shrink n t, intDir α⟩ : FarPoint n) = y ∧ intDir α ≠ 0) ?_
  intro h
  obtain ⟨t, m⟩ := (tendsto_shrink_stableRecedingFilter.eventually (eventually_most (matrices L) h)).exists
  have nz : ∀ᶠ α in directions (shrink n t), α ≠ 0 :=
    (directions_site_ne (shrink n t) (t := 1) one_ne_zero).mono
      (q := (· ≠ 0)) (by rintro _ h rfl; simp [FarPoint.site] at h)
  obtain ⟨α, k, z⟩ := Far.exists_int (m.and nz)
  exact k ⟨t, α, rfl, z⟩

theorem good_eventually {X : (Sht (matrices L) n).Sub ι} {Y : FarPoint n → L.Sub ι}
    (v : Sht.HasValues X Y) (e : FarFormula L n ι) (p : 0 < ε) (near : Sht.gap X e < ε)
    {S : Set (GL (Fin n) 𝔸)} (s : S ∈ recedingFilter n) :
    ∀ᶠ x in generic (matrices L) n, x.α ∈ linearAt x.g ∧ (∀ γ, x.g * ratGL γ ∈ S) ∧
      e.gap (constants L).incl (x.model (matrices L)) (Y x) < ε ∧
      |irregularity (matrices L) e (x.model (matrices L))| < ε := by
  filter_upwards [eventually_isLinear _, (tendsto_lattice _).eventually (Eventually.recedingFilter_rat s),
    (v.tendsto e).eventually_lt_const near,
    Metric.tendsto_nhds.1 ((tendsto_count (matrices L) e.domain).add (tendsto_count _ e.kernel)) _ p]
    with x a b c d using ⟨a.2, b, c, d⟩

/-- The same upper bounds hold on any nonzero determinant fibre and on all
global points. Neither the two arguments nor the two approximants need agree. -/
theorem dist_le_of_det (two : 2 ≤ frank n) (r : (Fld n)ˣ)
    (C A : (Sht (matrices L) n).Sub ι) {B : ℝ}
    (h : ∀ U : GL (Fin (frank n)) (Fld n), U.det = r →
      dist C (Sht.act (matrices L) (resGL n (global U)) A) ≤ B)
    (γ : GL (Fin (frank n)) (Fld n)) :
    dist C (Sht.act (matrices L) (resGL n (global γ)) A) ≤ B := by
  obtain ⟨x, hx⟩ := central_generic (L := L) (n := n)
  obtain ⟨Y, vA, -⟩ := Sht.exists_values A
  obtain ⟨Z, vC, -⟩ := Sht.exists_values C
  have linγ := restrictScalarsGL_mem n (global γ)
  rw [← x.emb.isometry.dist_eq C _, vC.emb_eq x, vA.emb_act x linγ]
  apply le_of_forall_pos_le_add
  intro ε p
  have η : 0 < ε / 8 := by positivity
  obtain ⟨𝓕⟩ : Nonempty (Finer n) := inferInstance
  obtain ⟨e, near⟩ := Sht.exists_gap_lt C η
  obtain ⟨f, near'⟩ := Sht.exists_gap_lt A η
  obtain ⟨S, s, k⟩ := mixed_dist_le (matrices L) 𝓕 e f η
  refine dist_ultralimit_le ?_
  filter_upwards [x.tendsto.eventually (good_eventually vC e η near s),
    ((tendsto_generic_mul (matrices L) (inv_mem linγ)).comp x.tendsto).eventually
      (good_eventually vA f η near' s)] with i a b
  obtain ⟨t, α, eq, z⟩ := hx i
  simp only [Function.comp_apply, ← eq] at a b ⊢
  have lin := shrink_mem (n := n) t
  have lin' := mul_mem (inv_mem linγ) lin
  obtain ⟨U, dU, mU⟩ := model_in_linear_frame (L := L) 𝓕 two r lin a.1 z
  obtain ⟨V, dV, mV⟩ := model_in_linear_frame (L := L) 𝓕 two γ.det lin' b.1 z
  have aS := a.2.1 (restrictScalarsRat₂ n U)
  have bS := b.2.1 (restrictScalarsRat₂ n V)
  rw [← restrictScalarsGL_global] at aS bS
  have linU := mul_mem lin (restrictScalarsGL_mem n (global U))
  have linV := mul_mem lin' (restrictScalarsGL_mem n (global V))
  have D := k _ aS _ bS linU linV C A (Z ⟨shrink n t, intDir α⟩)
    (Y ⟨(resGL n (global γ))⁻¹ * shrink n t, intDir α⟩)
  rw [mU, mV] at D
  let ρ : GL (Fin (frank n)) (Fld n) →* GL (Fin n) 𝔸 := (resGL n).comp global
  obtain ⟨rel, det⟩ := relative_frame ρ GeneralLinearGroup.det
    (shrink n t) (shrink_comm t) γ U V dV
  simp only [ρ, MonoidHom.comp_apply] at rel
  have d : dist (Sht.act (matrices L) (shrink n t * resGL n (global U))⁻¹ C)
      (Sht.act (matrices L) ((resGL n (global γ))⁻¹ * shrink n t * resGL n (global V))⁻¹ A) ≤ B := by
    rw [← (Sht.act (matrices L) (shrink n t * resGL n (global U))).isometry.dist_eq,
      Sht.act_act_inv, Sht.act_act A linU (inv_mem linV), rel]
    exact h _ (det.trans dU)
  linarith [a.2.2.1, b.2.2.1, lt_of_abs_lt a.2.2.2, lt_of_abs_lt b.2.2.2]

/-- A global mover can be replaced on the same argument by a mover of
any chosen nonzero determinant. -/
theorem moved_of_det (two : 2 ≤ frank n) (r : (Fld n)ˣ)
    {X : (Sht (matrices L) n).Sub ι} {γ : GL (Fin (frank n)) (Fld n)}
    (m : Sht.act (matrices L) (resGL n (global γ)) X ≠ X) :
    ∃ U : GL (Fin (frank n)) (Fld n), U.det = r ∧
      Sht.act (matrices L) (resGL n (global U)) X ≠ X := by
  by_contra! all
  have d := dist_le_of_det two r X X (B := 0) (fun U h => by rw [all U h, dist_self]) γ
  exact m (dist_eq_zero.1 (le_antisymm d dist_nonneg)).symm

theorem global_det_one (two : 2 ≤ frank n) :
    ∃ (U : GL (Fin (frank n)) (Fld n)) (w : Pos) (l : Cond n), U.det = 1 ∧
      Sht.act (matrices L) (resGL n (global U)) (Sht.model (matrices L) n w l) ≠
        Sht.model (matrices L) n w l := by
  obtain ⟨γ, w, l, m⟩ := SquareShtukaNotes4.atomMoved (L := L) two
  obtain ⟨U, d, move⟩ := moved_of_det two 1 m
  exact ⟨U, w, l, d, move⟩

/-- The determinant-one existence question in ShtukaNotes, item 12. -/
theorem adelic_det_one (two : 2 ≤ frank n) :
    ∃ (g : GA (frank n) (Fld n)) (w : Pos) (l : Cond n), g.det = 1 ∧
      Sht.act (matrices L) (resGL n g) (Sht.model (matrices L) n w l) ≠
        Sht.model (matrices L) n w l := by
  obtain ⟨U, w, l, d, m⟩ := global_det_one (L := L) two
  exact ⟨global U, w, l, by rw [GeneralLinearGroup.map_det, d, map_one], m⟩

theorem exc_le_of_det (two : 2 ≤ frank n) (r : (Fld n)ˣ)
    (C A : (Sht (matrices L) n).Sub ι) {B : ℝ}
    (h : ∀ U : GL (Fin (frank n)) (Fld n), U.det = r →
      exc C (Sht.act (matrices L) (resGL n (global U)) A) ≤ B)
    (γ : GL (Fin (frank n)) (Fld n)) :
    exc C (Sht.act (matrices L) (resGL n (global γ)) A) ≤ B := by
  have eq (U : GL (Fin (frank n)) (Fld n)) :
      dist C (Sht.act (matrices L) (resGL n (global U)) A) =
        2 * exc C (Sht.act (matrices L) (resGL n (global U)) A) + rk A - rk C := by
    rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂,
        inf_comm (Sht.act (matrices L) (resGL n (global U)) A)]
    have a : rk (Sht.act (matrices L) (resGL n (global U)) A) = rk A := by simp
    linarith
  have d := dist_le_of_det two r C A (B := 2 * B + rk A - rk C)
    (fun U hU => by rw [eq U]; linarith [h U hU]) γ
  rw [eq] at d
  linarith

theorem isSquare_iff_det {Ω : Lin} [Tensor Ω] (two : 2 ≤ frank n)
    (r : (Fld n)ˣ) (y x : SitedFieldEmbedding (Sht (matrices L) n) Ω) :
    IsSquare y x ↔ SameFibre y x ∧
      ∀ {ι : Type} [Finite ι] (C A : (Sht (matrices L) n).Sub ι)
      (U : GL (Fin (frank n)) (Fld n)), U.det = r →
      exc C (Sht.act (matrices L) (resGL n (global U)) A) ≤ exc (x C) (y A) := by
  constructor
  · intro h
    exact ⟨h.same, fun {ι} _ C A U _ => h.le C A U⟩
  · rintro ⟨same, h⟩
    exact ⟨same, fun {ι} _ C A => exc_le_of_det two r C A (h C A)⟩

#print axioms dist_le_of_det
#print axioms global_det_one
#print axioms adelic_det_one
#print axioms isSquare_iff_det
end SpecialMover277
end

