/-
SPDX-License-Identifier: Apache-2.0
Written with AI assistance.
Row reduction adapted from constantterm/gln revision 9924a353,
GaussianModel/FormsAsCovers/ShtukaSquare/Density/Values.lean:27–33.
The prescribed determinant, central-frame and comparison arguments are new here.
-/
import Mathlib

noncomputable section
namespace SpecialMover277
open Matrix Filter Topology
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

section Matrix
variable {F : Type} [Field F] {k : ℕ}

/-- Normalize a nonzero row to any chosen standard row. -/
theorem normalizeRow {b : Fin k → F} (z : b ≠ 0) (a : Fin k) :
    ∃ γ : GL (Fin k) F, b ᵥ* γ.1 = Pi.single a 1 := by
  obtain ⟨j, z⟩ := Function.ne_iff.1 z
  let γ : GL (Fin k) F := .mkOfDetNeZero (((1 : Matrix (Fin k) (Fin k) F).updateRow j b).submatrix (Equiv.swap a j) id) <| by
    rw [det_permute, ← cramer_transpose_apply, transpose_one, cramer_one]
    exact mul_ne_zero ((Units.isUnit _).map (Int.castRingHom F)).ne_zero z
  have e : Pi.single a 1 ᵥ* γ.1 = b := by ext; simp [γ]
  exact ⟨γ⁻¹, by rw [← e, vecMul_vecMul, γ.mul_inv, vecMul_one]⟩

/-- Prescribing the determinant costs no freedom for dimension at least two.
The correction is on the right, on a coordinate other than a. -/
theorem normalizeRow_det (two : 2 ≤ k) {b : Fin k → F} (z : b ≠ 0)
    (a : Fin k) (r : Fˣ) :
    ∃ γ : GL (Fin k) F, γ.det = r ∧ b ᵥ* γ.1 = Pi.single a 1 := by
  letI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr two
  obtain ⟨j, ne⟩ := exists_ne a
  obtain ⟨U, e⟩ := normalizeRow z a
  let d : Fˣ := U.det⁻¹ * r
  let D : Matrix (Fin k) (Fin k) F := diagonal fun i => if i = j then (d : F) else 1
  have hd : D.det = (d : F) := by simp [D, det_diagonal]
  let V : GL (Fin k) F := .mkOfDetNeZero D (by rw [hd]; exact d.ne_zero)
  have detV : V.det = d := Units.ext hd
  refine ⟨U * V, by rw [map_mul, detV]; exact mul_inv_cancel_left _ _, ?_⟩
  change b ᵥ* (U.1 * D) = _
  rw [← vecMul_vecMul, e]
  ext i
  rw [show D = diagonal (fun i => if i = j then (d : F) else 1) from rfl, vecMul_diagonal]
  by_cases hi : i = a
  · subst i; simp [Ne.symm ne]
  · simp [hi]

end Matrix

/-- Comparison between two inversely relabeled frames. In the intended use
ρ(γ) = resGL(global γ) and g = shrink. -/
theorem inverse_frame {G H D : Type*} [Group G] [Group H] [Group D]
    {X : Type*} (act : H → X → X) (ρ : G →* H) (δ : G →* D)
    (x : X) (g : H) (cent : ∀ h, g * h = h * g)
    (fix : ∀ v : G, δ v = 1 → act (ρ v) x = x)
    (comp : ∀ v : G, act (g⁻¹ * ρ v) x = act g⁻¹ (act (ρ v) x))
    (γ U : G) (same : δ U = δ γ) :
    act ((ρ γ)⁻¹ * g * ρ U)⁻¹ x = act g⁻¹ x := by
  have special : δ (U⁻¹ * γ) = 1 := by rw [map_mul, map_inv, same, inv_mul_cancel]
  have order : ((ρ γ)⁻¹ * g * ρ U)⁻¹ = g⁻¹ * ρ (U⁻¹ * γ) := by
    rw [mul_assoc, cent (ρ U), ← mul_assoc, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, map_mul, map_inv]
  rw [order, comp, fix _ special]

/-- For independent normalizations U,V, the relative action has any prescribed
determinant, even when the initial test uses an arbitrary global γ. -/
theorem relative_frame {G H D : Type*} [Group G] [Group H] [Group D]
    (ρ : G →* H) (δ : G →* D) (g : H) (cent : ∀ h, g * h = h * g)
    (γ U V : G) (same : δ V = δ γ) :
    (g * ρ U) * ((ρ γ)⁻¹ * g * ρ V)⁻¹ = ρ (U * (V⁻¹ * γ)) ∧
      δ (U * (V⁻¹ * γ)) = δ U := by
  constructor
  · rw [mul_assoc (ρ γ)⁻¹, cent (ρ V), ← mul_assoc (ρ γ)⁻¹, cent (ρ U),
        _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_right,
        _root_.mul_inv_rev, inv_inv, map_mul, map_mul, map_inv]
  · rw [map_mul, map_mul, map_inv, same, inv_mul_cancel, mul_one]

/-- Passing the pointwise estimate through an arbitrary nontrivial filter.
The two representatives and all error terms may vary with the index. -/
theorem limit_of_comparison {I : Type*} {l : Filter I} [l.NeBot]
    {d : I → ℝ} {D B : ℝ} (lim : Tendsto d l (𝓝 D))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ e e' a a' b b' : ℝ,
      e < ε / 8 ∧ e' < ε / 8 ∧ |a| < ε / 8 ∧ |a'| < ε / 8 ∧ b < ε / 8 ∧ b' < ε / 8 ∧
      d i ≤ e + e' + a + a' + b + b' + B + 2*(ε / 8)) : D ≤ B := by
  apply le_of_forall_pos_le_add
  intro ε p
  refine le_of_tendsto lim ((h ε p).mono ?_)
  rintro i ⟨e, e', a, a', b, b', he, he', ha, ha', hb, hb', hd⟩
  linarith [lt_of_abs_lt ha, lt_of_abs_lt ha']

#print axioms limit_of_comparison
#print axioms relative_frame
#print axioms normalizeRow_det
#print axioms inverse_frame
end SpecialMover277
end
