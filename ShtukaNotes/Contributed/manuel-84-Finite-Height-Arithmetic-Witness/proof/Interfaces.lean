import Semisimple
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
namespace Height11
open Matrix
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {G : Type*} [Group G] (P : G →* M ℤ_[5])

theorem trace_rep (g : G) : LinearMap.trace ℚ_[5] V (rep P g) =
    algebraMap ℤ_[5] ℚ_[5] (P g).trace := by
  change LinearMap.trace ℚ_[5] V ((P g).map (algebraMap ℤ_[5] ℚ_[5])).toLin' = _
  rw [Matrix.trace_toLin'_eq, AddMonoidHom.map_trace]

-- The conclusion is the exact body of the original IsContinuous.
theorem continuous_rep [TopologicalSpace G] (hc : Continuous P) (v : V) (l : V →ₗ[ℚ_[5]] ℚ_[5]) :
    Continuous fun σ => l (rep P σ v) := by
  apply l.continuous_of_finiteDimensional.comp
  change Continuous fun σ => ((P σ).map (algebraMap ℤ_[5] ℚ_[5])) *ᵥ v
  apply continuous_pi
  intro i
  simp only [mulVec, dotProduct, Matrix.map_apply]
  apply continuous_finsetSum
  intro j hj
  apply Continuous.mul _ continuous_const
  exact continuous_subtype_val.comp ((continuous_apply j).comp ((continuous_apply i).comp hc))

-- Exact body of SmallTrace; no assumption about a relative ℓ-adic basis.
theorem small_trace (g : G) (a : ℤ) (q : ℕ) (qt : 0 < q)
    (ht : (P g).trace = a) (bound : a^2 ≤ 4*q) :
    ∃ b : ℤ, LinearMap.trace ℚ_[5] V (rep P g) = b ∧ |(b:ℝ)| ≤ 2*(q:ℝ) := by
  refine ⟨a,?_,?_⟩
  · rw [trace_rep,ht,map_intCast]
  · have hb : (a:ℝ)^2 ≤ 4*(q:ℝ) := by exact_mod_cast bound
    have q1 : (1:ℝ) ≤ q := by exact_mod_cast qt
    have aq : (a:ℝ)^2 ≤ (2*(q:ℝ))^2 := by nlinarith
    rwa [← sq_abs, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 2*(q:ℝ)), abs_abs] at aq

-- Explicit relative conjugates in the original adjoin order.
theorem conjugate_depth (g h : G) (a : (P g).trace= -4) (b : (P g).det=7)
    (c : (P h).trace=2) (d : (P h).det=11) (n : ℕ) :
    let k := h^(5^(n+1))
    let diff := orderMonoidHom P (k*g*k⁻¹) - orderMonoidHom P g
    (∃ D : order P, diff=(5^(n+1):ℤ_[5]) • D) ∧
    ¬ (∃ D' : order P, diff=(5^(n+2):ℤ_[5]) • D') := by
  let Uhom := (orderMonoidHom P).toHomUnits
  have e (x : G) : (Uhom x : order P) = orderMonoidHom P x := rfl
  dsimp only
  simp_rw [← e]
  simp only [map_mul,map_pow,map_inv,Units.val_mul]
  exact exact_spanned P g h a b c d n

#print axioms trace_rep
#print axioms continuous_rep
#print axioms small_trace
#print axioms conjugate_depth
end Height11
