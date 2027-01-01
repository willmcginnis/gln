/- בס״ד
   Return tests directly in twist notation. Apache-2.0.
-/
import Circle
open Filter Topology Real
noncomputable section
namespace PrimeReturn
set_option autoImplicit false
set_option maxHeartbeats 700000

/-- At a fixed bundle all depths in (0,1] work. No summability hypothesis. -/
def perturbed (t : ℝ) (δ : P → ℝ) (j : P → ℕ) (r : P → ℝ)
    (bd : ∃ R : ℝ, ∀ᶠ p in cofinite, |δ p| ≤ R)
    (depth : ∀ p, 0 < r p ∧ r p ≤ 1) : Test where
  s p := t + δ p
  t _ := t
  j := j
  k _ := 0
  r := r
  bound := by simpa only [add_sub_cancel_left] using bd
  shallow h hh := by
    obtain ⟨R,b⟩ := bd
    have pos : 0 < h * exp (t-|R|) := mul_pos hh (exp_pos _)
    filter_upwards [b,logs.eventually_ge_atTop (1 / (h * exp (t-|R|)))] with p hp big
    refine ⟨(depth p).1,(depth p).2.trans ?_⟩
    have l : t-|R| ≤ min (t+δ p) t :=
      le_min (by linarith [(abs_le.mp hp).1,le_abs_self R]) (sub_le_self _ (abs_nonneg _))
    have v := (div_le_iff₀ pos).mp big
    rw [mul_comm] at v
    have lp := logpos p
    exact v.trans (by gcongr)

namespace Model
variable (M : Model)

theorem twists_iff (sep : M.Separates) (t : ℝ) (δ : P → ℝ) (j : P → ℕ) (r : P → ℝ)
    (bd : ∃ R : ℝ, ∀ᶠ p in cofinite, |δ p| ≤ R)
    (depth : ∀ p, 0 < r p ∧ r p ≤ 1) :
    Tendsto (fun p => M.D p (r p) (t + (δ p + j p * log p)) t) cofinite (𝓝 0)
      ↔ Tendsto δ cofinite (𝓝 0) := by
  have H := M.detects sep (perturbed t δ j r bd depth)
  unfold readout Test.res at H
  simpa only [perturbed,add_sub_cancel_left,Nat.cast_zero,zero_mul,add_zero,add_assoc] using H

/-- Even a fixed positive depth works, and the windings are unbounded. -/
theorem exact_periods (sep : M.Separates) (t : ℝ) (j : P → ℕ) :
    Tendsto (fun p => M.D p 1 (t + j p * log p) t) cofinite (𝓝 0) := by
  simpa only [zero_add] using
    (M.twists_iff sep t (fun _ => 0) j (fun _ => 1)
      ⟨0,.of_forall fun _ => (abs_zero.le)⟩ (fun _ => ⟨one_pos,le_rfl⟩)).mpr tendsto_const_nhds

theorem persistent (sep : M.Separates) {ξ : ℝ} (ne : ξ ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ p : P in cofinite, ∀ t : ℝ, ∀ r : ℝ, 0 < r →
      b ≤ M.D p r (t+ξ) t := by
  obtain ⟨b,hb,h⟩ := M.no_false_returns sep |ξ| |ξ| (abs_pos.mpr ne)
  refine ⟨b,hb,?_⟩
  filter_upwards [h] with p h t r hr
  have e : |t+ξ-t| = |ξ| := by rw [add_sub_cancel_left]
  simpa only [Nat.cast_zero,zero_mul,add_zero] using h (t+ξ) t e.le e.ge 0 0 r hr

end Model
end PrimeReturn
#print axioms PrimeReturn.Model.twists_iff
#print axioms PrimeReturn.Model.persistent
