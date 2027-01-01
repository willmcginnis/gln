/- בס״ד
   Instantiate the Above and Reductions inputs with GLn's own constructions.
   Apache-2.0. AI-assisted.
-/
import Examples
import GaussianModel.Foundations.Integers.ThetaCode
open GaussianFoundations GaussianFoundations.Integers
open Filter Topology Real
noncomputable section
namespace PrimeReturn.GLN
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
variable {L : Lin} [World L] [pn : PrimeNumbers] (Θ : Integers.Theta L)

include pn in
theorem canonical (t : ℝ) :
    (∀ u : ℝ, u ≠ 0 → Θ.A (t+u) ≠ Θ.A t) ∧
    ∀ (δ : P → ℝ) (j : P → ℕ) (r : P → ℝ),
      (∃ R : ℝ, ∀ᶠ p in cofinite, |δ p| ≤ R) →
      (∀ p, 0 < r p ∧ r p ≤ 1) →
      (Tendsto (fun p => distAt (r p • Θ.primes.div p)
        (Θ.A (t+(δ p + j p * log p))) (Θ.A t)) cofinite (𝓝 0)
        ↔ Tendsto δ cofinite (𝓝 0)) := by
  obtain ⟨_,_,mv,h⟩ := answer289 Θ Θ.cover.toAbove t
  unfold Agreement at h
  simp only [move] at mv h
  exact ⟨mv,h⟩

include pn in
theorem canonical_fixed_time {ξ : ℝ} (ne : ξ ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ p : P in cofinite, ∀ t : ℝ, ∀ r : ℝ, 0 < r →
      b ≤ distAt (r • Θ.primes.div p) (Θ.A (t+ξ)) (Θ.A t) := by
  simpa only [move] using obstruction Θ Θ.cover.toAbove ne

end PrimeReturn.GLN
#print axioms PrimeReturn.GLN.canonical
#print axioms PrimeReturn.GLN.canonical_fixed_time
