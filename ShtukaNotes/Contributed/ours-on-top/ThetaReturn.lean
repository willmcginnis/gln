import ShtukaNotes.FlowBundles
import Canonical

/-! Ours, on top of itzikgolo's `PrimeReturn.GLN.canonical` and `canonical_fixed_time` (GLN-ATC-Bridges,
Apache-2.0): the same two statements written with the `LegBundle.defect` of `FlowBundles.lean`. -/

noncomputable section
namespace AbsoluteShtukaNotes2
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far

variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n]

namespace LegBundle

/-- Along windows around multiples of `log p`, at thickness in `(0, 1]`, the defect of the theta bundle
tends to zero exactly when the bounded perturbation does. -/
theorem theta_defect_tendsto_iff (t : ℝ) (δ : Nat.Primes → ℝ) (j : Nat.Primes → ℕ) (r : Nat.Primes → ℝ)
    (bd : ∃ R : ℝ, ∀ᶠ p in cofinite, |δ p| ≤ R) (hr : ∀ p, 0 < r p ∧ r p ≤ 1) :
    Tendsto (fun p : Nat.Primes => (theta L n t).defect (r p • (thetaCode L).primes.div p) (δ p + j p * Real.log p))
      cofinite (𝓝 0) ↔ Tendsto δ cofinite (𝓝 0) := by
  have h := (PrimeReturn.GLN.canonical (thetaCode L) t).2 δ j r bd hr
  simp only [defect, theta_twist]
  exact h

/-- At a fixed nonzero time the defect of every theta bundle is bounded below, at every positive
thickness, for all but finitely many primes. -/
theorem theta_defect_ge {ξ : ℝ} (ne : ξ ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ p : Nat.Primes in cofinite, ∀ t r : ℝ, 0 < r →
      b ≤ (theta L n t).defect (r • (thetaCode L).primes.div p) ξ := by
  obtain ⟨b, hb, h⟩ := PrimeReturn.GLN.canonical_fixed_time (thetaCode L) ne
  refine ⟨b, hb, h.mono fun p hp t r hr => ?_⟩
  simp only [defect, theta_twist]
  exact hp t r hr

end LegBundle
end AbsoluteShtukaNotes2
#print axioms AbsoluteShtukaNotes2.LegBundle.theta_defect_tendsto_iff
#print axioms AbsoluteShtukaNotes2.LegBundle.theta_defect_ge
