/- בס״ד
   Explicit moving times and a separating control in native GLn notation.
   Apache-2.0. AI-assisted.
-/
import Questions
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers
open Filter Topology Real
noncomputable section
namespace PrimeReturn.GLN
set_option autoImplicit false
variable {L : Lin} [World L] [Reductions L] {Z : Flow} (Θ : Integers.Theta L) (N : Above Θ Z)
def times (p : P) : ℝ := (log p)⁻¹ + (p.val : ℝ) * log p
lemma times_pos (p : P) : 0 < times p := by
  have h := logpos p
  unfold times
  positivity

theorem moving (t : ℝ) :
    (∀ p : P, N.act (Z.real (times p)) (Θ.A t) ≠ Θ.A t) ∧
    Tendsto (fun p : P => distAt (Θ.primes.div p)
      (N.act (Z.real (times p)) (Θ.A t)) (Θ.A t)) cofinite (𝓝 0) := by
  obtain ⟨_,_,mv,criterion⟩ := answer289 Θ N t
  have small : Tendsto (fun p : P => (log p)⁻¹) cofinite (𝓝 0) :=
    tendsto_inv_atTop_zero.comp logs
  have bd : ∀ᶠ p : P in cofinite, |(log p)⁻¹| ≤ 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp small) 1 one_pos] with p hp
    rw [Real.dist_eq,sub_zero] at hp
    exact hp.le
  refine ⟨fun p => mv _ (times_pos p).ne',?_⟩
  have a := (criterion _ (fun p => p.val) (fun _ => 1)
    ⟨1,bd⟩ (fun _ => ⟨one_pos,le_rfl⟩)).mpr small
  simpa only [times,one_smul] using a

include N in
theorem separated_control (t : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ p : P in cofinite, ∀ r : ℝ, 0 < r →
      b ≤ distAt (r • Θ.primes.div p) (Θ.A (t + (1 + p.val * log p))) (Θ.A t) := by
  obtain ⟨b,hb,h⟩ := (model Θ N).no_false_returns (separates Θ N) 1 1 one_pos
  refine ⟨b,hb,?_⟩
  filter_upwards [h] with p h r hr
  have e : |t+1-t| = 1 := by simp
  have a := h (t+1) t e.le e.ge p.val 0 r hr
  rw [Nat.cast_zero,zero_mul,add_zero,add_assoc] at a
  exact a

end PrimeReturn.GLN
#print axioms PrimeReturn.GLN.moving
#print axioms PrimeReturn.GLN.separated_control
