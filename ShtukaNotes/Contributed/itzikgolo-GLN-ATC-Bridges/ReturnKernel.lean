/- בס״ד
   Prime returns at positive depth.  Lean 4.34.1, Mathlib v4.34.1.
   Apache-2.0.  AI-assisted research.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open Filter Topology Real
namespace PrimeReturn
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Local distance D p r s t at thickness r. d is the global orbit distance.
    The native instance is in ThetaGLN. -/
structure Model where
  d : ℝ → ℝ → ℝ
  D : Nat.Primes → ℝ → ℝ → ℝ → ℝ
  B : ℝ
  C : ℝ
  b0 : 0 ≤ B
  c0 : 0 ≤ C
  shift (s t u : ℝ) : d (s+u) (t+u) = d s t
  symm (p r s t) : 0 < r → D p r s t = D p r t s
  tri (p r s t u) : 0 < r → D p r s u ≤ D p r s t + D p r t u
  le (p r s t) : 0 < r → D p r s t ≤ d s t
  mono (p r r' s t) : 0 < r → r ≤ r' → D p r s t ≤ D p r' s t
  liouville (p r s t) : 0 < r → r * (d s t - D p r s t) ≤ B * (exp s + exp t)
  congruent (h : ℝ) : 0 < h → ∀ᶠ p : Nat.Primes in cofinite, ∀ s : ℝ, ∀ j : ℕ,
    D p (h * exp s * log p) (s + j * log p) s ≤ C * h

theorem logpos (p : Nat.Primes) : 0 < log p := log_pos (mod_cast p.2.one_lt)
theorem logs : Tendsto (fun p : Nat.Primes => log p) cofinite atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite))

lemma rewind {a P r : ℝ} (ha : 0 < a) (hP : 0 < P) (hr : 0 < r) :
    ∃ m : ℕ, a * exp (-(m : ℝ) * P) ≤ r := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-log (r/a)/P)
  have h := (div_lt_iff₀ hP).1 hm
  refine ⟨m, ?_⟩
  rw [mul_comm, ← le_div_iff₀ ha]
  exact le_trans (exp_le_exp.mpr (by linarith : -(m : ℝ) * P ≤ log (r/a)))
    (exp_log (div_pos hr ha)).le

namespace Model
variable (M : Model) {p : Nat.Primes} {h r : ℝ}

/-- The only input concerning returns is an upper bound at exact periods. -/
def Good (p : Nat.Primes) (h : ℝ) : Prop :=
  ∀ s : ℝ, ∀ j : ℕ, M.D p (h * exp s * log p) (s + j * log p) s ≤ M.C * h

lemma jump (g : M.Good p h) (hr : 0 < r) (s : ℝ) (j : ℕ)
    (l : r ≤ h * exp s * log p) :
    M.D p r (s + j * log p) s ≤ M.C * h :=
  (M.mono p r _ _ _ hr l).trans (g s j)

lemma four {a b x y : ℝ} (hr : 0 < r) (hx : M.D p r a x ≤ M.C*h)
    (hy : M.D p r b y ≤ M.C*h) :
    |M.D p r a b - M.D p r x y| ≤ 2*M.C*h := by
  have A := M.tri p r a x b hr
  have B := M.tri p r x y b hr
  have C := M.tri p r x a y hr
  have D := M.tri p r a b y hr
  rw [M.symm p r y b hr] at B
  rw [M.symm p r x a hr] at C
  rw [abs_le]; constructor <;> linarith

/-- Rewind both times together to compare at an arbitrarily small depth.
    Only the lower bound is sensitive to a possible collapse on reduction. -/
theorem lower (hh : 0 < h) (g : M.Good p h) (hr : 0 < r) (s t : ℝ) (j k : ℕ)
    {e : ℝ} (budget : M.B * (exp s + exp t) ≤ e * (h * exp (min s t) * log p)) :
    M.d s t ≤ M.D p r (s + j * log p) (t + k * log p) + 2*M.C*h + e := by
  have hp := logpos p
  let a := h * exp (min s t) * log p
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨m, hm⟩ := rewind ha hp hr
  let u := -(m : ℝ) * log p
  let w := a * exp u
  have hw : 0 < w := mul_pos ha (exp_pos _)
  have wr : w ≤ r := hm
  have back (x : ℝ) (l : min s t ≤ x) (i : ℕ) :
      M.D p w (x + i * log p) (x + u) ≤ M.C*h := by
    have e : x + i * log p = x + u + ((i+m : ℕ) : ℝ) * log p := by
      dsimp [u]; push_cast; ring
    rw [e]; apply M.jump g hw
    rw [exp_add]
    calc
      w = h * (exp (min s t) * exp u) * log p := by dsimp [w,a]; ring
      _ ≤ _ := by gcongr
  have near := M.four hw (back s (min_le_left ..) j) (back t (min_le_right ..) k)
  have ll := M.liouville p w (s+u) (t+u) hw
  rw [M.shift, exp_add, exp_add] at ll
  have cost : M.d s t - M.D p w (s+u) (t+u) ≤ e := by
    apply le_of_mul_le_mul_left _ hw
    refine ll.trans ?_
    calc
      _ = M.B * (exp s + exp t) * exp u := by ring
      _ ≤ e * a * exp u := mul_le_mul_of_nonneg_right budget (exp_pos _).le
      _ = w * e := by dsimp [w]; ring
  linarith only [cost,(abs_le.mp near).1,M.mono p w r (s + j * log p) (t + k * log p) hw wr]

theorem upper (hh : 0 < h) (g : M.Good p h) (hr : 0 < r) (s t : ℝ) (j k : ℕ)
    (depth : r ≤ h * exp (min s t) * log p) :
    M.D p r (s + j * log p) (t + k * log p) ≤ M.d s t + 2*M.C*h := by
  have hp := logpos p
  have a := M.jump g hr s j (depth.trans (by gcongr; exact min_le_left ..))
  have b := M.jump g hr t k (depth.trans (by gcongr; exact min_le_right ..))
  linarith only [(abs_le.mp (M.four hr a b)).2,M.le p r s t hr]

lemma budget {s t R e : ℝ} (hh : 0 < h) (he : 0 < e)
    (span : |s-t| ≤ R) (big : 2*M.B*exp R / (e*h) ≤ log p) :
    M.B * (exp s + exp t) ≤ e * (h * exp (min s t) * log p) := by
  have a : exp s ≤ exp R * exp (min s t) := by
    rw [← exp_add, exp_le_exp]; rcases abs_le.mp span with ⟨l,u⟩
    cases le_total s t with
    | inl h => rw [min_eq_left h]; linarith
    | inr h => rw [min_eq_right h]; linarith
  have b : exp t ≤ exp R * exp (min s t) := by
    rw [← exp_add, exp_le_exp]; rcases abs_le.mp span with ⟨l,u⟩
    cases le_total s t with
    | inl h => rw [min_eq_left h]; linarith
    | inr h => rw [min_eq_right h]; linarith
  have v := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos he hh)).mp big) (exp_pos (min s t)).le
  linarith only [mul_le_mul_of_nonneg_left (add_le_add a b) M.b0,v]

/-- Pairwise phase recovery, uniform in both winding numbers, base time,
    and all positive depths up to a fixed small proportion of the period. -/
def Recovers : Prop := ∀ R ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s t : ℝ, |s-t| ≤ R → ∀ j k : ℕ, ∀ r : ℝ,
      0 < r → r ≤ h * exp (min s t) * log p →
      |M.D p r (s + j * log p) (t + k * log p) - M.d s t| < ε

theorem recovers : M.Recovers := by
  intro R ε pos
  let e := ε / 3
  have he : 0 < e := by unfold e; positivity
  have hc := M.c0
  let h := e/(2*M.C+1)
  have hh : 0 < h := by dsimp [h]; positivity
  have small : 2*M.C*h < e := by
    have eq : h * (2*M.C+1) = e := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨h,hh,?_⟩
  filter_upwards [M.congruent h hh,logs.eventually_ge_atTop (2*M.B*exp R/(e*h))] with p g big
  intro s t span j k r hr depth
  have lo := M.lower hh g hr s t j k (M.budget hh he span big)
  have hi := M.upper hh g hr s t j k depth
  rw [abs_lt]; dsimp [e] at *; constructor <;> linarith

end Model
end PrimeReturn
#print axioms PrimeReturn.Model.recovers
