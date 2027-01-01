/- בס״ד
   The phase distance of the scalar prime circle. Apache-2.0.
-/
import Phase

noncomputable section
open Filter Topology Real
namespace PrimeReturn
set_option autoImplicit false

def phaseDist (P x y : ℝ) : ℝ := sInf (Set.range fun m : ℤ => |x - y - m*P|)

theorem nearest (s t P : ℝ) (j k : ℕ) (span : 2*|s-t| ≤ P) :
    phaseDist P (s+j*P) (t+k*P) = |s-t| := by
  have hp : 0 ≤ P := le_trans (by positivity) span
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨(j:ℤ) - k, ?_⟩
    push_cast; congr 1; ring
  · rintro _ ⟨m,rfl⟩
    rcases lt_trichotomy m ((j:ℤ)-k) with less|eq|more
    · have l : (m:ℝ) + 1 ≤ (j:ℝ)-k := by exact_mod_cast (show m+1 ≤ (j:ℤ)-k by omega)
      apply le_trans _ (le_abs_self _)
      linarith [neg_le_abs (s-t),mul_le_mul_of_nonneg_right l hp]
    · rw [eq]; push_cast; apply le_of_eq; congr 1; ring
    · have l : (j:ℝ)-k + 1 ≤ m := by exact_mod_cast (show (j:ℤ)-k+1 ≤ m by omega)
      apply le_trans _ (neg_le_abs _)
      linarith [le_abs_self (s-t),mul_le_mul_of_nonneg_right l hp]

def Test.circle (T : Test) (p : P) :=
  phaseDist (log p) (T.s p + T.j p * log p) (T.t p + T.k p * log p)

theorem Test.circle_iff (T : Test) :
    Tendsto T.circle cofinite (𝓝 0) ↔ Tendsto T.res cofinite (𝓝 0) := by
  obtain ⟨R,b⟩ := T.bound
  have e : T.circle =ᶠ[cofinite] fun p => |T.res p| := by
    filter_upwards [b,logs.eventually_ge_atTop (2*R)] with p hp h
    exact nearest _ _ _ _ _ (le_trans (by gcongr) h)
  rw [tendsto_congr' e]
  constructor
  · intro a
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [a.eventually_lt_const he] with p hp
    rw [Real.dist_eq,sub_zero]; exact hp
  · intro a; simpa using a.abs

theorem Model.prime_circle (M : Model) (sep : M.Separates) (T : Test) :
    Tendsto (M.readout T) cofinite (𝓝 0) ↔ Tendsto T.circle cofinite (𝓝 0) :=
  (M.detects sep T).trans T.circle_iff.symm

/-- No upper cutoff on the depths is needed to *exclude* a spurious return. -/
theorem Model.no_false_returns (M : Model) (sep : M.Separates) (R ε : ℝ) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ p : P in cofinite, ∀ s t : ℝ, |s-t| ≤ R → ε ≤ |s-t| →
      ∀ j k : ℕ, ∀ r : ℝ, 0 < r →
      b ≤ M.D p r (s + j * log p) (t + k * log p) := by
  obtain ⟨b,hb,away⟩ := M.separates_away sep R ε he
  obtain ⟨h,hh,good⟩ := M.recovers R (b/2) (by positivity)
  refine ⟨b/2,by positivity,?_⟩
  filter_upwards [good] with p hp s t span far j k r hr
  have hl := logpos p
  let w := min r (h * exp (min s t) * log p)
  have hw : 0 < w := lt_min hr (by positivity)
  have low := (abs_lt.mp (hp s t span j k w hw (min_le_right ..))).1
  have l : b ≤ M.d s t := by
    have a := away (s-t) span far
    unfold profile at a
    rwa [← M.shift _ _ t,sub_add_cancel,zero_add] at a
  exact le_trans (by linarith only [low,l]) (M.mono p w r (s+j*log p) (t+k*log p) hw (min_le_left ..))

end PrimeReturn
#print axioms PrimeReturn.Model.prime_circle
#print axioms PrimeReturn.Model.no_false_returns
