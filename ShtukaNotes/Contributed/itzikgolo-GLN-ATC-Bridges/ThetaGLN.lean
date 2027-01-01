/- בס״ד
   Native GLn adapter. No assumption of a faithful real action or injective family.
   9924a353, Lean 4.34.1. Apache-2.0.
-/
import Circle
import GaussianModel.Foundations.Sheaves.Reduction.Defs
import GaussianModel.Foundations.Sheaves.Reduction.Length
import GaussianModel.Foundations.Statement.Codes

noncomputable section
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers
open Filter Topology Real
namespace PrimeReturn.GLN
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
variable {L : Lin} [World L] {Z : Flow} (Θ : Integers.Theta L) (N : Above Θ Z)

lemma theta_mem (s : ℝ) : Θ.field (Θ.A s) :=
  SubField.sup_right (SubField.mem_iSup s (SubField.single_self _))

lemma move (u t : ℝ) : N.act (Z.real u) (Θ.A t) = Θ.A (t+u) := by
  rw [N.act_theta, Z.pos_real]

include N in
theorem shift (s t u : ℝ) : dist (Θ.A (s+u)) (Θ.A (t+u)) = dist (Θ.A s) (Θ.A t) := by
  rw [← move Θ N u s,← move Θ N u t]
  exact (N.act (Z.real u)).toPartialRankEmbedding.dist_eq (N.le (theta_mem Θ s)) (N.le (theta_mem Θ t))

include N in
theorem ht_pos (t : ℝ) : 0 < ht (Θ.A t) := by
  have h := (Θ.ht_le.choose_spec t).1
  refine lt_of_le_of_ne (ht_nonneg h) fun e => ?_
  have eq (s : ℝ) : Θ.A s = Θ.A t := by
    have r := N.act.const (X := Θ.A t) (Z.real (s-t)) ⟨h,e.symm⟩
    rwa [move Θ N,add_sub_cancel] at r
  obtain ⟨x,y,ne⟩ := Θ.exists_ne
  exact ne ((eq x).trans (eq y).symm)

include N in
theorem distinct (x y : ℝ) (lt : x < y) : Θ.A x ≠ Θ.A y := by
  intro eq
  let P := y-x
  have hP : 0 < P := sub_pos.mpr lt
  have back (v : ℝ) : Θ.A (v-P) = Θ.A v := by
    have a := congrArg (fun X : L.Sub Unit => N.act (Z.real (v-y)) X) eq
    rw [move Θ N,move Θ N,add_sub_cancel] at a
    rwa [show x + (v-y) = v-P by unfold P; ring] at a
  have steps (m : ℕ) : Θ.A (x + -(m:ℝ)*P) = Θ.A x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show x + -((m+1:ℕ):ℝ)*P = (x + -(m:ℝ)*P)-P by push_cast; ring,back,ih]
  have pos := ht_pos Θ N x
  let K := Θ.ht_le.choose
  have a : 0 < (|K|+1)*exp x := by positivity
  obtain ⟨m,hm⟩ := rewind a hP (half_pos pos)
  have b : ht (Θ.A (x + -(m:ℝ)*P)) ≤ K * exp (x + -(m:ℝ)*P) :=
    (Θ.ht_le.choose_spec _).2
  rw [steps,exp_add] at b
  have z := mul_le_mul_of_nonneg_right (show K ≤ |K|+1 by linarith [le_abs_self K])
    (mul_pos (exp_pos x) (exp_pos (-(m:ℝ)*P))).le
  linarith only [z,b,hm,pos]

include N in
theorem injective : Function.Injective Θ.A := by
  intro x y e
  exact le_antisymm (not_lt.mp fun h => distinct Θ N y x h e.symm)
    (not_lt.mp fun h => distinct Θ N x y h e)

theorem posdiv (p : P) {r : ℝ} (hr : 0 < r) : PosDiv (r • Θ.primes.div p) :=
  PosDiv.smul ⟨Θ.primes.div_nonneg p,by rw [Θ.primes.divisorDegree_div]; exact one_pos⟩ hr

variable [Reductions L]

def model (N : Above Θ Z) : Model where
  d s t := dist (Θ.A s) (Θ.A t)
  D p r s t := distAt (r • Θ.primes.div p) (Θ.A s) (Θ.A t)
  B := 2 * |Θ.ht_le.choose|
  C := |Θ.congruent.choose|
  b0 := by positivity
  c0 := abs_nonneg _
  shift := shift Θ N
  symm p _ _ _ hr := distAt_comm (posdiv Θ p hr) _ _
  tri p _ _ _ _ hr := distAt_triangle (posdiv Θ p hr) _ _ _
  le p _ _ _ hr := distAt_le_dist (posdiv Θ p hr) _ _
  mono p _ _ _ _ hr l := distAt_smul_mono _ _ (Θ.primes.div_nonneg p) hr l
  liouville p r s t hr := by
    have a := Θ.ht_le.choose_spec s
    have b := Θ.ht_le.choose_spec t
    have d := distAt_liouville (posdiv Θ p hr).nonneg a.1 b.1
    rw [map_smul,Θ.primes.divisorDegree_div,smul_eq_mul,mul_one] at d
    have bound (x : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self Θ.ht_le.choose) (exp_pos x).le
    linarith only [a.2,b.2,d,bound s,bound t]
  congruent h hh := by
    filter_upwards [Θ.congruent.choose_spec h hh] with p hp s j
    by_cases e : j = 0
    · have a := logpos p
      have b := posdiv Θ p (show 0 < h * exp s * log p by positivity)
      rw [e,Nat.cast_zero,zero_mul,add_zero,distAt_self b]
      exact mul_nonneg (abs_nonneg _) hh.le
    · exact (hp s j (Nat.one_le_iff_ne_zero.mpr e)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) hh.le)

theorem separates : (model Θ N).Separates where
  cont := Θ.uniformContinuous.continuous.dist continuous_const
  zero := dist_self _
  pos _x hx := dist_pos.mpr (fun e => hx (injective Θ N e))

include N in
theorem agreement (T : Test) :
    Tendsto (fun p => distAt (T.r p • Θ.primes.div p)
      (Θ.A (T.s p + T.j p * log p)) (Θ.A (T.t p + T.k p * log p))) cofinite (𝓝 0)
    ↔ Tendsto T.circle cofinite (𝓝 0) :=
  (model Θ N).prime_circle (separates Θ N) T

/- Native product measurement with equal depth. The bundle lives over L.
    This does not posit a World on the two-factor ambient field. -/
include N in
theorem product_test (A B : Test) (same : A.r = B.r) :
    Tendsto (fun p => distAt (A.r p • Θ.primes.div p)
      ((Θ.A (A.s p + A.j p * log p)).prod (Θ.A (B.s p + B.j p * log p)))
      ((Θ.A (A.t p + A.k p * log p)).prod (Θ.A (B.t p + B.k p * log p)))) cofinite (𝓝 0)
    ↔ Tendsto A.circle cofinite (𝓝 0) ∧ Tendsto B.circle cofinite (𝓝 0) := by
  rw [A.circle_iff,B.circle_iff,← (model Θ N).detects_both (separates Θ N) A B]
  apply tendsto_congr'
  filter_upwards [A.shallow 1 one_pos] with p hp
  have d := posdiv Θ p hp.1
  simp only [Model.joint,Model.readout,model,← same,distAt_prod d,abs_of_nonneg (distAt_nonneg d _ _)]

end PrimeReturn.GLN
#print axioms PrimeReturn.GLN.injective
#print axioms PrimeReturn.GLN.agreement
#print axioms PrimeReturn.GLN.product_test
