import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option maxSynthPendingDepth 20
namespace Height11

section Ring
variable {R : Type*} [Ring R]

theorem binom5 (x : R) : (1+x)^5 = 1+5*x+10*x^2+10*x^3+5*x^4+x^5 := by
  noncomm_ring

theorem initial (T : R) (h : T^2 = -10) :
    (1+T)^5 = 1 + 5*(80+T) := by
  have h3 : T^3 = -10*T := by rw [pow_succ, h]
  have h4 : T^4 = 100 := by rw [show (4:ℕ)=2*2 by decide, pow_mul,h]; norm_num
  have h5 : T^5 = 100*T := by rw [pow_succ,h4]
  rw [binom5,h,h3,h4,h5]
  noncomm_ring <;> norm_num

theorem step (d : ℕ) (C : R) :
    (1+(5*d) • C)^5 =
    1 + (25*d) • (C + 5 • ((2*d) • C^2 + (10*d^2) • C^3 + (25*d^3) • C^4 + (25*d^4) • C^5)) := by
  calc
    _ = 1+5 • ((5*d) • C)+10 • (((5*d) • C)^2)+10 • (((5*d) • C)^3)+5 • (((5*d) • C)^4)+(((5*d) • C)^5) := by
      simpa only [nsmul_eq_mul, Nat.cast_ofNat] using binom5 ((5*d) • C)
    _ = _ := by
      simp only [smul_pow, smul_smul, smul_add]
      module

variable {S : Type*} [Ring S] (f : R →+* S)

theorem power_lift (T : R) (h : T^2 = -10) (hf : f 5 = 0) :
    ∀ n : ℕ, ∃ C : R, (1+T)^(5^(n+1)) = 1+ (5^(n+1):ℕ) • C ∧ f C = f T := by
  intro n
  induction n with
  | zero =>
    refine ⟨80+T, ?_, ?_⟩
    · simpa only [Nat.zero_add,pow_one,nsmul_eq_mul,Nat.cast_ofNat] using initial T h
    · have h80 : f 80 = 0 := by
        rw [show (80:R)=5*16 by norm_num,map_mul,hf,zero_mul]
      simp [h80]
  | succ n ih =>
    obtain ⟨C,hC,hred⟩ := ih
    let Q := (2*5^n) • C^2 + (10*(5^n)^2) • C^3 + (25*(5^n)^3) • C^4 + (25*(5^n)^4) • C^5
    refine ⟨C+5 • Q, ?_, ?_⟩
    · calc
        (1+T)^(5^(n+1+1)) = ((1+T)^(5^(n+1)))^5 := by rw [← pow_mul,pow_succ (5:ℕ)]
        _ = (1+(5*5^n) • C)^5 := by rw [hC,show 5^(n+1)=5*5^n by ring]
        _ = _ := by simpa only [Q,show 5^(n+1+1)=25*5^n by ring] using step (5^n) C
    · simp [Q, map_nsmul,nsmul_eq_mul, ← map_natCast f,hf,hred]

end Ring

open Matrix
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev M (k : Type*) := Matrix (Fin 2) (Fin 2) k

-- Finite check on the six free entries; kernel reduction.
def testB (a b c t u v : ZMod 5) : Bool := decide (
  a*(1-a)-b*c=2 → -t*t-u*v=0 → (t≠0 ∨ u≠0 ∨ v≠0) →
    b*v-u*c ≠ 0 ∨ (2*a-1)*u-2*t*b ≠ 0 ∨ 2*c*t+(1-2*a)*v ≠ 0)
theorem test_all : ∀ a t : ZMod 5, ∀ x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5,
    testB a x.1 x.2.1 t x.2.2.1 x.2.2.2 = true := by
  intro a t
  fin_cases a <;> fin_cases t <;> decide
theorem finite_separation (a b c t u v : ZMod 5) :
    a*(1-a)-b*c=2 → -t*t-u*v=0 → (t≠0 ∨ u≠0 ∨ v≠0) →
    b*v-u*c ≠ 0 ∨ (2*a-1)*u-2*t*b ≠ 0 ∨ 2*c*t+(1-2*a)*v ≠ 0 :=
  of_decide_eq_true (test_all a t (b,c,u,v))

theorem noncommute_mod5 (A T : M (ZMod 5)) (ha : A.trace=1) (da : A.det=2)
    (ht : T.trace=0) (dt : T.det=0) (nt : T≠0) : A*T≠T*A := by
  have ha' : A 1 1=1-A 0 0 := by rw [trace_fin_two] at ha; linear_combination ha
  have ht' : T 1 1= -T 0 0 := by rw [trace_fin_two] at ht; linear_combination ht
  have da' : A 0 0*(1-A 0 0)-A 0 1*A 1 0=2 := by rw [det_fin_two,ha'] at da; exact da
  have dt' : -T 0 0*T 0 0-T 0 1*T 1 0=0 := by rw [det_fin_two,ht'] at dt; linear_combination dt
  have nt' : T 0 0≠0 ∨ T 0 1≠0 ∨ T 1 0≠0 := by
    by_contra! h
    apply nt
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h.1,h.2.1,h.2.2,ht']
  intro e
  have eq00 := congrArg (fun x:M (ZMod 5) => x 0 0) e
  have eq01 := congrArg (fun x:M (ZMod 5) => x 0 1) e
  have eq10 := congrArg (fun x:M (ZMod 5) => x 1 0) e
  simp only [mul_apply, Fin.sum_univ_two,ha',ht'] at eq00 eq01 eq10
  rcases finite_separation _ _ _ _ _ _ da' dt' nt' with h|h|h
  · exact h (by linear_combination eq00)
  · exact h (by linear_combination eq01)
  · exact h (by linear_combination eq10)

noncomputable def red : M ℤ_[5] →+* M (ZMod 5) := (PadicInt.toZMod : ℤ_[5] →+* ZMod 5).mapMatrix

theorem mod5_zero_dvd (x : ℤ_[5]) (h : PadicInt.toZMod x = 0) : (5:ℤ_[5]) ∣ x := by
  have hx : x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[5] →+* ZMod 5) := h
  rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at hx
  exact hx

theorem not_dvd_ten : ¬ (25:ℤ_[5]) ∣ 10 := by
  rintro ⟨x,hx⟩
  have h := congrArg (PadicInt.toZModPow (p:=5) 2) hx
  simp only [map_mul,map_ofNat] at h
  have h0 : (25 : ZMod (5^2)) = 0 := by decide
  have h1 : (10 : ZMod (5^2)) ≠ 0 := by decide
  exact h1 (by simpa [h0] using h)

theorem T_nonzero (T : M ℤ_[5]) (dt : T.det=10) : red T≠0 := by
  intro h
  have hdiv (i j : Fin 2) : (5:ℤ_[5]) ∣ T i j := mod5_zero_dvd _ (congrArg (fun x : M (ZMod 5) => x i j) h)
  choose U hU using hdiv
  apply not_dvd_ten
  refine ⟨(U 0 0*U 1 1-U 0 1*U 1 0), ?_⟩
  rw [← dt,det_fin_two,hU 0 0,hU 0 1,hU 1 0,hU 1 1]
  ring

theorem T_sq (T : M ℤ_[5]) (ht : T.trace=0) (dt : T.det=10) :
    T^2 = -10 := by
  rw [trace_fin_two] at ht
  rw [det_fin_two] at dt
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]
  · linear_combination (T 0 0)*ht-dt
  · linear_combination (T 0 1)*ht
  · linear_combination (T 1 0)*ht
  · linear_combination (T 1 1)*ht-dt

#print axioms initial
#print axioms step
#print axioms power_lift
#print axioms test_all
#print axioms finite_separation
#print axioms noncommute_mod5
#print axioms T_nonzero
#print axioms T_sq
end Height11
