import Depth
import Arithmetic
set_option maxHeartbeats 6000000
namespace Height11
open Matrix
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem trace_red (V : M ℤ_[5]) : (red V).trace = PadicInt.toZMod V.trace := by
  simp [red, Matrix.trace_fin_two]

theorem det_red (V : M ℤ_[5]) : (red V).det = PadicInt.toZMod V.det :=
  (RingHom.map_det _ _).symm

theorem shift_data (H : M ℤ_[5]) (h : H.trace=2) (d : H.det=11) :
    (H-1).trace=0 ∧ (H-1).det=10 := by
  rw [trace_fin_two] at h
  rw [det_fin_two] at d
  constructor
  · simp [trace_fin_two, Matrix.one_apply]
    linear_combination h
  · simp [det_fin_two, Matrix.one_apply]
    linear_combination d-h

theorem red_sep (A H : M ℤ_[5]) (a : A.trace= -4) (b : A.det=7)
    (h : H.trace=2) (d : H.det=11) : red A * red (H-1) ≠ red (H-1) * red A := by
  obtain ⟨ht,dt⟩ := shift_data H h d
  apply noncommute_mod5
  · rw [trace_red,a]
    simp only [map_neg,map_ofNat]
    decide
  · rw [det_red,b,map_ofNat]
    decide
  · rw [trace_red,ht,map_zero]
  · rw [det_red,dt,map_ofNat]
    decide
  · exact T_nonzero _ dt

theorem scalar_cancel (n : ℕ) {X Y : M ℤ_[5]} (h : (5^n:ℕ) • X = (5^n:ℕ) • Y) : X=Y := by
  ext i j
  have hh := congrArg (fun V : M ℤ_[5] => V i j) h
  change (5^n:ℕ) • X i j = (5^n:ℕ) • Y i j at hh
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (5:ℤ_[5])≠0)) hh

theorem exact_depth {R : Type*} [Ring R] (f : R →+* M ℤ_[5]) (inj : Function.Injective f)
    (A H : Rˣ) (a : (f (A:R)).trace= -4) (b : (f (A:R)).det=7)
    (h : (f (H:R)).trace=2) (d : (f (H:R)).det=11) (n : ℕ) :
    let U : Rˣ := H^(5^(n+1))
    (∃ D : R, (U:R)*(A:R)*(↑U⁻¹:R)-(A:R) = (5^(n+1):ℕ) • D) ∧
    ¬ (∃ D' : R, (U:R)*(A:R)*(↑U⁻¹:R)-(A:R) = (5^(n+2):ℕ) • D') := by
  dsimp only
  let T : R := (H:R)-1
  let F : R →+* M (ZMod 5) := red.comp f
  have hT : T^2 = -10 := inj (by
    obtain ⟨ht,dt⟩ := shift_data (f (H:R)) h d
    simpa only [T,map_sub,map_one,map_pow,map_neg,map_ofNat] using T_sq (f (H:R)-1) ht dt)
  have f5 : F 5 = 0 := by rw [map_ofNat]; ext i j; fin_cases i <;> fin_cases j <;> decide
  obtain ⟨C,hC,hred⟩ := power_lift F T hT f5 n
  let U : Rˣ := H^(5^(n+1))
  have hu : (U:R) = 1 + (5^(n+1):ℕ) • C := by
    simpa [U,T,add_sub_cancel] using hC
  let D : R := (C*(A:R)-(A:R)*C)*(↑U⁻¹:R)
  have he : (U:R)*(A:R)-(A:R)*(U:R) = (5^(n+1):ℕ) • (C*(A:R)-(A:R)*C) := by
    rw [hu]
    simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_sub]
    abel
  have hdiff : (U:R)*(A:R)*(↑U⁻¹:R)-(A:R) = (5^(n+1):ℕ) • D := by
    calc
      _ = ((U:R)*(A:R)-(A:R)*(U:R))*(↑U⁻¹:R) := by simp [sub_mul,mul_assoc]
      _ = _ := by rw [he,smul_mul_assoc]
  have hnon : F D ≠ 0 := by
    intro z
    have hprod : F D * F (U:R) = F C * F (A:R) - F (A:R)*F C := by
      simp only [D,map_mul,map_sub]
      rw [mul_assoc,← map_mul F (↑U⁻¹:R) (↑U:R),Units.inv_mul,map_one,mul_one]
    rw [z,zero_mul,hred] at hprod
    have ncomm := red_sep (f (A:R)) (f (H:R)) a b h d
    apply ncomm
    have eq := sub_eq_zero.mp hprod.symm
    simpa [F,T] using eq.symm
  constructor
  · exact ⟨D,hdiff⟩
  · rintro ⟨D',he'⟩
    change (U:R)*(A:R)*(↑U⁻¹:R)-(A:R) = _ at he'
    rw [hdiff,show 5^(n+2) = 5^(n+1)*5 by ring, mul_smul] at he'
    have hcancel := scalar_cancel (n+1) (by simpa only [map_nsmul] using congrArg f he')
    have heq : D=5 • D' := inj (by simpa only [map_nsmul] using hcancel)
    apply hnon
    rw [heq,map_nsmul,nsmul_eq_mul, ← map_natCast F]
    norm_num [f5]

#print axioms shift_data
#print axioms red_sep
#print axioms scalar_cancel
#print axioms exact_depth
end Height11
