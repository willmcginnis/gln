import Order
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
namespace Height11
open Matrix
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
theorem no_eigen (A : M ℚ_[5]) (t : A.trace= -4) (d : A.det=7) (v : V)
    (hv : v ≠ 0) (z : ℚ_[5]) (e : A *ᵥ v = z • v) : False := by
  have eq : (A-z • 1) *ᵥ v=0 := by simp [sub_mulVec,smul_mulVec,e]
  have hdet := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv,eq⟩
  rw [Matrix.trace_fin_two] at t
  rw [Matrix.det_fin_two] at d hdet
  simp [Matrix.one_apply] at hdet
  apply no_sq_padic (z+2)
  linear_combination hdet-d+z*t

variable {G : Type*} [Group G] (P : G →* M ℤ_[5])
theorem semisimple (g : G) (a : (P g).trace= -4) (b : (P g).det=7) :
    (rep P).IsSemisimpleRepresentation := by
  constructor
  intro W
  by_cases hbot : W.toSubmodule = ⊥
  · have eq : W = ⊥ := Subrepresentation.toSubmodule_injective hbot
    rw [eq]
    exact ⟨⊤,isCompl_bot_top⟩
  by_cases htop : W.toSubmodule = ⊤
  · have eq : W = ⊤ := Subrepresentation.toSubmodule_injective htop
    rw [eq]
    exact ⟨⊥,isCompl_top_bot⟩
  exfalso
  obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have suble : ℚ_[5] ∙ v ≤ W.toSubmodule := Submodule.span_le.2 (by simpa using hv)
  have r1 := Submodule.finrank_mono suble
  rw [finrank_span_singleton ne] at r1
  have r2 := Submodule.finrank_lt htop
  have dim : Module.finrank ℚ_[5] V = 2 := by simp [V]
  rw [dim] at r2
  have rank : Module.finrank ℚ_[5] W.toSubmodule = 1 := by omega
  have span : W.toSubmodule = ℚ_[5] ∙ v := (Submodule.eq_of_le_of_finrank_le suble (by rw [rank,finrank_span_singleton ne])).symm
  have hm := W.apply_mem_toSubmodule g hv
  rw [span] at hm
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hm
  let A : M ℚ_[5] := (P g).map (algebraMap ℤ_[5] ℚ_[5])
  have tr : A.trace = -4 := by
    dsimp [A]
    rw [← AddMonoidHom.map_trace,a,map_neg,map_ofNat]
  have de : A.det = 7 := by
    change ((algebraMap ℤ_[5] ℚ_[5]).mapMatrix (P g)).det = 7
    rw [← RingHom.map_det,b,map_ofNat]
  apply no_eigen A tr de v ne z
  exact hz.symm

#print axioms no_eigen
#print axioms semisimple
end Height11
