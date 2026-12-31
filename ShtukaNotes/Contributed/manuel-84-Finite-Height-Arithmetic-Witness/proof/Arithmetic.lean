import Mathlib.Tactic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Padics.RingHoms

set_option maxHeartbeats 6000000
namespace Height11

def E (R : Type*) [Ring R] : WeierstrassCurve R := ⟨0,0,0,-1,1⟩

theorem E_disc : (E ℤ).Δ = -368 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]

theorem E_disc_rat : (E ℚ).Δ = -368 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]

theorem E_7 : Nat.card (E (ZMod 7)).toAffine.Point = 12 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  letI : (E (ZMod 7)).IsElliptic := ⟨by
    rw [isUnit_iff_ne_zero]
    decide⟩
  have h : ∀ xy : ZMod 7 × ZMod 7, (E (ZMod 7)).toAffine.Equation xy.1 xy.2 ↔ xy.2^2 = xy.1^3-xy.1+1 := by
    intro xy
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [E, sub_eq_add_neg]
  let e := (E (ZMod 7)).toAffine.pointEquiv.trans (Equiv.subtypeEquivProp (by ext xy; exact h xy)).optionCongr
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

theorem E_11 : Nat.card (E (ZMod 11)).toAffine.Point = 10 := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  letI : (E (ZMod 11)).IsElliptic := ⟨by
    rw [isUnit_iff_ne_zero]
    decide⟩
  have h : ∀ xy : ZMod 11 × ZMod 11, (E (ZMod 11)).toAffine.Equation xy.1 xy.2 ↔ xy.2^2 = xy.1^3-xy.1+1 := by
    intro xy
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [E, sub_eq_add_neg]
  let e := (E (ZMod 11)).toAffine.pointEquiv.trans (Equiv.subtypeEquivProp (by ext xy; exact h xy)).optionCongr
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem no_sq_mod5 : ∀ a : ZMod 5, a^2 ≠ -3 := by decide

theorem no_sq_padic : ∀ a : ℚ_[5], a^2 ≠ -3 := by
  intro a h
  have hn : ‖a‖ ^ 2 = 1 := by
    rw [← norm_pow,h]
    rw [norm_neg]
    exact (Padic.norm_natCast_eq_one_iff (p:=5) (n:=3)).2 (by decide)
  have hle : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a]
  let b : ℤ_[5] := ⟨a,hle⟩
  have hb : b^2 = -3 := by
    apply Subtype.ext
    exact h
  have hb' := congrArg (PadicInt.toZMod : ℤ_[5] →+* ZMod 5) hb
  apply no_sq_mod5 (PadicInt.toZMod b)
  simpa only [map_pow,map_neg,map_ofNat] using hb'

#print axioms E_disc
#print axioms E_disc_rat
#print axioms E_7
#print axioms E_11
#print axioms no_sq_mod5
#print axioms no_sq_padic
end Height11
