import Exact
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Irreducible

set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
namespace Height11
open Matrix
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev V := Fin 2 → ℚ_[5]
noncomputable def matEmbed : M ℤ_[5] →ₐ[ℤ_[5]] Module.End ℚ_[5] V :=
  ((Matrix.toLinAlgEquiv' : M ℚ_[5] ≃ₐ[ℚ_[5]] Module.End ℚ_[5] V).toAlgHom.restrictScalars ℤ_[5]).comp
    ((Algebra.ofId ℤ_[5] ℚ_[5]).mapMatrix)

theorem matEmbed_injective : Function.Injective matEmbed := by
  intro X Y h
  have ee : X.map (algebraMap ℤ_[5] ℚ_[5]) = Y.map (algebraMap ℤ_[5] ℚ_[5]) :=
    Matrix.toLinAlgEquiv'.injective h
  ext i j
  exact Subtype.val_injective (congrArg (fun x:M ℚ_[5] => x i j) ee)

variable {G : Type*} [Group G] (P : G →* M ℤ_[5])
noncomputable def rep : Representation ℚ_[5] G V := matEmbed.toMonoidHom.comp P

noncomputable abbrev integralOrder := Algebra.adjoin ℤ_[5] (Set.range P)
-- Exact body of the original Spanned applied to rep P.
noncomputable abbrev order := Algebra.adjoin ℤ_[5] (Set.range (rep P))

theorem map_order : (integralOrder P).map matEmbed = order P := by
  rw [← Algebra.adjoin_image]
  congr 1
  exact (Set.range_comp matEmbed P).symm

noncomputable def orderEquiv : integralOrder P ≃ₐ[ℤ_[5]] order P :=
  (Subalgebra.equivMapOfInjective _ matEmbed matEmbed_injective).trans
    (Subalgebra.equivOfEq _ _ (map_order P))

theorem orderEquiv_coe (x : integralOrder P) : (orderEquiv P x : Module.End ℚ_[5] V) = matEmbed x.1 := rfl

noncomputable def back : order P →+* M ℤ_[5] :=
  (integralOrder P).val.toRingHom.comp (orderEquiv P).symm.toRingHom

theorem back_injective : Function.Injective (back P) := Subtype.val_injective.comp (orderEquiv P).symm.injective

noncomputable def orderMonoidHom : G →* order P where
  toFun g := ⟨rep P g, Algebra.subset_adjoin ⟨g,rfl⟩⟩
  map_one' := Subtype.ext (map_one (rep P))
  map_mul' g h := Subtype.ext (map_mul (rep P) g h)

noncomputable def orderUnit (g : G) : (order P)ˣ := (orderMonoidHom P).toHomUnits g

theorem back_P (g:G) : back P (orderUnit P g : order P) = P g := by
  let X : integralOrder P := ⟨P g,Algebra.subset_adjoin ⟨g,rfl⟩⟩
  have eq : orderEquiv P X = (orderUnit P g : order P) := Subtype.ext (orderEquiv_coe P X)
  change ((orderEquiv P).symm (orderUnit P g : order P)).1 = P g
  rw [← eq,AlgEquiv.symm_apply_apply]

theorem exact_spanned (g h : G) (a : (P g).trace= -4) (b : (P g).det=7)
    (c : (P h).trace=2) (d : (P h).det=11) (n : ℕ) :
    let U : (order P)ˣ := (orderUnit P h)^(5^(n+1))
    let diff := (U:order P)*(orderUnit P g:order P)*(↑U⁻¹:order P) - (orderUnit P g:order P)
    (∃ D : order P, diff = (5^(n+1):ℤ_[5]) • D) ∧
    ¬ (∃ D' : order P, diff = (5^(n+2):ℤ_[5]) • D') := by
  dsimp only
  have ee := exact_depth (R:=order P) (back P) (back_injective P) (orderUnit P g) (orderUnit P h)
    (by rw [back_P]; exact a) (by rw [back_P]; exact b)
    (by rw [back_P]; exact c) (by rw [back_P]; exact d) n
  have sm (k : ℕ) (D : order P) : (5:ℤ_[5])^k • D = (5^k:ℕ) • D := by
    rw [← Nat.cast_ofNat (R:=ℤ_[5]) (n:=5),← Nat.cast_pow,Nat.cast_smul_eq_nsmul]
  simp_rw [sm]
  exact ee

#print axioms matEmbed_injective
#print axioms map_order
#print axioms back_injective
#print axioms back_P
#print axioms exact_spanned
end Height11
