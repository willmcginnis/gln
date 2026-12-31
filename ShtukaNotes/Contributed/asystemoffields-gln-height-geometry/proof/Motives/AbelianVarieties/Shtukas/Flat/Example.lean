/-
An actual zero-height example, without assuming a base. We use
the existing ground theorem only to obtain the readings needed
for the Gaussian construction.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import Motives.AbelianVarieties.Shtukas.Flat.Gaussian
import Motives.AbelianVarieties.Shtukas.Flat.ZeroCategory
import GaussianModel.Foundations.SlidingFunctions.Curves.Main
import GaussianModel.FiniteCovers.Entropy.Existence

noncomputable section
namespace GaussianFoundations.Flat
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open FiniteCoverTheory.Entropy
open FiniteCoverTheory.Systems.Frame (generic)

theorem exists_registers :
    ∃ (L : Lin) (_ : World L) (C : Constants L), Nonempty (Gauss C) := by
  obtain ⟨L, _, _, _, _, _, d⟩ := SlidingFunctions.exists_ground
  have := d.large
  have := d.readings
  obtain ⟨u,inj,-⟩ := Site.exists_new (Reg × ℕ) Set.countable_empty
  obtain ⟨G, -⟩ := exists_gauss_allConstants₂ (L := L) ⟨u, inj⟩
  exact ⟨L, inferInstance, allConstants₂ L, ⟨G⟩⟩

/-- A Gaussian system in which every value of Generic.sub is neutral. -/
theorem exists_neutral_generic :
    ∃ (L : Lin) (_ : World L) (C : Constants L) (G : Gauss C),
      ∀ {Ω : Type} (X : (generic L).Space G Ω), Neutral (Generic.sub (G := G) X) := by
  obtain ⟨L, _, C, ⟨G⟩⟩ := exists_registers
  exact ⟨Geometry L, geometryWorld L, constants C, registers G, fun X => generic_neutral G X⟩

/-- The embedding in this example is the library's own insideGeneric. -/
theorem exists_zero_in :
    ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L)
      (Z : Zones L) (S : Sites Z.D) (C : Constants L) (G : Gauss C)
      (W : HeightedPlaceSystem) (I : W.In S),
      W.toSystem = ShtukaTheory.System.ofAlg ((generic L).system G) ∧
        ∀ {Ω : Type} (X : W.L Ω), W.ht X = 0 ∧ Neutral (I.sub X) := by
  obtain ⟨L, _, C, ⟨G⟩⟩ := exists_registers
  let J := insideGeneric (registers G)
  let W := ShtukaTheory.Model.world J (sites L)
  let I : W.In (sites L) := ShtukaTheory.Model.modelInCategory J (sites L)
  exact ⟨Geometry L, geometryWorld L, inferInstance, inferInstance,
    zones L, sites L, constants C, registers G, W, I, rfl, fun X =>
    ⟨(I.ht_eq X).trans (height_zero _), neutral _⟩⟩

end GaussianFoundations.Flat
