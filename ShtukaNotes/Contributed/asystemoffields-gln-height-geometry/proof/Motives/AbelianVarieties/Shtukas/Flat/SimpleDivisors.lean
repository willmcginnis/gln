/-
Divisors in the zero-height world are the simple prime functions.
An arbitrary finite family admits one common, finite formula for
integration of *all* functions of its values that vanish at zero.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import GaussianModel.Foundations.Defs.TensorSubobjectAxioms
import Motives.AbelianVarieties.Shtukas.Basic.Measure

noncomputable section
namespace GaussianFoundations.Flat
open ShtukaTheory MeasureTheory Set

def group : Submodule ℝ (AlgebraicPrime → ℝ) where
  carrier := {f | AlgebraicPrime.Simple f}
  zero_mem' := .zero
  add_mem' := fun h k => AlgebraicPrime.Simple.add h k
  smul_mem' := fun c _ h => AlgebraicPrime.Simple.const_mul h c

abbrev divisors : Divisors where
  P := AlgebraicPrime
  group := group
  sup_mem := fun h k => AlgebraicPrime.Simple.map₂ h k (· ⊔ ·) (sup_idem _)
  degree :=
    { toFun := fun f => ∫ v, f.1 v
      map_add' := fun f g => integral_add (AlgebraicPrime.Simple.integrable f.2)
        (AlgebraicPrime.Simple.integrable g.2)
      map_smul' := fun _ _ => integral_const_mul .. }
  degree_nonneg := fun _ h => integral_nonneg h

abbrev Div := divisors.group

theorem simple (D : Div) : AlgebraicPrime.Simple D.val := D.property

theorem simple_family {ι : Type} [Finite ι] (D : ι → Div) :
    AlgebraicPrime.Simple fun v => fun i => (D i).val v := by
  let := Fintype.ofFinite ι
  choose S s using fun i => (simple (D i)).supp
  refine ⟨.pi fun i => (simple _).loc, Finset.univ.biUnion S, fun v hv => ?_⟩
  exact funext fun i => s i v fun k => hv (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, k⟩)

theorem atoms {α : Type} [Zero α] {u : AlgebraicPrime → α} (h : AlgebraicPrime.Simple u) :
    ∃ (Ω : Type) (_ : Fintype Ω) (c : Ω → ℝ) (v : Ω → α),
      (∀ i, 0 ≤ c i) ∧ ∀ f : α → ℝ, f 0 = 0 →
        (∫ ω, f (u ω)) = ∑ i, c i * f (v i) := by
  classical
  let : Fintype (range u) := h.finite_range.fintype
  let a (i : range u) (x : α) : ℝ := if x = i.val ∧ x ≠ 0 then 1 else 0
  have ha (i : range u) : Integrable fun ω => a i (u ω) :=
    (h.map (a i) (by simp [a])).integrable
  refine ⟨range u, inferInstance, fun i => ∫ ω, a i (u ω), Subtype.val,
    fun i => integral_nonneg (fun _ => by simp [a]; split <;> simp), fun f z => ?_⟩
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => (ha i).mul_const _)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => ?_
  let j : range u := ⟨u ω, mem_range_self _⟩
  dsimp only
  rw [Finset.sum_eq_single j]
  · by_cases e : u ω = 0 <;> simp [a, j, e, z]
  · intro i _ hi
    have ne : u ω ≠ i.val := fun p => hi (Subtype.ext p.symm)
    simp [a, ne]
  · simp

end GaussianFoundations.Flat
