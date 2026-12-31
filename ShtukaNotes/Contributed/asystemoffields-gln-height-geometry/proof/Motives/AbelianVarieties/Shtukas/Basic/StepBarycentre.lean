/-
For a finite weighted sum of flag pairings, a supporting flag
touches the sum on *every* step. The steps give the greatest
maximizers of the corresponding rank objectives, including at jumps.

Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import Motives.AbelianVarieties.Shtukas.Basic.StepDeficit

noncomputable section
namespace ShtukaTheory.StepDeficit
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Filter Set

variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]
  {Q : GaussianFoundations.Flag α → ℝ} {B : GaussianFoundations.Flag α}

theorem greatest (B : GaussianFoundations.Flag α) (t : ℝ) (X : α)
    (h : value B t (B t) ≤ value B t X) : X ≤ B t := by
  refine ge_of_tendsto (B.tendsto_lt t)
    (eventually_nhdsWithin_of_forall fun u (l : u < t) => ?_)
  have a := maximal B u (X ⊔ B u)
  have b := supermodular B u X (B u)
  have c := maximal B t (X ⊓ B u)
  have e : rk X ≤ rk (X ⊓ B u) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr l)
    unfold value at *
    linarith only [h, a, b, c]
  exact inf_eq_left.mp (eq_of_le_of_rk_le inf_le_left e)

structure Supports (Q : GaussianFoundations.Flag α → ℝ) (B : GaussianFoundations.Flag α) : Prop where
  le (z) : Q z ≤ pair B z
  equality : Q B = pair B B

namespace Supports

theorem unique {C : GaussianFoundations.Flag α} (h : Supports Q B) (k : Supports Q C) : B = C := by
  apply eq_of_le_pair
  have a := h.le C
  have b := k.le B
  rw [k.equality, pair_self] at a
  rw [h.equality, pair_self, Flag.pair_comm C] at b
  linarith only [a, b]

/-- The layer integrands differ by a nonnegative function of integral
zero. Left continuity upgrades the resulting almost everywhere statement
to one at every cut, with the original endpoint convention. -/
theorem contact (h : Supports Q B) {ι : Type*} (F : Finset ι)
    (a : ι → ℝ) (y : ι → GaussianFoundations.Flag α)
    (e : ∀ z, Q z = ∑ i ∈ F, a i * pair (y i) z) :
    ∀ t, Q (ind (B t)) = B.meanOn (B t) := by
  have m : (∑ i ∈ F, a i * (y i).mean) = B.mean := by
    apply le_antisymm
    · simpa only [e, pair_const_right, one_mul] using h.le (.const 1)
    · simpa only [e, pair_const_right, neg_one_mul, mul_neg, Finset.sum_neg_distrib,
        neg_le_neg_iff] using h.le (.const (-1))
  have s := Integrates.sum F (fun i => (integrates_pair (y i) B).mul (a i))
  have g : Integrates (fun t => Q (ind (B t)) - if t ≤ 0 then B.mean else 0) (Q B) := by
    refine s.congr (fun t => ?_) (e _).symm
    split_ifs <;> simp only [e, pair_ind, mul_sub, Finset.sum_sub_distrib, m, sub_zero]
  refine B.in_of_ae (P := fun X => Q (ind X) = B.meanOn X) (isClosed_eq ?_ B.continuous_meanOn) ?_
  · simp only [e, pair_ind]
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul (Flag.continuous_meanOn _)
  have i := g.ae_eq (integrates_pair B B) (fun t =>
    sub_le_sub (by simpa only [pair_ind] using h.le (ind (B t))) le_rfl) h.equality.ge
  exact i.mono fun t p => sub_left_inj.mp p

end Supports

structure Contacts (Q : GaussianFoundations.Flag α → ℝ) (B : GaussianFoundations.Flag α) : Prop extends Supports Q B where
  step (t) : Q (ind (B t)) = B.meanOn (B t)

namespace Contacts

theorem maximal (h : Contacts Q B) (t : ℝ) (X : α) :
    Q (ind X) - t * rk X ≤ Q (ind (B t)) - t * rk (B t) := by
  rw [h.step]
  have i := h.le (ind X)
  rw [pair_ind] at i
  exact (sub_le_sub i (le_refl (t * rk X))).trans (StepDeficit.maximal B t X)

theorem greatest (h : Contacts Q B) (t : ℝ) (X : α)
    (e : Q (ind (B t)) - t * rk (B t) ≤ Q (ind X) - t * rk X) : X ≤ B t := by
  rw [h.step] at e
  have i := h.le (ind X)
  rw [pair_ind] at i
  exact StepDeficit.greatest B t X (e.trans (sub_le_sub i (le_refl (t * rk X))))

end Contacts
end ShtukaTheory.StepDeficit
