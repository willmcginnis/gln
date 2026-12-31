/-
A stability estimate for a step of a flag. At a cut t with little
rank variation in a window of radius a, any close competitor for
the supporting functional is close in rank distance. No continuity
of the flag in the cut parameter is assumed.

Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import GaussianModel.Foundations.Motives.Ramps.Means

noncomputable section
namespace ShtukaTheory.StepDeficit
open GaussianFoundations GaussianFoundations.Motives.RampLaws

variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

def value (y : GaussianFoundations.Flag α) (t : ℝ) (X : α) := y.meanOn X - t * rk X

def drop (y : GaussianFoundations.Flag α) (a t : ℝ) := rk (y (t-a)) - rk (y (t+a))

theorem maximal (y : GaussianFoundations.Flag α) (t : ℝ) (X : α) : value y t X ≤ value y t (y t) := by
  have h := meanOn_sub_le y 0 t (bot_le (a := X))
  simp only [Flag.meanOn_bot, Flag.meanOn_zero, rk_bot] at h
  unfold value
  rw [meanOn_apply_eq_mul_rk_add_excess]
  linarith

theorem supermodular (y : GaussianFoundations.Flag α) (t : ℝ) (X Y : α) :
    value y t X + value y t Y ≤ value y t (X ⊔ Y) + value y t (X ⊓ Y) := by
  unfold value
  linarith only [meanOn_supermodular y X Y,
    congrArg (t * ·) (rk_sup_add_inf X Y)]

/-- At a jump the rank drop term is necessary. -/
theorem distance (y : GaussianFoundations.Flag α) (a t : ℝ) (X : α) :
    a * (dist X (y t) - drop y a t) ≤ value y t (y t) - value y t X := by
  have i (Z : α) : a * (rk (y (t+a)) - rk Z) ≤ value y t (y t) - value y t Z := by
    have l := maximal y (t+a) Z
    have r := maximal y t (y (t+a))
    unfold value at *
    linarith only [l, r]
  have j (Z : α) : a * (rk Z - rk (y (t-a))) ≤ value y t (y t) - value y t Z := by
    have l := maximal y (t-a) Z
    have r := maximal y t (y (t-a))
    unfold value at *
    linarith only [l, r]
  rw [dist_eq_rk, drop]
  linarith only [i (X ⊓ y t), j (X ⊔ y t), supermodular y t X (y t)]

theorem drop_nonneg (y : GaussianFoundations.Flag α) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : 0 ≤ drop y a t :=
  sub_nonneg.mpr (rk_mono (y.antitone (by linarith)))

theorem integrates_drop (y : GaussianFoundations.Flag α) (one : rk (⊤ : α) = 1) (a : ℝ) :
    Flag.Integrates (drop y a) (2 * a) := by
  refine (Flag.integrates_rk_sub (y.shift a) (y.shift (-a))).congr ?_ ?_
  · intro t
    simp only [drop, Flag.shift_apply, sub_neg_eq_add]
  simp only [Flag.mean_shift, one]
  ring

end ShtukaTheory.StepDeficit
