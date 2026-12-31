/-
An exact slope law for every finite sum of means. This suffices for
the full subquotient axioms, via the library's FreeC4 reduction.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import Motives.AbelianVarieties.Shtukas.Flat.JointTilts
import GaussianModel.Foundations.LargeExtensions.Splitting.FreeObjectsToBundles

noncomputable section
namespace GaussianFoundations.Flat
open GaussianFoundations.Flag Splitting MeasureTheory UnitRank

attribute [local instance] degrees

variable {L : Lin} [Tensor L] [Complete L] {ι κ : Type} [Finite ι] [Finite κ]
  {t : Tilt (L.Sub ι)} {u : Tilt (L.Sub κ)}

section
variable [Nonempty ι] {Ω : Type} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

omit [Complete L] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem sum_normalize (y : Ω → Flag (L.Sub ι)) (X : UnitRank L ι) (w : ℝ) :
    (∑ i, (y i).meanOn (raw X)) + w * rk (raw X) =
    Nat.card ι * ((∑ i, ((y i).map down).meanOn X) + w * rk X) := by
  rw [mul_add, Finset.mul_sum, rk_raw]
  simp only [mean_raw]
  ring

theorem hasSlopes_of_sum {D : ι → Div} {y : Ω → Flag (L.Sub ι)}
    (h : ∀ X, t.deg D X = ∑ i, (y i).meanOn X) :
    t.HasSlopes D (slopes y) := by
  let z := fun i => (y i).map down
  let B := sumBary z
  have k (X : UnitRank L ι) (w : ℝ) :
      t.deg D (raw X) - t.deg D ⊥ + w * (rk (raw X) - rk (⊥ : L.Sub ι)) =
        Nat.card ι * ((∑ i, (z i).meanOn X) + w * rk X) := by
    rw [Tilt.deg_bot, rk_bot, sub_zero, sub_zero, h]
    exact sum_normalize y X w
  refine ⟨?_, ?_, fun w => ?_⟩
  · refine ⟨?_⟩
    rw [slopes, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  · exact B.integrable.smul_measure (by simp)
  rw [slopes, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
  apply le_antisymm
  · apply (t.hn D).h0_le whole
    intro X _ _ _
    rw [← raw_down X, k]
    exact mul_le_mul_of_nonneg_left (sumBary_bound z w (down X)) (card_pos ι).le
  · have e := (t.hn D).le_h0 whole (x := raw (B (-w))) trivial bot_le le_top w
    rw [k, show B = sumBary z from rfl, sumBary_optimal] at e
    exact e

end

omit [Complete L] in
theorem hasSlopes_empty [IsEmpty ι] (t : Tilt (L.Sub ι)) (D : ι → Div) :
    t.HasSlopes D 0 := by
  refine ⟨inferInstance, by simp, fun w => ?_⟩
  have q : (⊤ : L.Sub ι) = ⊥ := rk_eq_zero.mp (by simp)
  rw [integral_zero_measure]
  unfold Tilt.h0
  rw [q]
  exact (t.hn D).h0_self Bdl.bot w

theorem free (L : Lin) [Tensor L] [Complete L] : FreeC4 L := by
  intro ι κ _ _ D E S t u a b
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨0, u.law E, hasSlopes_empty t D, Tilt.hasSlopes_iff.mpr rfl, by
      rw [Measure.zero_conv]; exact hasSlopes_empty ..⟩
  rcases isEmpty_or_nonempty κ with k | k
  · exact ⟨t.law D, 0, Tilt.hasSlopes_iff.mpr rfl, hasSlopes_empty u E, by
      rw [Measure.conv_zero]; exact hasSlopes_empty ..⟩
  obtain ⟨Ω, f, o, y, z, iy, iz, ex, ey, et⟩ := joint_tilts D E a b
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  exact ⟨slopes y, slopes z, hasSlopes_of_sum ex, hasSlopes_of_sum ey, by
    rw [← slopes_boxSum iy iz]
    exact hasSlopes_of_sum et⟩

end GaussianFoundations.Flat
