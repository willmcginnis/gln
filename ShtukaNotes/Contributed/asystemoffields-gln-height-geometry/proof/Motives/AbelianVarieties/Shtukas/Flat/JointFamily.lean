/-
One finite family represents all three objective functions.
Prime atoms contribute to both factors. An extra rank tilt
on one side contributes the zero flag on the other side.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import Motives.AbelianVarieties.Shtukas.Flat.Degrees
import Motives.AbelianVarieties.Shtukas.Flat.TensorFlags

noncomputable section
namespace GaussianFoundations.Flat
open GaussianFoundations.Flag Lin.Sub

variable {L : Lin} [Sited L] [Complete L] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site}

def JointFamily (S : Set Site) (F : L.Sub ι → ℝ) (G : L.Sub κ → ℝ)
    (H : L.Sub (ι × κ) → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
    (y : Ω → Flag (L.Sub ι)) (z : Ω → Flag (L.Sub κ)),
    (∀ i, (y i).In (On S).Mem) ∧ (∀ i, (z i).In (On Sᶜ).Mem) ∧
    (∀ X, F X = ∑ i, (y i).meanOn X) ∧ (∀ Y, G Y = ∑ i, (z i).meanOn Y) ∧
    ∀ T, H T = ∑ i, (boxSum (y i) (z i)).meanOn T

theorem mean_weight {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α]
    (y : Flag α) (X : α) {c : ℝ} (p : 0 ≤ c) :
    (c • y).meanOn X = c * y.meanOn X := by
  rw [← pair_ind, pair_smul_left _ _ p, pair_ind]

set_option maxHeartbeats 600000 in
theorem from_primes (D : ι → Div) (E : κ → Div) (S : Set Site) :
    JointFamily (L := L) S (volumeOf D) (volumeOf E)
      (volumeOf fun p => D p.1 + E p.2) := by
  obtain ⟨Ω, f, c, v, p, e⟩ := atoms
    ((simple_family D).map₂ (simple_family E) Prod.mk rfl)
  let y (i : Ω) : Flag (L.Sub ι) := c i • coord (v i).1
  let z (i : Ω) : Flag (L.Sub κ) := c i • coord (v i).2
  have a (X : L.Sub ι) : volumeOf D X = ∑ i, (y i).meanOn X := by
    simp only [y, mean_weight _ _ (p _)]
    exact e (fun x => (coord x.1).meanOn X) (by change (coord 0).meanOn X = 0; simp)
  have b (Y : L.Sub κ) : volumeOf E Y = ∑ i, (z i).meanOn Y := by
    simp only [z, mean_weight _ _ (p _)]
    exact e (fun x => (coord x.2).meanOn Y) (by change (coord 0).meanOn Y = 0; simp)
  have d (T : L.Sub (ι × κ)) : volumeOf (fun q => D q.1 + E q.2) T =
      ∑ i, (boxSum (y i) (z i)).meanOn T := by
    simp only [y, z, boxSum_smul _ _ (p _), boxSum_coord, mean_weight _ _ (p _)]
    let g (x : (ι → ℝ) × (κ → ℝ)) : ℝ :=
      (coord (fun q : ι × κ => x.1 q.1 + x.2 q.2)).meanOn T
    have hg : g 0 = 0 := by
      change (coord (fun _ : ι × κ => (0 : ℝ) + 0)).meanOn T = 0
      rw [add_zero, coord_const]
      simp
    change _ = ∑ i, c i * g (v i)
    rw [← e g hg]
    exact MeasureTheory.integral_congr_ae (.of_forall fun _ => rfl)
  have iy (i : Ω) : (y i).In (On S).Mem :=
    In.smul (y := coord (v i).1) (fun _ => slice_class _ _ _) (isLat_class _) _
  have iz (i : Ω) : (z i).In (On Sᶜ).Mem :=
    In.smul (y := coord (v i).2) (fun _ => slice_class _ _ _) (isLat_class _) _
  refine ⟨Option Ω, inferInstance, inferInstance, fun i => i.elim 0 y,
    fun i => i.elim 0 z, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact (isLat_class _).zero
    · exact iy i
  · rintro (_ | i)
    · exact (isLat_class _).zero
    · exact iz i
  · intro X
    simpa [Fintype.sum_option] using a X
  · intro Y
    simpa [Fintype.sum_option] using b Y
  · intro T
    have k : boxSum (0 : Flag (L.Sub ι)) (0 : Flag (L.Sub κ)) = 0 := by simp [boxSum]
    simpa [Fintype.sum_option, k] using d T

variable {F : L.Sub ι → ℝ} {G : L.Sub κ → ℝ} {H : L.Sub (ι × κ) → ℝ}

theorem JointFamily.cons (e : JointFamily S F G H) {u : Flag (L.Sub ι)} {v : Flag (L.Sub κ)}
    (a : u.In (On S).Mem) (b : v.In (On Sᶜ).Mem) :
    JointFamily S (fun X => F X + u.meanOn X) (fun Y => G Y + v.meanOn Y)
      (fun T => H T + (boxSum u v).meanOn T) := by
  obtain ⟨Ω, f, _, y, z, iy, iz, ex, ey, et⟩ := e
  refine ⟨Option Ω, inferInstance, inferInstance, fun i => i.elim u y,
    fun i => i.elim v z, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact a
    · exact iy i
  · rintro (_ | i)
    · exact b
    · exact iz i
  · intro X
    simp [Fintype.sum_option, ex, add_comm]
  · intro Y
    simp [Fintype.sum_option, ey, add_comm]
  · intro T
    simp [Fintype.sum_option, et, add_comm]

theorem JointFamily.left (e : JointFamily S F G H) {A : L.Sub ι}
    (a : On S A) {c : ℝ} (p : 0 ≤ c) :
    JointFamily S (fun X => F X + c * rk (X ⊓ A)) G
      (fun T => H T + c * rk (T ⊓ A.left κ)) := by
  have m := e.cons (((isLat_class _).ind a).smul (isLat_class _) c)
    (v := c • 0) ((isLat_class _).zero.smul (isLat_class _) c)
  rw [show (fun Y => G Y + (c • (0 : Flag (L.Sub κ))).meanOn Y) = G by simp] at m
  simpa only [boxSum_smul _ _ p, boxSum_ind_left, mean_weight _ _ p, meanOn_ind,
    inf_comm A, inf_comm (A.left κ)] using m

theorem JointFamily.right (e : JointFamily S F G H) {A : L.Sub κ}
    (a : On Sᶜ A) {c : ℝ} (p : 0 ≤ c) :
    JointFamily S F (fun Y => G Y + c * rk (Y ⊓ A))
      (fun T => H T + c * rk (T ⊓ A.right ι)) := by
  have m := e.cons (u := c • 0) ((isLat_class _).zero.smul (isLat_class _) c)
    (((isLat_class _).ind a).smul (isLat_class _) c)
  rw [show (fun X => F X + (c • (0 : Flag (L.Sub ι))).meanOn X) = F by simp] at m
  simpa only [boxSum_smul _ _ p, boxSum_ind_right, mean_weight _ _ p, meanOn_ind,
    inf_comm A, inf_comm (A.right ι)] using m

end GaussianFoundations.Flat
