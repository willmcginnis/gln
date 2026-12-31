/-
A tensor of two coordinate flags is a coordinate flag on pairs.
After normalization the barycentres of two independent families
give the correct product law, with both dimension factors restored.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import Motives.AbelianVarieties.Shtukas.Flat.Coordinates
import Motives.AbelianVarieties.Shtukas.Flat.Factors
import Motives.AbelianVarieties.Shtukas.Flat.SumBary

noncomputable section
namespace GaussianFoundations.Flat
open GaussianFoundations.Flag Lin.Sub MeasureTheory

variable {L : Lin} {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]

section
variable [Ranked L]

def leftMap (κ : Type) [Finite κ] : Flag.Map (L.Sub ι) (L.Sub (ι × κ)) :=
  .ofScale (left κ) (fun _ _ h _ h' => mem_left.mpr fun k => h (mem_left.mp h' k))
    (by ext; simp) (Nat.card κ) (fun _ => rk_left _)

def rightMap (ι : Type) [Finite ι] : Flag.Map (L.Sub κ) (L.Sub (ι × κ)) :=
  .ofScale (right ι) (fun _ _ h _ h' => mem_right.mpr fun i => h (mem_right.mp h' i))
    (by ext; simp) (Nat.card ι) (fun _ => rk_right _)

variable [Complete L]

def boxSum (y : Flag (L.Sub ι)) (z : Flag (L.Sub κ)) : Flag (L.Sub (ι × κ)) :=
  y.map (leftMap κ) + z.map (rightMap ι)

omit [Nonempty ι] [Nonempty κ] in
theorem boxSum_smul (y : Flag (L.Sub ι)) (z : Flag (L.Sub κ)) {c : ℝ} (p : 0 ≤ c) :
    boxSum (c • y) (c • z) = c • boxSum y z := by
  rw [boxSum, boxSum, Flag.map_smul, Flag.map_smul, Flag.smul_add _ _ p]

omit [Nonempty ι] [Nonempty κ] in
theorem boxSum_coord (w : ι → ℝ) (v : κ → ℝ) :
    boxSum (L := L) (coord w) (coord v) = coord (fun p => w p.1 + v p.2) := by
  have a : (coord (L := L) w).map (leftMap κ) = coord (fun p => w p.1) := by
    ext t : 1
    change (slice (L := L) w t).left κ = slice (fun p => w p.1) t
    ext
    simp [Prod.forall]
    exact forall_comm
  have b : (coord (L := L) v).map (rightMap ι) = coord (fun p => v p.2) := by
    ext t : 1
    change (slice (L := L) v t).right ι = slice (fun p => v p.2) t
    ext
    simp [Prod.forall]
  rw [boxSum, a, b, ← coord_add]

omit [Nonempty ι] [Nonempty κ] in
theorem boxSum_ind_left (Z : L.Sub ι) :
    boxSum (ind Z) (0 : Flag (L.Sub κ)) = ind (Z.left κ) := by
  rw [boxSum, map_ind, Flag.map_zero, add_zero]; rfl

omit [Nonempty ι] [Nonempty κ] in
theorem boxSum_ind_right (Z : L.Sub κ) :
    boxSum (0 : Flag (L.Sub ι)) (ind Z) = ind (Z.right ι) := by
  rw [boxSum, map_ind, Flag.map_zero, zero_add]; rfl

theorem down_boxSum (y : Flag (L.Sub ι)) (z : Flag (L.Sub κ)) :
    (boxSum y z).map UnitRank.down = (y.map UnitRank.down).map (UnitRank.fst κ) +
      (z.map UnitRank.down).map (UnitRank.snd ι) := by
  rw [boxSum, UnitRank.map_sum]
  rfl

end

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

def slopes [Ranked L] (y : Ω → Flag (L.Sub ι)) : Measure ℝ :=
  (Nat.card ι : ENNReal) • (sumBary fun i => (y i).map UnitRank.down).law

theorem slopes_boxSum [Tensor L] [Complete L] {S : Set Site}
    {y : Ω → Flag (L.Sub ι)} {z : Ω → Flag (L.Sub κ)}
    (a : ∀ i, (y i).In (On S).Mem) (b : ∀ i, (z i).In (On Sᶜ).Mem) :
    slopes (fun i => boxSum (y i) (z i)) = slopes y ∗ slopes z := by
  have h := UnitRank.factors (L := L) (ι := ι) (κ := κ) S
  have u := sumBary_conv h
    (fun i => ((y i).map UnitRank.down).map (UnitRank.fst κ))
    (fun i => ((z i).map UnitRank.down).map (UnitRank.snd ι))
    (fun i => UnitRank.map_on (fun t => a i t)) (fun i => UnitRank.map_on (fun t => b i t))
  simp only [sumBary_map _ UnitRank.emb_fst, sumBary_map _ UnitRank.emb_snd,
    UnitRank.emb_fst.law, UnitRank.emb_snd.law] at u
  simp only [slopes, down_boxSum, u, Nat.card_prod, Nat.cast_mul,
    Measure.conv_smul_left, Measure.conv_smul_right, smul_smul]
  rw [mul_comm (Nat.card ι : ENNReal)]

end GaussianFoundations.Flat
