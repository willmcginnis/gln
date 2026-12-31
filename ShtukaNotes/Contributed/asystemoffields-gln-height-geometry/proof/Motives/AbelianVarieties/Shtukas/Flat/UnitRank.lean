/-
Normalize the rank on each finite power. This puts the two coordinate
embeddings into one tensor power on exactly the same scale.

Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors

noncomputable section
namespace GaussianFoundations.Flat
open GaussianFoundations.Flag Lin.Sub

def UnitRank (L : Lin) (ι : Type) := L.Sub ι

namespace UnitRank

variable {L : Lin} {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]

instance : Lattice (UnitRank L ι) := inferInstanceAs (Lattice (L.Sub ι))
instance : BoundedOrder (UnitRank L ι) := inferInstanceAs (BoundedOrder (L.Sub ι))

def raw (x : UnitRank L ι) : L.Sub ι := x

variable [Ranked L]

theorem card_pos (ι : Type) [Finite ι] [Nonempty ι] : 0 < (Nat.card ι : ℝ) := by
  exact_mod_cast Nat.card_pos

instance : RankLattice (UnitRank L ι) where
  rk x := rk (raw x) / Nat.card ι
  rk_bot := by change rk (⊥ : L.Sub ι) / _ = _; simp
  rk_sup_add_inf a b := by
    rw [← add_div, ← add_div]
    exact congrArg (· / (Nat.card ι : ℝ)) (rk_sup_add_inf (raw a) (raw b))
  rk_strictMono _ _ h := div_lt_div_of_pos_right (rk_strictMono (α := L.Sub ι) h) (card_pos ι)

theorem rk_def (a : UnitRank L ι) : rk a = rk (raw a) / Nat.card ι := rfl

theorem rk_raw (a : UnitRank L ι) : rk (raw a) = Nat.card ι * rk a := by
  rw [rk_def, mul_div_cancel₀ _ (card_pos ι).ne']

theorem dilates (x y : UnitRank L ι) : dist (raw x) (raw y) = Nat.card ι * dist x y := by
  rw [dist_eq_rk, dist_eq_rk, mul_sub, ← rk_raw, ← rk_raw]
  rfl

theorem inducing : IsUniformInducing (raw : UnitRank L ι → L.Sub ι) := by
  let f : UnitRank L ι →ᵈ L.Sub ι := Dilation.mkOfDistEq raw
    ⟨⟨Nat.card ι, (card_pos ι).le⟩, ne_of_gt (show (0 : NNReal) < ⟨_, _⟩ from card_pos ι), dilates⟩
  exact Dilation.isUniformInducing f

instance [Complete L] : CompleteSpace (UnitRank L ι) :=
  (inducing.completeSpace_congr fun a => ⟨a, rfl⟩).2 inferInstance

def down : Flag.Map (L.Sub ι) (UnitRank L ι) :=
  .ofScale (fun a => a) (fun _ _ h => h) rfl (Nat.card ι : ℝ)⁻¹ fun _ => div_eq_inv_mul ..

theorem scales : (down (L := L) (ι := ι)).Scales (Nat.card ι : ℝ)⁻¹ :=
  ⟨inv_pos.mpr (card_pos ι), fun _ => div_eq_inv_mul ..⟩

@[simp] theorem raw_down (X : L.Sub ι) : raw (down X) = X := rfl
@[simp] theorem down_raw (X : UnitRank L ι) : down (raw X) = X := rfl

theorem mean_down (y : Flag (L.Sub ι)) (X : L.Sub ι) :
    (y.map down).meanOn (down X) = (Nat.card ι : ℝ)⁻¹ * y.meanOn X := by
  simpa only [map_ind, pair_ind] using
    scales.pair_eq (y := y) (z := ind X) (fun _ _ => rfl)

theorem mean_raw (y : Flag (L.Sub ι)) (X : UnitRank L ι) :
    Nat.card ι * (y.map down).meanOn X = y.meanOn (raw X) := by
  rw [← down_raw X, mean_down, mul_inv_cancel_left₀ (card_pos ι).ne', raw_down]

theorem map_sum [Complete L] (y z : Flag (L.Sub ι)) :
    (y + z).map down = y.map down + z.map down :=
  scales.map_add fun _ _ => rfl

end UnitRank
end GaussianFoundations.Flat
