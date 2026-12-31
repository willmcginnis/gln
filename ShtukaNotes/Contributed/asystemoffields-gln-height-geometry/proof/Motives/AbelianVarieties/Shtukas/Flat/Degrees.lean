/-
Turn off the height and recompute the volume by integrating the
coordinate degrees. The exactness axiom uses actual integer entries.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import Motives.AbelianVarieties.Shtukas.Flat.SimpleDivisors
import Motives.AbelianVarieties.Shtukas.Flat.CoordinateDegree

noncomputable section
namespace GaussianFoundations.Flat
open ShtukaTheory MeasureTheory Lin.Sub

variable {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ]

def localDegree (D : ι → Div) (X : L.Sub ι) (v : AlgebraicPrime) : ℝ :=
  (coord (fun i => (D i).val v)).meanOn X

theorem integrable (D : ι → Div) (X : L.Sub ι) : Integrable (localDegree D X) :=
  ((simple_family D).map (fun w => (coord w).meanOn X) (by simp)).integrable

def volumeOf (D : ι → Div) (X : L.Sub ι) : ℝ := ∫ v, localDegree D X v

theorem continuous_volume (D : ι → Div) : Continuous (volumeOf (L := L) D) := by
  obtain ⟨Ω, f, c, v, _, a⟩ := atoms (simple_family D)
  have e : volumeOf (L := L) D = fun X => ∑ i, c i * (coord (v i)).meanOn X := by
    funext X
    exact a (fun w => (coord w).meanOn X) (by simp)
  rw [e]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (Flag.continuous_meanOn _)

theorem volume_zero (X : L.Sub ι) : volumeOf (fun _ => 0) X = 0 := by
  have e : localDegree (fun _ => 0) X = 0 := by
    funext v
    change (coord (0 : ι → ℝ)).meanOn X = 0
    simp
  simp [volumeOf, e]

theorem volume_bot (D : ι → Div) : volumeOf D (⊥ : L.Sub ι) = 0 := by
  simp [volumeOf, localDegree]

theorem volume_translate (D : ι → Div) (E : Div) (X : L.Sub ι) :
    volumeOf (fun i => D i + E) X = volumeOf D X + rk X * divisors.degree E := by
  have e : localDegree (fun i => D i + E) X =
      fun v => localDegree D X v + rk X * E.val v :=
    funext fun v => coord_translate (fun i => (D i).val v) (E.val v) X
  rw [volumeOf, e, integral_add (integrable D X) ((simple E).integrable.const_mul _),
    integral_const_mul]
  rfl

theorem volume_prod (D : ι → Div) (E : κ → Div) (X : L.Sub ι) (Y : L.Sub κ) :
    volumeOf (Sum.elim D E) (X.prod Y) = volumeOf D X + volumeOf E Y := by
  unfold volumeOf
  rw [← integral_add (integrable D X) (integrable E Y)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  have e : (fun i => (Sum.elim D E i).val v) =
      Sum.elim (fun i => (D i).val v) (fun k => (E k).val v) := by
    funext i
    cases i <;> rfl
  unfold localDegree
  rw [e, coord_prod]

theorem volume_diagonal (D E : Div) :
    volumeOf (Sum.elim (fun _ => D) fun _ => E) (diagonal L) =
      ∫ v : AlgebraicPrime, min (D.val v) (E.val v) := by
  unfold volumeOf
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  have e : (fun i : Unit ⊕ Unit => (Sum.elim (fun _ => D) (fun _ => E) i).val v) =
      Sum.elim (fun _ => D.val v) (fun _ => E.val v) := by
    funext i
    cases i <;> rfl
  unfold localDegree
  rw [e, coord_diagonal]

theorem volume_exact {f : Mat ι κ} {D : ι → Div} {E : κ → Div} {X : L.Sub ι}
    (h : f.Integral D E) :
    volumeOf D X ≤ volumeOf D (X ⊓ ker f) + volumeOf E (X.map f) := by
  unfold volumeOf
  rw [← integral_add (integrable ..) (integrable ..)]
  exact integral_mono (integrable ..) ((integrable ..).add (integrable ..)) fun v =>
    coord_exact (fun k i n => matrix_entries h k i n v) _

def allBundles (L : Lin) : Class L where
  Mem _ := True
  top := trivial
  inf _ _ := trivial
  map _ := trivial
  comap _ := trivial

@[instance_reducible] def degrees (L : Lin) [Ranked L] : Degrees L where
  divisors := divisors
  Bdl := allBundles L
  ht _ := 0
  vol := volumeOf
  dense := by simp [allBundles]
  closed c := by by_cases h : 0 ≤ c <;> simp [allBundles, h]
  ht_nonneg _ := le_rfl
  ht_top := rfl
  ht_prod _ _ := (zero_add _).symm
  continuous_vol := continuous_volume
  vol_zero := volume_zero
  vol_bot := volume_bot
  vol_add := volume_translate
  vol_prod := volume_prod
  vol_diagonal := volume_diagonal
  exact h _ := by simpa only [sub_zero] using volume_exact h

attribute [local instance] degrees

theorem invariant (L : Lin) [Sited L] : Invariant L where
  bdl_perm _ _ _ := trivial
  ht_perm _ _ _ := rfl
  vol_perm g D X := by
    change volumeOf D (perm g X) = volumeOf D X
    exact integral_congr_ae (.of_forall fun _ => coord_map (perm g) _ _)

end GaussianFoundations.Flat
