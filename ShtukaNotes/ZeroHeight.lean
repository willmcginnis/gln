import Motives.AbelianVarieties.Shtukas.Statement.RepresentationHasShtuka

/-!
For flag families on finite nonempty domains with every step of height zero, fibre `Same` and `pairing` agree with their generic counterparts; if `ht ≡ 0`, `Low` holds for every such family and every `s`.

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. This file has no instance
arguments on `variable` lines; each statement shows its own binders.
-/

/-! For flags on finite nonempty domains with every step of height zero, reduction preserves pairwise distance and pairing; fibre `Same` and `pairing` agree with their generic counterparts for every choice of places and depths. -/

open scoped FiniteCoverTheory.Flags

noncomputable section
open Filter Topology GaussianFoundations

namespace ZeroHeightNotes
open ShtukaTheory

variable (W : HeightedPlaceSystem)

theorem dist_flag_eq {S T : System} (f : S.Hom T) {Ω : Type} [Finite Ω] [Nonempty Ω]
    (y z : S.Flag Ω) (e : ∀ s t, f.sub (y s ⊓ z t) = f.sub (y s) ⊓ f.sub (z t)) :
    dist (f.flag y) (f.flag z) = dist y z := by
  show Flag.d2 _ _ = Flag.d2 _ _
  rw [f.flag_eq_map, f.flag_eq_map]
  exact (f.grade Ω).d2_eq (by simpa using e)

theorem red_sub_inf {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) {X Y : W.L Ω}
    (hX : W.ht X = 0) (hY : W.ht Y = 0) :
    (W.red ω Δ).sub (X ⊓ Y) = (W.red ω Δ).sub X ⊓ (W.red ω Δ).sub Y := by
  have hm := W.meet_neutral ω Δ hX hY
  have hspec := (W.red ω Δ).grade Ω
  have hle := ((W.red ω Δ).subFlagMap₂ (Ω := Ω)).inf_le X Y
  simp only [System.Hom.coe_subFlagMap₂] at hle
  refine eq_of_le_of_rk_le hle ?_
  have := hspec.rk_eq (X ⊓ Y)
  simp only [System.Hom.coe_subFlagMap₂] at this
  rw [this]
  simp only [Preworld.meet] at hm
  exact hm.le

theorem dist_red_flag {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) (y z : W.Flag Ω)
    (hy : ∀ t, W.ht (y t) = 0) (hz : ∀ t, W.ht (z t) = 0) :
    dist ((W.red ω Δ).flag y) ((W.red ω Δ).flag z) = dist y z :=
  dist_flag_eq _ y z fun s t => red_sub_inf W ω Δ (hy s) (hz t)

theorem fibre_same_iff_generic (I : Index) {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    (ω : I → W.Place) (Δ : I → ℝ) (y z : ∀ i, W.Flag (Ω i))
    (hy : ∀ i t, W.ht (y i t) = 0) (hz : ∀ i t, W.ht (z i t) = 0) :
    (W.fibre I ω Δ).Same y z ↔ (W.generic I).Same y z := by
  have k1 : ∀ c i, dist (((W.fibre I ω Δ).red c i).flag (y i)) (((W.fibre I ω Δ).red c i).flag (z i))
      = dist (y i) (z i) := fun c i => dist_red_flag W (ω i) (c * Δ i) (y i) (z i) (hy i) (hz i)
  have k2 : ∀ c i, dist (((W.generic I).red c i).flag (y i)) (((W.generic I).red c i).flag (z i))
      = dist (y i) (z i) := fun c i => dist_flag_eq _ (y i) (z i) fun _ _ => rfl
  simp only [Fibre.Same]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with c hc
    filter_upwards [hc] with i hi
    exact le_of_eq_of_le (k2 c i) (le_of_eq_of_le (k1 c i).symm hi)
  · intro h ε hε
    filter_upwards [h ε hε] with c hc
    filter_upwards [hc] with i hi
    exact le_of_eq_of_le (k1 c i) (le_of_eq_of_le (k2 c i).symm hi)

theorem generic_same_refl (I : Index) {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    (y : ∀ i, W.Flag (Ω i)) : (W.generic I).Same y y := fun ε hε =>
  Eventually.of_forall fun c => Eventually.of_forall fun i => by
    exact le_of_eq_of_le (dist_self _) (mul_nonneg hε.le (Real.sqrt_nonneg _))

theorem low_of_ht_zero (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) (I : Index) {Ω : I → Type}
    [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] (y : ∀ i, W.Flag (Ω i)) (s : I → ℝ) : W.Low y s := by
  intro m _
  refine ⟨y, generic_same_refl W I y, Eventually.of_forall fun i => ?_⟩
  simp [Preworld.height, h0]

theorem pair_flag_eq {S T : System} (f : S.Hom T) {Ω : Type} [Finite Ω] [Nonempty Ω]
    (y z : S.Flag Ω) (e : ∀ s t, f.sub (y s ⊓ z t) = f.sub (y s) ⊓ f.sub (z t)) :
    Flag.pair (f.flag y) (f.flag z) = Flag.pair y z := by
  rw [f.flag_eq_map, f.flag_eq_map]
  exact (f.grade Ω).pair_eq (by simpa using e)

theorem fibre_pairing_eq_generic (I : Index) {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    (ω : I → W.Place) (Δ : I → ℝ) (y z : ∀ i, W.Flag (Ω i))
    (hy : ∀ i t, W.ht (y i t) = 0) (hz : ∀ i t, W.ht (z i t) = 0) :
    (W.fibre I ω Δ).pairing y z = (W.generic I).pairing y z := by
  have k1 : ∀ c i, Flag.pair (((W.fibre I ω Δ).red c i).flag (y i)) (((W.fibre I ω Δ).red c i).flag (z i))
      = Flag.pair (y i) (z i) := fun c i =>
    pair_flag_eq _ (y i) (z i) fun s t => red_sub_inf W (ω i) (c * Δ i) (hy i s) (hz i t)
  have k2 : ∀ c i, Flag.pair (((W.generic I).red c i).flag (y i)) (((W.generic I).red c i).flag (z i))
      = Flag.pair (y i) (z i) := fun c i => pair_flag_eq _ (y i) (z i) fun _ _ => rfl
  simp only [Fibre.pairing, k1, k2]

end ZeroHeightNotes

#print axioms ZeroHeightNotes.dist_red_flag
#print axioms ZeroHeightNotes.fibre_same_iff_generic
#print axioms ZeroHeightNotes.low_of_ht_zero
#print axioms ZeroHeightNotes.generic_same_refl
#print axioms ZeroHeightNotes.fibre_pairing_eq_generic
#print axioms ZeroHeightNotes.dist_flag_eq
#print axioms ZeroHeightNotes.red_sub_inf
#print axioms ZeroHeightNotes.pair_flag_eq
