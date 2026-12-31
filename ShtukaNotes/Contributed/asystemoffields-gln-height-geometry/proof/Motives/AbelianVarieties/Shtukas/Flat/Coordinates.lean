/-
Coordinate flags for real weights on a finite power, including
the empty power. No structure of a world is used here.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import GaussianModel.Foundations.Flag.Main
import GaussianModel.Foundations.Sheaves.Defs

noncomputable section
namespace GaussianFoundations.Flat
open GaussianFoundations.Flag Lin.Sub Filter Topology Set

variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

def slice (w : ι → ℝ) (t : ℝ) : L.Sub ι :=
  Sheaf.box fun i => if t ≤ w i then ⊤ else ⊥

@[simp] theorem mem_slice {w : ι → ℝ} {t : ℝ} {x : ι → L.M} :
    x ∈ slice w t ↔ ∀ i, w i < t → x i = 0 := by
  rw [slice, Sheaf.mem_box]
  apply forall_congr'
  intro i
  by_cases h : t ≤ w i
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h, funext_iff]

theorem slice_anti (w : ι → ℝ) : Antitone (slice (L := L) w) := by
  intro a b l x h
  exact mem_slice.mpr fun i hi => mem_slice.mp h i (hi.trans_le l)

theorem slice_top {w : ι → ℝ} {t : ℝ} (h : ∀ i, t ≤ w i) :
    slice (L := L) w t = ⊤ :=
  top_le_iff.mp fun _ _ => mem_slice.mpr fun i hi => (hi.not_ge (h i)).elim

theorem slice_bot {w : ι → ℝ} {t : ℝ} (h : ∀ i, w i < t) :
    slice (L := L) w t = ⊥ :=
  le_bot_iff.mp fun _ hx => funext fun i => mem_slice.mp hx i (h i)

theorem slice_class (P : Class L) (w : ι → ℝ) (t : ℝ) : P (slice w t) := by
  apply P.inter
  intro i
  apply P.comap
  dsimp only
  split
  · exact P.top
  · exact P.bot

variable [Ranked L]

theorem slice_tame (w : ι → ℝ) : Tame (slice (L := L) w) := by
  obtain ⟨a, ha⟩ := (finite_range w).bddBelow
  obtain ⟨b, hb⟩ := (finite_range w).bddAbove
  exact .of_bounded (slice_anti w)
    (slice_top (t := a) fun i => ha (mem_range_self i))
    (slice_bot (t := b+1) fun i => (hb (mem_range_self i)).trans_lt (lt_add_one b))

def coord (w : ι → ℝ) : Flag (L.Sub ι) := by
  refine ofSteps (slice w) (slice_tame w) ?_
  intro t
  refine tendsto_const_nhds.congr' ?_
  have e (i : ι) : ∀ᶠ s in 𝓝[<] t, s ≤ w i ↔ t ≤ w i := by
    rcases le_or_gt t (w i) with k | k
    · exact eventually_nhdsWithin_of_forall fun s m => iff_of_true (m.le.trans k) k
    · exact mem_of_superset (Ioo_mem_nhdsLT k) fun s m => iff_of_false m.1.not_ge k.not_ge
  filter_upwards [eventually_all.mpr e] with s h
  simp only [slice, h]

@[simp] theorem coord_apply (w : ι → ℝ) (t : ℝ) :
    coord (L := L) w t = slice w t := rfl

theorem coord_const (c : ℝ) :
    coord (L := L) (fun _ : ι => c) = const c := by
  ext t : 1
  rw [const_apply, coord_apply]
  split
  · exact slice_top fun _ => by assumption
  · exact slice_bot fun _ => lt_of_not_ge (by assumption)

@[simp] theorem coord_zero : coord (L := L) (0 : ι → ℝ) = 0 := coord_const 0

theorem coord_shift (w : ι → ℝ) (c : ℝ) :
    coord (L := L) (fun i => w i + c) = (coord w).shift c := by
  ext t x
  simp [lt_sub_iff_add_lt]

theorem coord_translate (w : ι → ℝ) (c : ℝ) (X : L.Sub ι) :
    (coord (fun i => w i + c)).meanOn X = (coord w).meanOn X + rk X * c := by
  rw [coord_shift, ← pair_ind, pair_shift_left, pair_ind, mean_ind, mul_comm c]

theorem coord_fixed {L' : Lin} [Ranked L'] (e : Emb L L') (w : ι → ℝ) :
    (coord w).map (.ofEmb e) = coord w := by
  ext t : 1
  simp only [map_apply, coord_apply, Map.ofEmb_apply, slice, Sheaf.box, Hom.map_inter,
    Hom.map_comap]
  congr 1
  funext i
  split <;> simp

theorem coord_map {L' : Lin} [Ranked L'] (e : Emb L L') (w : ι → ℝ) (X : L.Sub ι) :
    (coord w).meanOn (e X) = (coord w).meanOn X := by
  simpa only [coord_fixed, Map.ofEmb_apply] using (Map.isEmb_ofEmb e).meanOn (coord w) X

theorem coord_add [Complete L] (w v : ι → ℝ) :
    coord (L := L) (fun i => w i + v i) = coord w + coord v := by
  apply le_antisymm
  · refine Flag.le_add_iff.mpr fun a b x h => mem_sup.mpr ?_
    refine ⟨fun i => if a ≤ w i then x i else 0,
      mem_slice.mpr (fun i hi => ite_eq_right hi.not_ge),
      fun i => if a ≤ w i then 0 else x i, mem_slice.mpr ?_, ?_⟩
    · intro i hi
      split
      · rfl
      · exact mem_slice.mp h i (add_lt_add (lt_of_not_ge (by assumption)) hi)
    · ext i
      by_cases h : a ≤ w i <;> simp [h]
  · refine Flag.add_le_iff.mpr fun a b x h => mem_slice.mpr fun i hi => ?_
    rcases lt_or_ge (w i) a with k | k
    · exact mem_slice.mp h.1 i k
    · exact mem_slice.mp h.2 i (by linarith)

end GaussianFoundations.Flat
