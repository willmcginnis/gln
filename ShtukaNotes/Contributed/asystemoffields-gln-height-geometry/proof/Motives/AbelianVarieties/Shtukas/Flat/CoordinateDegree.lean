/-
Local contribution to degree. Restriction to a diagonal takes
the minimum, and a matrix that respects the coordinate thresholds
satisfies the exact-sequence inequality.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import Motives.AbelianVarieties.Shtukas.Flat.Coordinates

noncomputable section
namespace GaussianFoundations.Flat
open GaussianFoundations.Flag Lin.Sub

variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem slice_prod (w : ι → ℝ) (v : κ → ℝ) (t : ℝ) (X : L.Sub ι) (Y : L.Sub κ) :
    slice (Sum.elim w v) t ⊓ X.prod Y =
      (slice w t ⊓ X).prod (slice v t ⊓ Y) := by
  ext x
  simp [Sum.forall, and_and_and_comm]

theorem slice_integral {f : Mat ι κ} {w : ι → ℝ} {v : κ → ℝ}
    (h : ∀ k i, f.row k i ≠ 0 → w i ≤ v k) (t : ℝ) :
    (slice (L := L) w t).map f ≤ slice v t := by
  let := Fintype.ofFinite ι
  rintro _ ⟨x, hx, rfl⟩
  refine mem_slice.mpr fun k hk => ?_
  rw [Mat.app_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases m : f.row k i = 0
  · rw [m, zero_smul]
  rw [mem_slice.mp hx i ((h k i m).trans_lt hk), smul_zero]

omit [Finite ι] [Finite κ] in
theorem matrix_entries {T : Type} [LE T] {D : ι → T} {E : κ → T} {f : Mat ι κ}
    (h : f.Integral D E) (k : κ) (i : ι) (n : f.row k i ≠ 0) : D i ≤ E k := by
  classical
  by_contra hn
  have e := h k (Pi.single i 1) fun j hj =>
    Pi.single_eq_of_ne (show j ≠ i from fun eq => hn (eq ▸ hj)) _
  exact n (by simpa [Mat.app_single] using e)

abbrev diagonal (L : Lin) : L.Sub (Unit ⊕ Unit) := ker (.fst - .snd)

@[simp] theorem mem_diagonal {x : Unit ⊕ Unit → L.M} :
    x ∈ diagonal L ↔ x (.inl ()) = x (.inr ()) := by
  simp [diagonal, funext_iff, sub_eq_zero]
  exact ⟨fun h => h (), fun h _ => h⟩

theorem slice_diagonal [Ranked L] (a b t : ℝ) :
    slice (Sum.elim (fun _ => a) fun _ => b) t ⊓ diagonal L =
    const (min a b) t ⊓ diagonal L := by
  rw [const_apply]
  by_cases h : t ≤ min a b
  · rw [ite_eq_left h, slice_top]
    rintro (i | j)
    · exact (le_min_iff.mp h).1
    · exact (le_min_iff.mp h).2
  rw [ite_eq_right h, bot_inf_eq]
  apply le_bot_iff.mp
  intro x hx
  have e := mem_diagonal.mp hx.2
  have s := mem_slice.mp hx.1
  have z : x (.inl ()) = 0 := by
    rcases min_lt_iff.mp (lt_of_not_ge h) with l | l
    · exact s (.inl ()) l
    · exact e.trans (s (.inr ()) l)
  funext i
  rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact z
  · exact e.symm.trans z

variable [Ranked L]

theorem rk_diagonal : rk (diagonal L) = 1 := by
  have e : (diagonal L).map .fst = (⊤ : L.Sub Unit) := by
    apply top_le_iff.mp
    intro x _
    exact ⟨Sum.elim x x, by simp, by simp⟩
  have a : ∀ x ∈ diagonal L, (Mat.fst : Mat (Unit ⊕ Unit) Unit).app x = 0 → x = 0 := by
    intro x h z
    have k := mem_diagonal.mp h
    have u : x (.inl ()) = 0 := by simpa using congrFun z ()
    funext i
    rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact u
    · exact k.symm.trans u
  rw [← rk_map_eq a, e, rk_top]
  simp

theorem coord_diagonal (a b : ℝ) :
    (coord (Sum.elim (fun _ => a) fun _ => b)).meanOn (diagonal L) = min a b := by
  have e : (const (min a b)).meanOn (diagonal L) = min a b := by
    rw [meanOn_const, rk_diagonal, mul_one]
  refine Eq.trans ?_ e
  apply (integrates_meanOn _ _).unique (integrates_meanOn _ _)
  intro t
  rw [coord_apply, slice_diagonal]

theorem coord_prod (w : ι → ℝ) (v : κ → ℝ) (X : L.Sub ι) (Y : L.Sub κ) :
    (coord (Sum.elim w v)).meanOn (X.prod Y) =
      (coord w).meanOn X + (coord v).meanOn Y := by
  apply (integrates_meanOn _ _).unique
    ((integrates_meanOn _ _).add (integrates_meanOn _ _))
  intro t
  rw [coord_apply, slice_prod, rk_prod, rk_prod, coord_apply, coord_apply]
  split <;> ring

theorem coord_exact {f : Mat ι κ} {w : ι → ℝ} {v : κ → ℝ}
    (h : ∀ k i, f.row k i ≠ 0 → w i ≤ v k) (X : L.Sub ι) :
    (coord w).meanOn X ≤
      (coord w).meanOn (X ⊓ ker f) + (coord v).meanOn (X.map f) := by
  apply (integrates_meanOn _ _).le
    ((integrates_meanOn _ _).add (integrates_meanOn _ _))
  intro t
  have a := rk_exact f (slice w t ⊓ X)
  have b := rk_mono (le_inf ((map_mono f inf_le_left).trans
    (slice_integral h t)) (map_mono f inf_le_right) :
      (slice w t ⊓ X).map f ≤ slice v t ⊓ X.map f)
  rw [inf_assoc] at a
  simp only [coord_apply]
  split <;> linarith [rk_exact f X]

end GaussianFoundations.Flat
