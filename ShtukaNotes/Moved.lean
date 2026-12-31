import GaussianModel.FormsAsCovers.ShtukaSquare.Density.Square
import GaussianModel.AllRanks.Descent.GenericLine
import GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Main
import GaussianModel.FormsAsCovers.ShtukaSquare.Density.FarCycles
import GaussianModel.AllRanks.ShtukaLowerBound.Main

/-!
The two projections of the library's `SquareField L n`
(GaussianModel/FormsAsCovers/ShtukaSquare/Density/Square.lean:128) when `2 ≤ frank n`, and the
generators ("atoms") `Sht.model (matrices L) n w l` of the library's model of `Grand.Sht`.
Follows `SquareProjections.lean` and `RankOne.lean`.
All statements assume `[World L] [Arith L] [HasField n] [NeZero n]`.

For every `n`:
* `legFunctions_of_atoms`: if every atom lies in `legFunctions`, every element of
  `Sht (matrices L) n` does.
* `fst_eq_snd_iff_atoms`: `SquareField.fst L n = SquareField.snd L n` iff every atom lies in
  `legFunctions`, that is, is fixed by every global point.
* `AtomMoved L n` (ours): some global point `γ` moves some atom.
* `fst_ne_snd_iff_atomMoved`: `SquareField.fst L n ≠ SquareField.snd L n` iff `AtomMoved L n`.

Under the hypothesis `two : 2 ≤ frank n`:
* `not_forall_legFunctions`: not every one-site element of `Sht (matrices L) n` lies in `legFunctions`.
* `atomMoved`: `AtomMoved L n`.
* `fst_ne_snd`: `SquareField.fst L n ≠ SquareField.snd L n`.

How. From a setting (the library's `Setting.exists_large`, which takes `2 ≤ frank n`), the library's
`Shtuka.Base.exists_independent'` gives a base `B` and an `Independent` point of it; unfolding `Independent` gives a
family that is `Fast` over `B.base L`, at an exponential rate that is positive when `2 ≤ frank n`. Every point of a base
sends every leg function into `B.base L` (the library's `emb_mem_base`). If every element of `Sht` were a leg function, `above` would be at most `exp (-y)`
(`above_le_exp_neg`), and no family could be `Fast` at a positive rate.

What is NOT here. The proofs of `not_forall_legFunctions` and `atomMoved` are by contradiction: no
specific atom and no specific global point is named. Whether an adelic element of determinant one
moves anything (`fst_ne_snd_of_special_moved` in `SquareProjections.lean`) is not treated. The case
`frank n = 0` is not examined; `frank n = 1` is `RankOne.lean`, where the projections coincide.

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[World L]` `[Arith L]` `[HasField n]` `[NeZero n]` `[Finite ι]`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SquareShtukaNotes4
open FormsAsCovers.Blur.Dense Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far Matrix
open scoped NumberField
open RamanujanBound.Cusp (GA global)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]

theorem exc_self' {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] (a : α) : exc a a = 0 := by
  rw [excess_eq_rank_sub_rank_inf₂, inf_idem, sub_self]

/-- If every atom of the universal model is a leg function, so is every element of `Sht`. -/
theorem legFunctions_of_atoms (h : ∀ w l, legFunctions (matrices L) n (Sht.model (matrices L) n w l))
    (X : (Sht (matrices L) n).Sub ι) : legFunctions (matrices L) n X := by
  have top : (Sht.isGeneric (matrices L) n).emb.range = invariants (Sht.const (matrices L) n) (Sht.model (matrices L) n) :=
    (Sht.isGeneric (matrices L) n).range_emb
  have cl := FormsAsCovers.Blur.Dense.consts_le (L := L) (n := n)
  have le : invariants (Sht.const (matrices L) n) (Sht.model (matrices L) n) ≤ legFunctions (matrices L) n :=
    invariants_le (fun C => by first | exact cl _ _ _ (SitedFieldEmbedding.range_self _ C) | exact cl _ _ (SitedFieldEmbedding.range_self _ C) | exact cl (SitedFieldEmbedding.range_self _ C)) h
  have m : (Sht.isGeneric (matrices L) n).emb.range X := by rw [Sht.emb_model]; exact SitedFieldEmbedding.range_self _ X
  rw [top] at m
  first | exact le _ _ _ m | exact le _ _ m | exact le m

/-- **Reduction to generators**: the projections of the square coincide iff every atom of the universal model is a leg function. -/
theorem fst_eq_snd_iff_atoms : SquareField.fst L n = SquareField.snd L n ↔
    ∀ w l, legFunctions (matrices L) n (Sht.model (matrices L) n w l) := by
  constructor
  · intro e w l
    refine legFunctions_iff.2 fun γ => ?_
    have key (γ : GL (Fin (frank n)) (Fld n)) (A : (Sht (matrices L) n).Sub Unit) :
        exc A (Sht.act (matrices L) (resGL n (global γ)) A) ≤ 0 := by
      have := (SquareField.isSquare (L := L) (n := n)).le A A γ
      rwa [e, exc_self'] at this
    set X := Sht.model (matrices L) n w l
    have h₁ := key γ X
    have h₂ := key γ⁻¹ (Sht.act (matrices L) (resGL n (global γ)) X)
    rw [map_inv, map_inv, Sht.act_inv_act] at h₂
    have d : dist X (Sht.act (matrices L) (resGL n (global γ)) X) = 0 := by
      rw [dist_eq_excess_add_excess]
      linarith [exc_nonneg X (Sht.act (matrices L) (resGL n (global γ)) X), exc_nonneg (Sht.act (matrices L) (resGL n (global γ)) X) X]
    exact (dist_eq_zero.1 d).symm
  · intro h
    exact SitedFieldEmbedding.ext fun _ _ X => (SquareField.isSquare (L := L) (n := n)).same (legFunctions_of_atoms h X)

/-- This folder's name for the proposition: some global point moves some atom of the universal model.
Proved below for `2 ≤ frank n` (`atomMoved`). -/
def AtomMoved (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n] : Prop :=
  ∃ (γ : GL (Fin (frank n)) (Fld n)) (w : Pos) (l : Cond n),
    Sht.act (matrices L) (resGL n (global γ)) (Sht.model (matrices L) n w l) ≠ Sht.model (matrices L) n w l

/-- The projections differ iff some global point moves some atom. -/
theorem fst_ne_snd_iff_atomMoved : SquareField.fst L n ≠ SquareField.snd L n ↔ AtomMoved L n := by
  rw [Ne, fst_eq_snd_iff_atoms, AtomMoved]
  simp only [legFunctions_iff]
  push Not
  exact ⟨fun ⟨w, l, γ, h⟩ => ⟨γ, w, l, h⟩, fun ⟨γ, w, l, h⟩ => ⟨w, l, γ, h⟩⟩

/-- If every element of `Sht` is a leg function (the hypothesis `h`), then no atom is moved. There is no rank
hypothesis here; `RankOne.lean` proves `h` when `frank n = 1`. -/
theorem not_atomMoved_of_all_legFunctions (h : ∀ {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι), legFunctions (matrices L) n X) :
    ¬AtomMoved L n := fun ⟨γ, _, _, m⟩ => m (legFunctions_iff.1 (h _) γ)


open FormsAsCovers.Powers FormsAsCovers.Powers.Shtuka Grand.Count Real in
/-- If every one-site element of `Sht` is a leg function (`all`), then for every point `x` of a base `B`, every system `X` and
every `y`, the system pushed along `x.emb` has `above ≤ exp (-y)` over `B.base L`. -/
theorem above_le_exp_neg {B : Shtuka.Base} (x : B.Point L n)
    (all : ∀ X : (Sht (matrices L) n).Sub Unit, legFunctions (matrices L) n X) (X : Sys (Sht (matrices L) n)) (y : ℝ) :
    above (B.base L) (sysMap x.emb X) y ≤ Real.exp (-y) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have h : rawHull (B.base L) (Real.exp y) (x.emb N) (x.emb A) ≤ exc (x.emb N) (x.emb A) := by
    have := rawHull_le (N := x.emb N) (A := x.emb A) (Real.exp_nonneg y) (FormsAsCovers.Blur.Dense.emb_mem_base x (all A))
    rwa [exc_self', mul_zero, add_zero] at this
  rw [above, sysMap_sys, Sys.hull_sys, Real.exp_neg, ← one_div]
  exact div_le_div_of_nonneg_right (div_le_one_of_le₀ h (exc_nonneg _ _)) (Real.exp_pos y).le

open FormsAsCovers.Powers FormsAsCovers.Powers.Shtuka Grand.Count Real in
/-- **Not every element of `Sht` is a leg function** when `2 ≤ frank n`. -/
theorem not_forall_legFunctions (two : 2 ≤ frank n) :
    ¬∀ X : (Sht (matrices L) n).Sub Unit, legFunctions (matrices L) n X := by
  intro all
  obtain ⟨𝓖, -⟩ := Setting.exists_large (L := L) (n := n) two ∅
  obtain ⟨B, x, V, -, q, q1, -, η, η0, b, fast⟩ := Shtuka.Base.exists_independent' (L := L) (r := fun _ : Unit => n) fun _ => 𝓖
  have lq := Real.log_pos q1
  have f2 : (2 : ℝ) ≤ frank n := by exact_mod_cast two
  set e : ℝ := (∑ _i : Unit, (2 * (frank n : ℝ) - 2) - 1 / 2) * Real.log q with he
  have e0 : 0 < e := by
    rw [he, Fintype.sum_unique]; exact mul_pos (by linarith) lq
  have tend : Tendsto (fun a : ℕ => Real.exp (-(e * a + b))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_atTop_add_const_right _ b (tendsto_natCast_atTop_atTop.const_mul_atTop e0))
  obtain ⟨a, ha, hb⟩ := (fast.and (tend.eventually_lt_const η0)).exists
  beta_reduce at ha
  rw [Fintype.prod_unique] at ha
  exact absurd (ha.trans (above_le_exp_neg (x default) all _ _)) (not_le.2 hb)

/-- **Some global point moves some atom** when `2 ≤ frank n`. -/
theorem atomMoved (two : 2 ≤ frank n) : AtomMoved L n := by
  by_contra h
  have atoms : ∀ w l, legFunctions (matrices L) n (Sht.model (matrices L) n w l) := by
    intro w l
    refine legFunctions_iff.2 fun γ => ?_
    by_contra ne
    exact h ⟨γ, w, l, ne⟩
  exact not_forall_legFunctions (L := L) two fun X => legFunctions_of_atoms atoms X

/-- **The two projections of the square differ** when `2 ≤ frank n`. -/
theorem fst_ne_snd (two : 2 ≤ frank n) : SquareField.fst L n ≠ SquareField.snd L n :=
  fst_ne_snd_iff_atomMoved.2 (atomMoved two)

end SquareShtukaNotes4

#print axioms SquareShtukaNotes4.above_le_exp_neg
#print axioms SquareShtukaNotes4.not_forall_legFunctions
#print axioms SquareShtukaNotes4.atomMoved
#print axioms SquareShtukaNotes4.fst_ne_snd
