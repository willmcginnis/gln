import GaussianModel.FormsAsCovers.ShtukaSquare.Density.Square

/-!
When do the two projections of the library's `SquareField L n`
(GaussianModel/FormsAsCovers/ShtukaSquare/Density/Square.lean:128) coincide? Follows `SquareCandidate.lean`.
All statements assume `[World L] [Arith L] [HasField n] [NeZero n]`.

* `fst_eq_snd_iff`: `SquareField.fst L n = SquareField.snd L n` exactly when every element of
  `Sht (matrices L) n` lies in `legFunctions` (is fixed by every global point).
* `fst_ne_snd_of_moved`: if some global point moves some element of `Sht`, the projections differ.
* `fst_ne_snd_of_special_moved`: likewise for an adelic element of determinant one.

Neither side of the equivalence is proved here, and we did not find either in the library. So this
file does not say whether the two projections are different maps. `RankOne.lean` proves that they
coincide when `frank n = 1`; `Moved.lean` restates the general case in terms of the model's generators
and proves that they differ when `2 ≤ frank n`.

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[World L]` `[Arith L]` `[HasField n]` `[NeZero n]` `[Finite ι]`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SquareShtukaNotes2
open FormsAsCovers.Blur.Dense Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far
open scoped NumberField
open RamanujanBound.Cusp (GA global)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]

theorem exc_self' {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] (a : α) : exc a a = 0 := by
  rw [excess_eq_rank_sub_rank_inf₂, inf_idem, sub_self]

/-- If the two projections agree (`e`), every element of `Sht` lies in `legFunctions` (by the library's `legFunctions_iff`: is
fixed by every global point). -/
theorem legFunctions_of_fst_eq_snd (e : SquareField.fst L n = SquareField.snd L n)
    (X : (Sht (matrices L) n).Sub ι) : legFunctions (matrices L) n X := by
  refine legFunctions_iff.2 fun γ => ?_
  have key (γ : GL (Fin (frank n)) (Fld n)) (A : (Sht (matrices L) n).Sub ι) :
      exc A (Sht.act (matrices L) (resGL n (global γ)) A) ≤ 0 := by
    have := (SquareField.isSquare (L := L) (n := n)).le A A γ
    rwa [e, exc_self'] at this
  have h₁ := key γ X
  have h₂ := key γ⁻¹ (Sht.act (matrices L) (resGL n (global γ)) X)
  rw [map_inv, map_inv, Sht.act_inv_act] at h₂
  have d : dist X (Sht.act (matrices L) (resGL n (global γ)) X) = 0 := by
    rw [dist_eq_excess_add_excess]
    linarith [exc_nonneg X (Sht.act (matrices L) (resGL n (global γ)) X), exc_nonneg (Sht.act (matrices L) (resGL n (global γ)) X) X]
  exact (dist_eq_zero.1 d).symm

/-- The two projections of the square agree iff every element of `Sht` lies in `legFunctions` (by the library's
`legFunctions_iff`: is fixed by every global point). -/
theorem fst_eq_snd_iff : SquareField.fst L n = SquareField.snd L n ↔
    ∀ {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι), legFunctions (matrices L) n X :=
  ⟨fun e _ _ X => legFunctions_of_fst_eq_snd e X,
    fun h => SitedFieldEmbedding.ext fun _ _ X => (SquareField.isSquare (L := L) (n := n)).same (h X)⟩

/-- Contrapositive, in the form asked: one element of `Sht` moved by one global point separates the projections. -/
theorem fst_ne_snd_of_moved {X : (Sht (matrices L) n).Sub ι} {γ : GL (Fin (frank n)) (Fld n)}
    (m : Sht.act (matrices L) (resGL n (global γ)) X ≠ X) : SquareField.fst L n ≠ SquareField.snd L n :=
  fun e => m (legFunctions_iff.1 (legFunctions_of_fst_eq_snd e X) γ)

/-- Likewise for a determinant-one adelic element (uses the library's `act_special`). -/
theorem fst_ne_snd_of_special_moved {X : (Sht (matrices L) n).Sub ι} {g : GA (frank n) (Fld n)} (d : g.det = 1)
    (m : Sht.act (matrices L) (resGL n g) X ≠ X) : SquareField.fst L n ≠ SquareField.snd L n :=
  fun e => m (act_special (legFunctions_of_fst_eq_snd e X) d)

end SquareShtukaNotes2

#print axioms SquareShtukaNotes2.fst_eq_snd_iff
#print axioms SquareShtukaNotes2.fst_ne_snd_of_moved
#print axioms SquareShtukaNotes2.fst_ne_snd_of_special_moved
