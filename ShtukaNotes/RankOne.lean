import GaussianModel.FormsAsCovers.ShtukaSquare.Density.Square

/-!
Rank one: when `frank n = 1`, the two projections of the library's `SquareField L n`
(GaussianModel/FormsAsCovers/ShtukaSquare/Density/Square.lean:128) are the same map.
Follows `SquareProjections.lean`. All statements assume `[World L] [Arith L] [HasField n] [NeZero n]`.

* `act_global_scalar`: a scalar global point fixes every element of `Sht (matrices L) n`.
* `legFunctions_of_frank_eq_one`: if `frank n = 1`, every element of `Sht (matrices L) n` lies in
  `legFunctions`, that is, is fixed by every global point.
* `fst_eq_snd_of_frank_eq_one`: if `frank n = 1`, `SquareField.fst L n = SquareField.snd L n`.

So for `frank n = 1` the square has one projection, not two. The statement
`not_exists_partial_frobSquare` of `SquareCandidate.lean` still holds there, but it says nothing about
a second factor: with `fst = snd` its two conditions on `φ` give `fst = fst ∘ Sht.flow u`.
Nothing here treats `2 ≤ frank n`; see `Moved.lean`, which proves that the projections differ there.

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[World L]` `[Arith L]` `[HasField n]` `[NeZero n]` `[Finite ι]`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SquareShtukaNotes3
open FormsAsCovers.Blur.Dense Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far Matrix
open scoped NumberField
open RamanujanBound.Cusp (GA global)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]

/-- A scalar global point fixes every element of `Sht`. -/
theorem act_global_scalar (c : (Fld n)ˣ) (X : (Sht (matrices L) n).Sub ι) :
    Sht.act (matrices L) (resGL n (global (GeneralLinearGroup.scalar (Fin (frank n)) c))) X = X := by
  have : resGL n (global (GeneralLinearGroup.scalar (Fin (frank n)) c)) = multGL n c := by
    rw [← ideleGL_diag, ideleGL_eq]
    exact congrArg _ (Units.ext (by
      ext i j
      simp [global, GaussianFoundations.Ideles.diag, Matrix.diagonal_apply, apply_ite]
      split_ifs <;> simp_all))
  rw [this]; exact Sht.act_multGL X c

/-- With a one-point index, every invertible matrix is scalar. -/
theorem eq_scalar_of_subsingleton {k : ℕ} [Subsingleton (Fin k)] {F : Type} [Field F] (γ : GL (Fin k) F) :
    ∃ c : Fˣ, γ = GeneralLinearGroup.scalar (Fin k) c := by
  rcases isEmpty_or_nonempty (Fin k) with e | ⟨⟨i⟩⟩
  · exact ⟨1, Units.ext (Matrix.ext fun i => (IsEmpty.false i).elim)⟩
  · have u : IsUnit (γ.1 i i) := by
      have := γ.isUnit.map (Matrix.detMonoidHom (n := Fin k) (R := F))
      have d : γ.1.det = γ.1 i i := by
        haveI : Unique (Fin k) := ⟨⟨i⟩, fun j => Subsingleton.elim _ _⟩
        rw [Matrix.det_unique]; exact congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      simpa [d] using this
    refine ⟨u.unit, Units.ext (Matrix.ext fun a b => ?_)⟩
    obtain rfl := Subsingleton.elim a i
    obtain rfl := Subsingleton.elim b a
    simp

/-- **Rank one**: if `frank n = 1`, every element of `Sht` is a leg function. -/
theorem legFunctions_of_frank_eq_one (h : frank n = 1) (X : (Sht (matrices L) n).Sub ι) : legFunctions (matrices L) n X := by
  haveI : Subsingleton (Fin (frank n)) := by rw [h]; infer_instance
  refine legFunctions_iff.2 fun γ => ?_
  obtain ⟨c, rfl⟩ := eq_scalar_of_subsingleton γ
  exact act_global_scalar c X

/-- **Rank one**: if `frank n = 1`, the two projections of the square coincide. -/
theorem fst_eq_snd_of_frank_eq_one (h : frank n = 1) : SquareField.fst L n = SquareField.snd L n :=
  SitedFieldEmbedding.ext fun _ _ X => (SquareField.isSquare (L := L) (n := n)).same (legFunctions_of_frank_eq_one h X)

end SquareShtukaNotes3

#print axioms SquareShtukaNotes3.act_global_scalar
#print axioms SquareShtukaNotes3.legFunctions_of_frank_eq_one
#print axioms SquareShtukaNotes3.fst_eq_snd_of_frank_eq_one
