import GaussianModel.FormsAsCovers.ShtukaSquare.Density.Square
import GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.Defs

/-!
A Frobenius acting on one factor only, in any model that receives the library's two-legged field
`Grand.Sht`, and on the library's `Joined L n`
(GaussianModel/FormsAsCovers/ShtukaGraph/JointVariety/Defs.lean:16). Follows `SquareCandidate.lean`.
All statements assume `[World L] [Arith L] [HasField n] [NeZero n]`.

* `not_exists_partial_of_leg₁`, `not_exists_partial_of_leg₂`: for every `Ω : Lin` with `Tensor` and every
  embedding `p` of `Sht (matrices L) n` in `Ω`, there is a real `u` such that no endomorphism `F` of `Ω`
  has both `F ∘ p = p ∘ Sht.flow u` and `F (p (leg Z)) = p (leg Z)` for every `Z` in the leg field.
* `Joined.not_exists_partial_left`: for every `J : Joined L n` there is a real `u` such that no
  endomorphism `F` of `J.Ω` has both `F ∘ J.left = J.left ∘ Sht.flow u` and `F ∘ J.right = J.right`.
* `flow_comp_const`: `Sht.flow ξ` composed with `Sht.const` is `Sht.const`.

Not treated here: the flow through `J.right` with the identity through `J.left`; and any object whose
base coordinate is not a leg. Nothing here constructs such an object or shows that none exists.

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
open FormsAsCovers.Graph
open scoped NumberField

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]

/-- The flow moves some element of the leg field (theta family; as in `SquareCandidate.lean`). -/
theorem exists_frob_ne (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] :
    ∃ (u : ℝ) (Z : L.Sub Unit), legField L n Z ∧ frob L u Z ≠ Z := by
  obtain ⟨s, t, ne⟩ := (thetaCode L).exists_ne
  exact ⟨t - s, (thetaCode L).A s, intField_le_legField L n (Integers.fieldOf_self (thetaCode L).A s),
    by rw [(closedFlow L).theta, add_sub_cancel]; exact fun e => ne e.symm⟩

/-- **Intrinsic obstruction, first leg.** For every model `Ω` receiving `Sht` by any embedding `p`, there is a
time `u` such that no endomorphism of `Ω` is `Sht.flow u` on the image of `p` while fixing the image of leg 1. -/
theorem not_exists_partial_of_leg₁ {Ω : Lin} [Tensor Ω] (p : SitedFieldEmbedding (Sht (matrices L) n) Ω) :
    ∃ u : ℝ, ¬∃ F : SitedFieldEmbedding Ω Ω, F.comp p = p.comp (Sht.flow _ n u) ∧
      ∀ Z : L.Sub Unit, legField L n Z → F (p (Sht.leg₁ L n Z)) = p (Sht.leg₁ L n Z) := by
  obtain ⟨u, Z, z, ne⟩ := exists_frob_ne L n
  refine ⟨u, fun ⟨F, a, fix⟩ => ne ?_⟩
  have e := (congr($a (Sht.leg₁ L n Z))).symm.trans (fix Z z)
  simp only [SitedFieldEmbedding.comp_apply] at e
  rw [Sht.flow_leg₁ z] at e
  exact ((Sht.leg₁ L n).toPartialRankEmbedding.eq_iff (legField_frob z u) z).1 (p.eq_iff.1 e)

/-- **Intrinsic obstruction, second leg.** Same with leg 2 as the base coordinate. -/
theorem not_exists_partial_of_leg₂ {Ω : Lin} [Tensor Ω] (p : SitedFieldEmbedding (Sht (matrices L) n) Ω) :
    ∃ u : ℝ, ¬∃ F : SitedFieldEmbedding Ω Ω, F.comp p = p.comp (Sht.flow _ n u) ∧
      ∀ Z : L.Sub Unit, legField L n Z → F (p (Sht.leg₂ L n Z)) = p (Sht.leg₂ L n Z) := by
  obtain ⟨u, Z, z, ne⟩ := exists_frob_ne L n
  refine ⟨u, fun ⟨F, a, fix⟩ => ne ?_⟩
  have e := (congr($a (Sht.leg₂ L n Z))).symm.trans (fix Z z)
  simp only [SitedFieldEmbedding.comp_apply] at e
  rw [Sht.flow_leg₂ z] at e
  exact ((Sht.leg₂ L n).toPartialRankEmbedding.eq_iff (legField_frob z u) z).1 (p.eq_iff.1 e)

/-- **`Joined`, left factor alone**: for some real `u`, no endomorphism of `J.Ω` is `Sht.flow u` through
`J.left` (the rank-`n` factor) and the identity through `J.right` (the `base n` factor); the proof uses `J.leg₁`. (At `u = 0`
the identity is such an endomorphism.) -/
theorem Joined.not_exists_partial_left (J : Joined L n) :
    ∃ u : ℝ, ¬∃ F : SitedFieldEmbedding J.Ω J.Ω, F.comp J.left = J.left.comp (Sht.flow _ n u) ∧ F.comp J.right = J.right := by
  obtain ⟨u, h⟩ := not_exists_partial_of_leg₁ (L := L) (n := n) J.left
  exact ⟨u, fun ⟨F, a, b⟩ => h ⟨F, a, fun Z z => by rw [J.leg₁ z]; exact congr($b _)⟩⟩

omit [NeZero n] in
/-- The trivial one-sided statement that does hold: the flow on `Sht` is the identity on the constants. -/
theorem flow_comp_const (ξ : ℝ) : (Sht.flow (matrices L) n ξ).comp (Sht.const _ n) = Sht.const _ n :=
  SitedFieldEmbedding.ext fun _ _ C => by simp

end SquareShtukaNotes2

#print axioms SquareShtukaNotes2.not_exists_partial_of_leg₁
#print axioms SquareShtukaNotes2.not_exists_partial_of_leg₂
#print axioms SquareShtukaNotes2.Joined.not_exists_partial_left
#print axioms SquareShtukaNotes2.flow_comp_const
