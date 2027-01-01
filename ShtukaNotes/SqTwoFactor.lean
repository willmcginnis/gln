import GaussianModel.FormsAsCovers.FibrePowers.Cover.Heights
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.OneLeg

/-!
The library's square of a cover field against the `TwoFactor` of upstream issue 290 (OURS).

`TwoFactor` below is copied field for field from the Lean block in the text of
https://github.com/constantterm/gln/issues/290 (there in the namespace `BeyondSketch`), so that this file
imports only the library (gln at 9924a353): two modules.

The library side (`GaussianModel/FormsAsCovers/FibrePowers/Cover/Defs.lean`): for a cover field `F`, the
object `F.Sq` with two embeddings `F.leg₁`, `F.leg₂` of `F.lin`, a two-parameter family `F.flows s t` moving
the first leg by the flow of `F` at time `s` and the second at time `t`, and `F.swap` exchanging the legs.

What is proved: nine of the ten fields of `TwoFactor` hold for `F.Sq` for every cover field (`sq_fields`
lists six statements; the first three fields are data). The field `meet` is a hypothesis of `sqTwoFactor`;
`meet_of_fixed` derives it from the statement that every element of `F.lin` fixed by the whole flow of `F`
is a constant. For cover fields with the library's class `IsCover` that statement is the library's
`consts_of_fixed` (`GaussianModel/FormsAsCovers/MainTheorem/PiecesTheorem/AlgebraicClosure/OneLeg.lean`),
so `sqTwoFactorOfCover` has no hypothesis beyond `[IsCover F]`. The library's instances of `IsCover` include
`CoverField.of N` and `CoverField.closure L`.

This is over the cover field `F.lin`, not over `Sht (matrices L) n`; no height statement is made.
The pointer to the library's square came from the AI-written reading guides made at M. O. Rubinstein's request
(see `COMPARISON.md`).
-/

noncomputable section
namespace SqTwoFactor
open FormsAsCovers.Powers GaussianFoundations GaussianFoundations.Galois Maass Grand

/-- Two copies of `S` in `Ω` that agree on `k`, with a flow on each copy separately
(the structure of upstream issue 290, copied). -/
structure TwoFactor (S Ω : Lin) [Tensor S] [Tensor Ω] [Complete S] (k : SubField S)
    (flow : ℝ → SitedFieldEmbedding S S) where
  fst : SitedFieldEmbedding S Ω
  snd : SitedFieldEmbedding S Ω
  Φ : ℝ × ℝ → SitedFieldEmbedding Ω Ω
  Φ_fst : ∀ p, (Φ p).comp fst = fst.comp (flow p.1)
  Φ_snd : ∀ p, (Φ p).comp snd = snd.comp (flow p.2)
  Φ_zero : Φ 0 = .id Ω
  Φ_add : ∀ p q, (Φ p).comp (Φ q) = Φ (p + q)
  meet : fst.range ⊓ snd.range ≤ k.image snd
  agree : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : S.Sub ι⦄, k X → fst X = snd X
  generated : fst.range ⊔ snd.range = ⊤

variable {L : Lin} [World L] [Arith L] (F : CoverField L)

/-- The library's square of a cover field is a `TwoFactor`, given the one field we did not find
stated in the library as such: the two legs meet only in the constants. -/
def sqTwoFactor (meet : F.leg₁.range ⊓ F.leg₂.range ≤ F.consts.image F.leg₂) :
    TwoFactor F.lin F.Sq F.consts F.flow where
  fst := F.leg₁
  snd := F.leg₂
  Φ p := F.flows p.1 p.2
  Φ_fst p := SitedFieldEmbedding.ext fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, CoverField.flows_leg₁]
  Φ_snd p := SitedFieldEmbedding.ext fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, CoverField.flows_leg₂]
  Φ_zero := SitedFieldEmbedding.ext fun _ _ A => by
    simp only [Prod.fst_zero, Prod.snd_zero, CoverField.flows_zero, SitedFieldEmbedding.id_apply]
  Φ_add p q := SitedFieldEmbedding.ext fun _ _ A => by
    simp only [SitedFieldEmbedding.comp_apply, CoverField.flows_flows, Prod.fst_add, Prod.snd_add]
  meet := meet
  agree := by
    rintro ι _ _ ⟨C, -, rfl⟩
    rw [CoverField.leg₁_const, CoverField.leg₂_const]
  generated := F.legs_sup

/-- Without `meet`: every other field of `TwoFactor` holds for the square, unconditionally. -/
theorem sq_fields :
    (∀ p : ℝ × ℝ, (F.flows p.1 p.2).comp F.leg₁ = F.leg₁.comp (F.flow p.1)) ∧
    (∀ p : ℝ × ℝ, (F.flows p.1 p.2).comp F.leg₂ = F.leg₂.comp (F.flow p.2)) ∧
    F.flows 0 0 = .id F.Sq ∧
    (∀ p q : ℝ × ℝ, (F.flows p.1 p.2).comp (F.flows q.1 q.2) = F.flows (p.1 + q.1) (p.2 + q.2)) ∧
    (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.lin.Sub ι⦄, F.consts X → F.leg₁ X = F.leg₂ X) ∧
    F.leg₁.range ⊔ F.leg₂.range = ⊤ :=
  ⟨fun p => SitedFieldEmbedding.ext fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, CoverField.flows_leg₁],
   fun p => SitedFieldEmbedding.ext fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, CoverField.flows_leg₂],
   SitedFieldEmbedding.ext fun _ _ A => by simp only [CoverField.flows_zero, SitedFieldEmbedding.id_apply],
   fun p q => SitedFieldEmbedding.ext fun _ _ A => by simp only [SitedFieldEmbedding.comp_apply, CoverField.flows_flows],
   by rintro ι _ _ ⟨C, -, rfl⟩; rw [CoverField.leg₁_const, CoverField.leg₂_const],
   F.legs_sup⟩

/-- Extra structure the square has beyond `TwoFactor`: a swap of the two legs that exchanges the two flows,
and two heights on the square, exchanged by the swap by definition. -/
theorem sq_swap :
    (∀ ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι), F.swap (F.leg₁ X) = F.leg₂ X ∧ F.swap (F.leg₂ X) = F.leg₁ X) ∧
    (∀ (s t : ℝ) ⦃ι : Type⦄ [Finite ι] (A : F.Sq.Sub ι), F.swap (F.flows s t A) = F.flows t s (F.swap A)) :=
  ⟨fun _ _ X => ⟨F.swap_leg₁ X, F.swap_leg₂ X⟩, fun s t _ _ A => F.swap_flows s t A⟩

/-- `meet` reduces to a statement about one copy: every element fixed by the whole flow is a constant. -/
theorem meet_of_fixed
    (fixed : ∀ ⦃ι : Type⦄ [Finite ι] (B : F.lin.Sub ι), (∀ t, F.flow t B = B) → F.consts B) :
    F.leg₁.range ⊓ F.leg₂.range ≤ F.consts.image F.leg₂ := fun ι _ X ⟨⟨A, _, a⟩, ⟨B, _, b⟩⟩ => by
  have k (t : ℝ) : F.flow t B = B := F.leg₂.isometry.injective (by
    rw [← CoverField.flows_leg₂ F 0 t B, b, ← a, CoverField.flows_leg₁, CoverField.flow_zero])
  exact ⟨B, fixed B k, b⟩

/-- For a cover field with the library's `IsCover`, the square is a `TwoFactor` with nothing assumed:
`meet` follows from the library's `consts_of_fixed`. -/
def sqTwoFactorOfCover [FormsAsCovers.Summit.Closed.IsCover F] : TwoFactor F.lin F.Sq F.consts F.flow :=
  sqTwoFactor F (meet_of_fixed F fun _ _ _ h => FormsAsCovers.Summit.Closed.consts_of_fixed (F := F) h)

#print axioms SqTwoFactor.meet_of_fixed
#print axioms SqTwoFactor.sqTwoFactorOfCover

#print axioms SqTwoFactor.sqTwoFactor
#print axioms SqTwoFactor.sq_fields
#print axioms SqTwoFactor.sq_swap
#check @CoverField.height₁
#check @CoverField.height₂
end SqTwoFactor
