import GaussianModel.AllRanks.ShtukaField.Legs
import Motives.AbelianVarieties.Shtukas.Statement.RepresentationHasShtuka

/-!
An attempt to assemble an "absolute shtuka" in the shape of Definition 2.5 of Scholze, "Shtukas over
Spec(Z): Ein Jugendtraum" (legs, a bundle, a Frobenius identification away from the graphs of the legs),
out of this library's own pieces. `AbsoluteShtukaCandidate` is our encoding of the definition in the
library's language; it is not the library's and not Scholze's. What is inhabited: `grandPartial` (the two
legs of `Grand.Sht` with the flow; no bundle) and `latticeCandidate` (the lattice shtuka of a Galois
representation, from `RepresentationHasShtuka`; a bundle with a Frobenius identification at every good
prime; no legs). No inhabitant of `AbsoluteShtukaCandidate` is constructed: `GrandCompletion` names what
is missing.

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[World L]` `[Arith L]` `[HasField n]` `[NeZero n]` `[Finite ι]` `[Fact ℓ.Prime]`
`[Field K]` `[NumberField K]` `[AddCommGroup V]` `[Module ℚ_[ℓ] V]` `[Module ℤ_[ℓ] V]`
`[IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]`.
-/

noncomputable section
namespace AbsoluteShtukaNotes
open GaussianFoundations GaussianFoundations.Galois

/-- Clause (i) of Definition 2.5 plus the Frobenius on the parameter side, in gln's language. -/
structure PartialShtuka (X : Lin) [Sited X] where
  dom : SubField X
  S : Lin
  [tensorS : Tensor S]
  legs : ℕ
  leg : Fin legs → PartialFieldEmb dom S
  frobX : ℝ → PartialFieldEmb dom X
  dom_frobX : ∀ (ξ : ℝ) {ι : Type} [Finite ι] {Z : X.Sub ι}, dom Z → dom (frobX ξ Z)
  frobS : ℝ → SitedFieldEmbedding S S
  frob_leg : ∀ (i : Fin legs) (ξ : ℝ) {ι : Type} [Finite ι] {Z : X.Sub ι}, dom Z → frobS ξ (leg i Z) = leg i (frobX ξ Z)

attribute [instance] PartialShtuka.tensorS

structure AbsoluteShtukaCandidate (X : Lin) [Sited X] extends PartialShtuka X where
  XS : Lin
  [worldXS : World XS]
  pr₁ : PartialFieldEmb dom XS
  pr₂ : SitedFieldEmbedding S XS
  FS : ℝ → SitedFieldEmbedding XS XS
  FS_pr₁ : ∀ (ξ : ℝ) {ι : Type} [Finite ι] {Z : X.Sub ι}, dom Z → FS ξ (pr₁ Z) = pr₁ Z
  FS_pr₂ : ∀ (ξ : ℝ) {ι : Type} [Finite ι] (Y : S.Sub ι), FS ξ (pr₂ Y) = pr₂ (frobS ξ Y)
  Γ : Fin legs → XS.Div
  graph : ∀ (i : Fin legs) {ι : Type} [Finite ι] {Z : X.Sub ι}, dom Z → distAt (Γ i) (pr₁ Z) (pr₂ (leg i Z)) = 0
  rank : ℕ
  E : XS.Sub (Fin rank)
  bdl : Bdl E
  rk_E : rk E = rank
  ξ₀ : ℝ
  ξ₀_ne : ξ₀ ≠ 0
  phi : ∀ V : XS.Div, (∀ i, V ⊓ Γ i = 0) → distAt V (FS ξ₀ E) E = 0


section RouteA
open Grand 𝔸 Far
variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n]

/-- Route A: the two legs of `Grand.Sht`, with the library's flows as Frobenius on both sides. -/
def grandPartial : PartialShtuka L where
  dom := legField L n
  S := Sht (matrices L) n
  legs := 2
  leg := ![Sht.leg₁ L n, Sht.leg₂ L n]
  frobX ξ := (frob L ξ).restrict (legField_le_closure L n)
  dom_frobX ξ _ _ _ h := legField_frob h ξ
  frobS := Sht.flow _ n
  frob_leg i ξ _ _ _ h := by
    fin_cases i
    · exact Sht.flow_leg₁ h ξ
    · exact Sht.flow_leg₂ h ξ

variable {L n} {ι : Type} [Finite ι] {Z : L.Sub ι}

/-- Non-degeneracy: the two legs differ at `Z` as soon as some `g ∈ linearGL n` has `frob (log |det g|)` moving `Z`. -/
theorem grandPartial_legs_ne (h : legField L n Z) {g : GL (Fin n) 𝔸} (m : g ∈ linearGL n)
    (mv : frob L (absDet g).log Z ≠ Z) : (grandPartial L n).leg (0 : Fin 2) Z ≠ (grandPartial L n).leg (1 : Fin 2) Z := by
  intro e
  have e' : Sht.leg₁ L n Z = Sht.leg₂ L n Z := e
  have a := Sht.act_leg₂ h m
  rw [← e', Sht.act_leg₁ h g, e'] at a
  exact mv (((Sht.leg₂ L n).toPartialRankEmbedding.eq_iff h (legField_frob h _)).1 a).symm

variable (L n) in
/-- What route A lacks: clauses (ii) and (iii) on top of `grandPartial`. -/
structure GrandCompletion extends AbsoluteShtukaCandidate L where
  eq : toPartialShtuka = grandPartial L n

/-- Conditional candidate: any completion of the `Grand.Sht` legs is an `AbsoluteShtukaCandidate`. -/
def candidate (c : GrandCompletion L n) : AbsoluteShtukaCandidate L := c.toAbsoluteShtukaCandidate

end RouteA

section RouteB
open ShtukaTheory ShtukaTheory.Statement Weights.Statement Filter

variable (W : HeightedPlaceSystem) {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
  [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V)

/-- Route B: the lattice shtuka of a Galois representation, as data. -/
structure LatticeShtuka (θ : ℝ) where
  tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]
  Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)
  tr_eq : ∀ x, tr x = LinearMap.trace ℚ_[ℓ] V x.1
  isShtuka : ∀ (I : Index) (s : I → ℝ), (∀ i, 0 < s i) → ShtukaOf W ρ θ tr Z I s

variable {W ρ}

def latticeCandidate (h : RepresentationHasShtuka W) [FiniteDimensional ℚ_[ℓ] V] [Nontrivial V] (C θ : ℝ)
    (h₁ : IsNumberFieldGaloisRepresentation ρ) (h₂ : ρ.IsSemisimpleRepresentation) (h₃ : 0 ≤ θ)
    (h₄ : ∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ)) :
    LatticeShtuka W ρ θ :=
  let e := h ℓ K V ρ C θ h₁ h₂ h₃ h₄
  ⟨e.choose, e.choose_spec.choose, e.choose_spec.choose_spec.1, e.choose_spec.choose_spec.2⟩

/-- Clause (iii) at every good prime: Frobenius conjugation carries the lattice at scale `p^j * s`
to the lattice at scale `s` and back, with defect `0`, in the fibre at `ω`. -/
theorem LatticeShtuka.frobenius_iso {θ : ℝ} (X : LatticeShtuka W ρ θ) (I : Index) (s : I → ℝ) (pos : ∀ i, 0 < s i)
    (ω F) (j : I → ℕ) (hF : FrobAt W ρ ω F) :
    let s' i := (W.char (ω i) : ℝ) ^ j i * s i
    let conj g := LinearMap.mulLeftRight ℤ_[ℓ] (matrixOf ρ g, matrixOf ρ g⁻¹)
    (W.fibre I ω s).Bdd (X.Z ∘ s') (X.Z ∘ s) (fun i => conj (F i ^ j i)) 0 ∧
    (W.fibre I ω s).Bdd (X.Z ∘ s) (X.Z ∘ s') (fun i => conj (F i ^ j i)⁻¹) 0 :=
  (X.isShtuka I s pos).frobenius ω F j hF

/-- Non-degeneracy: the trace form of the lattice shtuka is not zero. -/
theorem LatticeShtuka.tr_ne_zero [FiniteDimensional ℚ_[ℓ] V] [Nontrivial V] {θ : ℝ} (X : LatticeShtuka W ρ θ) : X.tr ≠ 0 := by
  intro e
  have h := X.tr_eq 1
  rw [e] at h
  simp only [LinearMap.zero_apply, OneMemClass.coe_one] at h
  rw [LinearMap.trace_one] at h
  have : (Module.finrank ℚ_[ℓ] V : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  exact this (by simpa using h.symm)

end RouteB
end AbsoluteShtukaNotes
#print axioms AbsoluteShtukaNotes.latticeCandidate
#print axioms AbsoluteShtukaNotes.LatticeShtuka.frobenius_iso
#print axioms AbsoluteShtukaNotes.LatticeShtuka.tr_ne_zero
#print axioms AbsoluteShtukaNotes.grandPartial
#print axioms AbsoluteShtukaNotes.grandPartial_legs_ne
#print axioms AbsoluteShtukaNotes.candidate
