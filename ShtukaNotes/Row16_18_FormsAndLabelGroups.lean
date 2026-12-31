/- Rows 16 and 18 of WISHLIST.md. Scholze section 4.4 (global Langlands) and Remark 4.7 (a
complex-linear notion of local system whose irreducible rank n objects see every cuspidal
automorphic representation of GL_n, Maass forms included).
Nearest gln statements: `FormsAsCovers.Statement.IsCover` (first conjunct of
`Results.cusp_forms_are_covers`) and `LanglandsGroupTheory.Represents` (in
`Results.cusp_forms_equiv_irreducible_representations`). `Results.Main` is not built here, so this
file checks the propositions and what they unfold to, not the proofs.
Written by an AI model (Claude). Checks against constantterm/gln at 9924a353.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. This file has no instance
arguments on `variable` lines; each statement shows its own binders.
-/
import GaussianModel.FormsAsCovers.Statement

open FormsAsCovers.Statement FormsOfAllRanks.Statement GaussianFoundations LanglandsGroupTheory

/-- The first conjunct of `Results.cusp_forms_are_covers`, word for word. -/
def row18_statement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∀ n ≥ 1, ∀ f : Eigenform n K, IsCover f

#check @IsCover
#check @LanglandsGroupTheory.Labels.Represents

/-- What `IsCover` gives: for every absolute cover in an equipped large model there are label
groups, and each has an irreducible unitary representation of dimension `n` whose Frobenius
eigenvalues are the form's parameters at almost every place. -/
theorem row18_unfold {n : ℕ} {E : Type} [Field E] [NumberField E] (f : Eigenform n E) (h : IsCover f)
    (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z)
    (eq : Equipped L) (abs : IsAbsolute N) (Λ : Labels N E) :
    ∃ ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ,
      (∀ᶠ v in Filter.cofinite, (∃ u, Λ.IsFrob v u) ∧ ∀ u, Λ.IsFrob v u → (ρ u).1.charpoly.roots = params f v) ∧
      ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, (ρ g).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤ :=
  (h L Θ Z N eq abs).2 Λ

#print axioms row18_unfold
