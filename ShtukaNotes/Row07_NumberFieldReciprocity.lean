/- Follow-up to row 7 of the wish-list table (Scholze 1.4: explicit class field theory for every
number field). The library's `GaussianFoundations.Main.cyclotomic` is for ℚ. This file combines two
library theorems, `Automorphic.exists_part` and `Automorphic.Tower.exists_artin`, into one statement
of the same form for an arbitrary number field `F`. It is a reciprocity statement at ray-class
level `n`. It constructs no generators of class fields, so it is not explicit class field theory.
Written by an AI model (Claude). Checks against constantterm/gln at 9924a353.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[World L]` `[Sheaves L]` `[Places L]` `[Integers.Large L]` `[Field F]` `[NumberField F]`.
-/
import GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.Main

noncomputable section
namespace Row07
open GaussianFoundations GaussianFoundations.Integers Filter RayClassTheory Automorphic
open GaussianFoundations.Ideles (primeClass)

variable {τ : Maass.Scale} {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {W : Maass.AllFields τ L} (Γ : Ground W)
  {F : Type} [Field F] [NumberField F] (i : F →+* Motives.Qbar)

/-- For a number field `F` and a level `n ≠ 0`: there are a cover `N` of the integers with Lie flow
group `Z`, an open subgroup `P.S` of index `[F : ℚ]`, a quotient `q` of the idele classes of `F`
whose kernel lies in the level-`n` subgroup, and a continuous homomorphism `a : P.S → A` such that,
at most places, a Frobenius period sitting at `log N(𝔭)` lies in `P.S` and is sent by `a` to the
idele class of `𝔭`. -/
theorem number_field_reciprocity {n : ℕ} (ne : n ≠ 0) :
    ∃ (Z : Flow) (N : Cover Γ.Θ Z) (P : RayClassTheory.Part (primeDiv W i) N) (A : Flow) (q : Ideles.Onto F A)
      (a : P.S →ₜ* A), Z.Lie ∧ A.Lie ∧ (∀ c, q.map c = 1 → c ∈ Ideles.U F n) ∧
        Tower.Values (primeDiv W i) N a fun 𝔭 => q.map (primeClass 𝔭) := by
  obtain ⟨Z₀, N₀, ⟨P₀⟩⟩ := exists_part Γ i
  obtain ⟨Z', N', f, r, A, q, h⟩ := Tower.exists_artin Γ.hasNumberFields P₀ (Γ.ideleCode i ne).some
  obtain ⟨P', mem, -⟩ := P₀.exists_lift r h.choose_spec.1
  rw [← show P'.S = P₀.S.comap f.1 from Subgroup.ext mem] at h
  obtain ⟨a, lie, lieA, ker, val⟩ := h
  exact ⟨Z', N', P', A, q, a, lie, lieA, ker, val⟩

end Row07

#print axioms Row07.number_field_reciprocity
