/- Follow-up to row 7, closed form: the reciprocity statement of `Row07_NumberFieldReciprocity.lean`
with the model supplied by the library's own existence theorems (`RayClassTheory.exists_ground`,
`GaussianFoundations.Large.exists_large`), so that no hypothesis about a model remains.
Written by an AI model (Claude). Checks against constantterm/gln at 9924a353.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. This file has no instance
arguments on `variable` lines; each statement shows its own binders.
-/
import GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.Main
import GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodes
noncomputable section
namespace Row07
open GaussianFoundations GaussianFoundations.Integers Filter RayClassTheory Automorphic Maass
open GaussianFoundations.Ideles (primeClass)

theorem exists_number_field_reciprocity {F : Type} [Field F] [NumberField F] (i : F →+* Motives.Qbar) {n : ℕ} (ne : n ≠ 0) :
    ∃ (τ : Scale) (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (_ : Integers.Large L) (W : AllFields τ L) (Γ : Ground W)
      (Z : Flow) (N : Cover Γ.Θ Z) (P : RayClassTheory.Part (primeDiv W i) N) (A : Flow) (q : Ideles.Onto F A)
      (a : P.S →ₜ* A), Z.Lie ∧ A.Lie ∧ (∀ c, q.map c = 1 → c ∈ Ideles.U F n) ∧
        Tower.Values (primeDiv W i) N a fun 𝔭 => q.map (primeClass 𝔭) := by
  obtain ⟨τ, L₀, _, W, G, swaps, -, -⟩ := exists_ground
  obtain ⟨L, _, φ, -, large⟩ := GaussianFoundations.Large.exists_large G.Θ.primes swaps
  let Γ := G.map φ
  obtain ⟨Z₀, N₀, ⟨P₀⟩⟩ := exists_part Γ i
  obtain ⟨Z', N', f, r, A, q, h⟩ := Tower.exists_artin Γ.hasNumberFields P₀ (Γ.ideleCode i ne).some
  obtain ⟨P', mem, -⟩ := P₀.exists_lift r h.choose_spec.1
  rw [← show P'.S = P₀.S.comap f.1 from Subgroup.ext mem] at h
  obtain ⟨a, lie, lieA, ker, val⟩ := h
  exact ⟨τ, L, _, inferInstance, inferInstance, large, _, Γ, Z', N', P', A, q, a, lie, lieA, ker, val⟩

end Row07

#print axioms Row07.exists_number_field_reciprocity
