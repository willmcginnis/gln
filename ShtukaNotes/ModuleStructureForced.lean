import Motives.AbelianVarieties.Shtukas.Statement.RepresentationHasShtuka

/-!
The `Module ℤ_[ℓ] V` argument of `RepresentationHasShtuka` is forced by the scalar tower (see constantterm/gln issue 167).

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[Fact ℓ.Prime]` `[AddCommGroup V]` `[Module ℚ_[ℓ] V]`.
-/

/-! Re-check for issue #167: the `Module ℤ_[ℓ] V` argument of `RepresentationHasShtuka`
is forced by the scalar tower, so it carries no choice of lattice. -/

namespace LatticeNotes

variable {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]

/-- Under the scalar tower, the `ℤ_[ℓ]`-action is restriction of the `ℚ_[ℓ]`-action. -/
theorem zsmul_forced [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] (z : ℤ_[ℓ]) (v : V) :
    z • v = (algebraMap ℤ_[ℓ] ℚ_[ℓ] z) • v := (algebraMap_smul ℚ_[ℓ] z v).symm

/-- Any two `ℤ_[ℓ]`-module structures on `V` compatible with the `ℚ_[ℓ]`-structure have the same action. -/
theorem zsmul_unique (m₁ m₂ : Module ℤ_[ℓ] V)
    (h₁ : @IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V _ _ m₁.toSMul)
    (h₂ : @IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V _ _ m₂.toSMul) (z : ℤ_[ℓ]) (v : V) :
    m₁.toSMul.smul z v = m₂.toSMul.smul z v := by
  have a := @zsmul_forced ℓ _ V _ _ m₁ h₁ z v
  have b := @zsmul_forced ℓ _ V _ _ m₂ h₂ z v
  exact a.trans b.symm

end LatticeNotes
#print axioms LatticeNotes.zsmul_forced
#print axioms LatticeNotes.zsmul_unique
