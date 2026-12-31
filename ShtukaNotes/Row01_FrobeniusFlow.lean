/- Row 1 of WISHLIST.md. Scholze section 1.1: the integers as a space with a Frobenius flow whose
closed orbits are the primes, the orbit of p having length log p.
Nearest gln statement: `GaussianFoundations.Main.theorems234`, in gln's own model of the integers.
Written by an AI model (Claude). Checks against constantterm/gln at 9924a353.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[World L]` `[Sheaves L]` `[Places L]`.
-/
import GaussianModel.Foundations.Main

namespace GaussianFoundations.Statement
open Filter Topology Galois Integers

/-- The library's theorem, restated under a descriptive name. -/
theorem row01_field_of_integers : FieldOfIntegers := Main.theorems234

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}
  {D : PrimeDivisors L Nat.Primes} {p₀ : ℕ} {Fr : ℕ → Z}

/-- In a `ClosedOrbits` package the Frobenius element of `p` sits at flow position `log p`. -/
theorem row01_frobenius_at_log (h : ClosedOrbits c D p₀ Fr) (p : ℕ) : Z.pos (Fr p) = Real.log p := h.pos p

/-- For a prime `p ≥ p₀` there is a periodic point with period `Fr p`, and every periodic point whose
period sits at `log p` is equivalent to it: one closed orbit of length `log p`. -/
theorem row01_one_closed_orbit (h : ClosedOrbits c D p₀ Fr) {p : ℕ} (hp : p.Prime) (le : p₀ ≤ p) :
    ∃ v : c.Periodic, v.period = Fr p ∧ ∀ v' : c.Periodic, Z.pos v'.period = Real.log p → v' ≈ v :=
  h.unique p hp le

end GaussianFoundations.Statement

#print axioms GaussianFoundations.Statement.row01_field_of_integers
#print axioms GaussianFoundations.Statement.row01_frobenius_at_log
#print axioms GaussianFoundations.Statement.row01_one_closed_orbit
