/- Follow-up to row 1 of the wish-list table (Scholze 1.1: primes as closed orbits of length log p).
The library's `Statement.ClosedOrbits` gives one closed orbit of length `log p` only for primes
`p ≥ p₀`. These lemmas, ours and not the library's, separate the two halves of that clause:
uniqueness holds for every prime (indeed for every length) once the curve has `Zeros`; only
existence is restricted to large primes.
Written by an AI model (Claude). Checks against constantterm/gln at 9924a353.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[World L]` `[Sheaves L]` `[Places L]` `[MovingDivisors c]` `[Graphs c]` `[GraphBoxes c]`.
-/
import GaussianModel.Foundations.Main

noncomputable section
namespace GaussianFoundations.Row01
open Filter Topology Galois Integers GaussianFoundations.Statement

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

/-- `p₀` carries no minimality: a `ClosedOrbits` package stays one when `p₀` is raised. -/
theorem closedOrbits_mono {c : Curve L Z} {D : PrimeDivisors L Nat.Primes} {p₀ q₀ : ℕ} {Fr : ℕ → Z}
    (h : ClosedOrbits c D p₀ Fr) (le : p₀ ≤ q₀) : ClosedOrbits c D q₀ Fr :=
  ⟨h.pos, fun p hp l => h.unique p hp (le.trans l), h.likely⟩

/-- The clause as an "all but finitely many primes" statement. -/
theorem eventually_one_closed_orbit {c : Curve L Z} {D : PrimeDivisors L Nat.Primes} {p₀ : ℕ} {Fr : ℕ → Z}
    (h : ClosedOrbits c D p₀ Fr) : ∀ᶠ p : ℕ in atTop, p.Prime →
      ∃ v : c.Periodic, v.period = Fr p ∧ ∀ v' : c.Periodic, Z.pos v'.period = Real.log p → v' ≈ v :=
  (eventually_ge_atTop p₀).mono fun p l hp => h.unique p hp l

variable (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c]

/-- Uniqueness with no restriction: two closed orbits of the same length are equivalent. -/
theorem at_most_one_orbit (zeros : c.Zeros) {ℓ : ℝ} (v v' : c.Periodic) (h : Z.pos v.period = ℓ)
    (h' : Z.pos v'.period = ℓ) : v' ≈ v := zeros.orbit v' v (h'.trans h.symm)

/-- For every natural number `p` (in particular every prime, small ones included): either no closed
orbit has length `log p`, or exactly one does and its period is `Fr p`. -/
theorem exists_frobenius_all (zeros : c.Zeros) : ∃ Fr : ℕ → Z, (∀ p, Z.pos (Fr p) = Real.log p) ∧
    ∀ p : ℕ, (∃ v : c.Periodic, Z.pos v.period = Real.log p) →
      ∃ v : c.Periodic, v.period = Fr p ∧ ∀ v' : c.Periodic, Z.pos v'.period = Real.log p → v' ≈ v := by
  have ex (p : ℕ) : ∃ u, Z.pos u = Real.log p ∧
      ((∃ v : c.Periodic, Z.pos v.period = Real.log p) → ∃ v : c.Periodic, v.period = u) := by
    by_cases h : ∃ v : c.Periodic, Z.pos v.period = Real.log p
    exacts [h.elim fun v e => ⟨_, e, fun _ => ⟨v, rfl⟩⟩, ⟨_, Z.pos_real _, h.elim⟩]
  choose Fr pos ex using ex
  exact ⟨Fr, pos, fun p h => (ex p h).imp fun v e =>
    ⟨e, fun v' k => at_most_one_orbit c zeros v v' (by rw [e, pos]) k⟩⟩

end GaussianFoundations.Row01

#print axioms GaussianFoundations.Row01.closedOrbits_mono
#print axioms GaussianFoundations.Row01.eventually_one_closed_orbit
#print axioms GaussianFoundations.Row01.at_most_one_orbit
#print axioms GaussianFoundations.Row01.exists_frobenius_all
