import GaussianModel.AllRanks.ShtukaField.Legs

/-!
Route D of our attempt to put the clauses of Definition 2.5 of Scholze, "Shtukas over Spec(Z): Ein
Jugendtraum", on one object built from this library. Everything named here is OUR definition, written
on top of the library; it is not the library's and it is not Scholze's. We do not build the product
X_S. In its place, a "bundle" is a rank-one subobject `Z` of the base `L` lying in the leg field, its
Frobenius pullback is `frob L ξ Z`, its restrictions to the two graphs are `leg₁ Z` and `leg₂ Z`, and
"φ at a divisor `V`" is the library's distance `distAt V (frob L ξ Z) Z`. What is and is not obtained
is stated lemma by lemma. Nothing here is claimed to be an absolute shtuka.

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[World L]` `[Arith L]` `[HasField n]` `[NeZero n]`.
-/

noncomputable section
namespace AbsoluteShtukaNotes2
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far

variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n]

/-- OURS, for clause (ii) of Definition 2.5 in rank one: a bundle on the base, lying in the leg field so
that both legs can pull it back. Not satisfied by everything: `Bdl` and `legField` are real conditions. -/
structure LegBundle where
  Z : L.Sub Unit
  mem : legField L n Z
  bdl : Bdl Z

namespace LegBundle
variable {L n}

/-- OURS: the Frobenius pullback of a bundle, at real time `ξ` (the library's flow). -/
def twist (E : LegBundle L n) (ξ : ℝ) : LegBundle L n where
  Z := frob L ξ E.Z
  mem := legField_frob E.mem ξ
  bdl := (bdl_frob_and_ht_frob_eq (legField_le_closure L n E.mem) E.bdl ξ).1

/-- Library fact, restated: the Frobenius pullback multiplies the height by `exp ξ`. -/
theorem ht_twist (E : LegBundle L n) (ξ : ℝ) : ht (E.twist ξ).Z = Real.exp ξ * ht E.Z :=
  (bdl_frob_and_ht_frob_eq (legField_le_closure L n E.mem) E.bdl ξ).2

/-- Library fact, restated: on the graph of the first leg, the flow of `Sht` is the Frobenius pullback. -/
theorem flow_leg₁ (E : LegBundle L n) (ξ : ℝ) : Sht.flow _ n ξ (Sht.leg₁ L n E.Z) = Sht.leg₁ L n (E.twist ξ).Z :=
  Sht.flow_leg₁ E.mem ξ

/-- Library fact, restated: the same on the graph of the second leg. -/
theorem flow_leg₂ (E : LegBundle L n) (ξ : ℝ) : Sht.flow _ n ξ (Sht.leg₂ L n E.Z) = Sht.leg₂ L n (E.twist ξ).Z :=
  Sht.flow_leg₂ E.mem ξ

/-- OURS, for clause (iii): how far the Frobenius pullback is from the bundle at the divisor `V`. -/
def defect (E : LegBundle L n) (V : L.Div) (ξ : ℝ) : ℝ := distAt V (E.twist ξ).Z E.Z

/-- OURS, the leg-free form of clause (iii): the Frobenius pullback is the bundle itself, at every time. -/
def IsFixed (E : LegBundle L n) : Prop := ∀ ξ, (E.twist ξ).Z = E.Z

/-- A bundle is Frobenius-fixed exactly when it has height zero (`Neutral`). So `IsFixed` is a real
condition, and a bundle of positive height always has a non-trivial Frobenius pullback. -/
theorem isFixed_iff_neutral (E : LegBundle L n) : E.IsFixed ↔ Neutral E.Z := by
  refine ⟨fun h => ⟨E.bdl, ?_⟩, fun h ξ => (closedFlow L).neutral ξ h⟩
  have e := E.ht_twist 1
  rw [h 1] at e
  have : Real.exp 1 ≠ 1 := by simp
  have : (Real.exp 1 - 1) * ht E.Z = 0 := by linarith
  rcases mul_eq_zero.1 this with a | a
  · exact absurd (sub_eq_zero.1 a) ‹_›
  · exact a

/-- The defect of a Frobenius-fixed bundle vanishes at every divisor where the distance of a subobject
to itself vanishes. (We do not prove `distAt V Z Z = 0` in general; it is the hypothesis `self`.) -/
theorem defect_eq_zero_of_isFixed (E : LegBundle L n) (h : E.IsFixed) (V : L.Div) (ξ : ℝ)
    (self : distAt V E.Z E.Z = 0) : E.defect V ξ = 0 := by
  rw [defect, h ξ]; exact self

variable (L n) in
/-- The trivial inhabitant: the whole space. It is Frobenius-fixed. -/
def unit : LegBundle L n where
  Z := ⊤
  mem := (legField L n).top
  bdl := (Neutral.top : Neutral (⊤ : L.Sub Unit)).1

theorem unit_isFixed : (unit L n).IsFixed := (isFixed_iff_neutral _).2 Neutral.top

variable (L n) in
/-- The non-trivial inhabitants: the members of the library's theta family. -/
def theta (s : ℝ) : LegBundle L n where
  Z := (thetaCode L).A s
  mem := intField_le_legField L n (Integers.fieldOf_self (thetaCode L).A s)
  bdl := by obtain ⟨C, h⟩ := (thetaCode L).ht_le; exact (h s).1

/-- The Frobenius pullback of a theta bundle is the theta bundle at the shifted time. -/
theorem theta_twist (s ξ : ℝ) : ((theta L n s).twist ξ).Z = (theta L n (s + ξ)).Z := (closedFlow L).theta ξ s

variable (L n) in
/-- Non-degeneracy: some theta bundle is not Frobenius-fixed, and it has positive height. -/
theorem exists_theta_not_fixed : ∃ s, ¬ (theta L n s).IsFixed ∧ 0 < ht (theta L n s).Z := by
  obtain ⟨s, t, ne⟩ := (thetaCode L).exists_ne
  have nf : ¬ (theta L n s).IsFixed := fun h => ne (by
    have := h (t - s)
    rw [theta_twist, add_sub_cancel] at this
    exact this.symm)
  refine ⟨s, nf, lt_of_le_of_ne (ht_nonneg (theta L n s).bdl) fun e => nf ((isFixed_iff_neutral _).2 ⟨(theta L n s).bdl, e.symm⟩)⟩

variable (L n) in
/-- Library fact (`Theta.congruent`), restated as a bound on OUR defect: at the divisor of a prime `p`,
thickened by `h * exp t * log p`, the Frobenius pullback of the theta bundle at time `j * log p` is within
`C * h` of the bundle, for all but finitely many `p`. This is a congruence AT the prime divisors
("Frobenius at time `log p` is the identity modulo `p`"), not an isomorphism away from a graph. -/
theorem theta_defect_le : ∃ C, ∀ h > 0, ∀ᶠ p : Nat.Primes in cofinite, ∀ t : ℝ, ∀ j ≥ (1 : ℕ),
    (theta L n t).defect ((h * Real.exp t * Real.log p) • (thetaCode L).primes.div p) (j * Real.log p) ≤ C * h := by
  obtain ⟨C, hC⟩ := (thetaCode L).congruent
  refine ⟨C, fun h hp => (hC h hp).mono fun p hq t j hj => ?_⟩
  have := hq t j hj
  rw [defect, theta_twist]
  exact this

/-- Non-degeneracy of the two restrictions: if the Frobenius pullback at some time `log |det g|`,
`g ∈ linearGL n`, moves the bundle, then its restrictions to the two graphs differ. -/
theorem legs_ne_of_not_fixed (E : LegBundle L n) {g : GL (Fin n) 𝔸} (m : g ∈ linearGL n)
    (mv : (E.twist (absDet g).log).Z ≠ E.Z) : Sht.leg₁ L n E.Z ≠ Sht.leg₂ L n E.Z := by
  intro e
  have a := Sht.act_leg₂ E.mem m
  rw [← e, Sht.act_leg₁ E.mem g, e] at a
  exact mv (((Sht.leg₂ L n).toPartialRankEmbedding.eq_iff E.mem (legField_frob E.mem _)).1 a).symm

end LegBundle
end AbsoluteShtukaNotes2

#print axioms AbsoluteShtukaNotes2.LegBundle.twist
#print axioms AbsoluteShtukaNotes2.LegBundle.ht_twist
#print axioms AbsoluteShtukaNotes2.LegBundle.flow_leg₁
#print axioms AbsoluteShtukaNotes2.LegBundle.flow_leg₂
#print axioms AbsoluteShtukaNotes2.LegBundle.isFixed_iff_neutral
#print axioms AbsoluteShtukaNotes2.LegBundle.defect_eq_zero_of_isFixed
#print axioms AbsoluteShtukaNotes2.LegBundle.unit
#print axioms AbsoluteShtukaNotes2.LegBundle.unit_isFixed
#print axioms AbsoluteShtukaNotes2.LegBundle.theta
#print axioms AbsoluteShtukaNotes2.LegBundle.theta_twist
#print axioms AbsoluteShtukaNotes2.LegBundle.exists_theta_not_fixed
#print axioms AbsoluteShtukaNotes2.LegBundle.theta_defect_le
#print axioms AbsoluteShtukaNotes2.LegBundle.legs_ne_of_not_fixed
