import GaussianModel.AllRanks.ShtukaField.Legs

/-!
The two legs of `Grand.Sht` are different maps, and `Sht` is strictly larger than the constants.

The flow `frob L u` moves the theta family: `frob L u (A s) = A (s + u)`, and the family `A` is not
constant (`Theta.exists_ne`). Every real `u` is `log |det g|` for some `g ∈ linearGL n`. So some
`Z` in `legField L n` has `leg₁ Z ≠ leg₂ Z`, and that `leg₁ Z` is not a constant.

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[World L]` `[Arith L]` `[HasField n]` `[NeZero n]` `[Finite ι]`.
-/

noncomputable section
namespace ShtukaLegNotes
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far Matrix
open GaussianFoundations.Integers (constants)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι] {Z Z' : L.Sub ι}

/-- Every member of the theta family lies in the leg field. -/
theorem theta_mem_legField (s : ℝ) : legField L n ((thetaCode L).A s) :=
  intField_le_legField L n (Integers.fieldOf_self (thetaCode L).A s)

/-- The flow translates the theta family. -/
theorem frob_theta (u s : ℝ) : frob L u ((thetaCode L).A s) = (thetaCode L).A (s + u) :=
  (closedFlow L).theta u s

/-- The flow moves some member of the theta family. -/
theorem exists_frob_theta_ne : ∃ s u : ℝ, frob L u ((thetaCode L).A s) ≠ (thetaCode L).A s := by
  obtain ⟨s, t, ne⟩ := (thetaCode L).exists_ne
  exact ⟨s, t - s, by rw [frob_theta, add_sub_cancel]; exact fun e => ne e.symm⟩

/-- Every real number is `log |det g|` for some `g ∈ linearGL n`. -/
theorem exists_linearGL_log_absDet (u : ℝ) : ∃ g ∈ linearGL n, (absDet g).log = u := by
  refine ⟨joinGL (GeneralLinearGroup.scalar (Fin n) (.mk0 _ (Real.exp_ne_zero (u / n)))) 1,
    joinGL_mem_linearGL.2 ⟨scalar_mem_linearIn _, one_mem _⟩, ?_⟩
  rw [absDet_joinGL _ (one_mem _)]
  simp [← Real.exp_nat_mul, mul_div_cancel₀, NeZero.ne]

theorem leg₂_inj' (h : legField L n Z) (h' : legField L n Z') : Sht.leg₂ L n Z = Sht.leg₂ L n Z' ↔ Z = Z' :=
  (Sht.leg₂ L n).toPartialRankEmbedding.eq_iff h h'

theorem leg₁_inj' (h : legField L n Z) (h' : legField L n Z') : Sht.leg₁ L n Z = Sht.leg₁ L n Z' ↔ Z = Z' :=
  (Sht.leg₁ L n).toPartialRankEmbedding.eq_iff h h'

/-- If the legs agree at `Z`, the flow at time `log |det g|` fixes `Z`, for `g ∈ linearGL n`. -/
theorem frob_eq_of_legs_eq (h : legField L n Z) (e : Sht.leg₁ L n Z = Sht.leg₂ L n Z)
    {g : GL (Fin n) 𝔸} (m : g ∈ linearGL n) : frob L (absDet g).log Z = Z := by
  have a := Sht.act_leg₂ h m
  rw [← e, Sht.act_leg₁ h g, e] at a
  exact ((leg₂_inj' h (legField_frob h _)).1 a).symm

/-- If the legs agree at `Z`, then every `frob L u` fixes `Z`. -/
theorem frob_eq_of_legs_eq_all (h : legField L n Z) (e : Sht.leg₁ L n Z = Sht.leg₂ L n Z) (u : ℝ) :
    frob L u Z = Z := by
  obtain ⟨g, m, rfl⟩ := exists_linearGL_log_absDet (n := n) u
  exact frob_eq_of_legs_eq h e m

variable (L n) in
/-- **The two legs differ**: some `Z` in the leg field has `leg₁ Z ≠ leg₂ Z`. -/
theorem exists_leg₁_ne_leg₂ : ∃ Z : L.Sub Unit, legField L n Z ∧ Sht.leg₁ L n Z ≠ Sht.leg₂ L n Z := by
  obtain ⟨s, u, ne⟩ := exists_frob_theta_ne (L := L)
  exact ⟨_, theta_mem_legField s, fun e => ne (frob_eq_of_legs_eq_all (theta_mem_legField s) e u)⟩

variable (L n) in
/-- The leg field has an element that is not a constant. -/
theorem exists_legField_not_const : ∃ Z : L.Sub Unit, legField L n Z ∧ ∀ C : (Const L).Sub Unit, Z ≠ (constants L).incl C := by
  obtain ⟨Z, h, ne⟩ := exists_leg₁_ne_leg₂ L n
  exact ⟨Z, h, fun C e => ne (by rw [e, Sht.leg₁_const, Sht.leg₂_const])⟩

variable (L n) in
/-- **`Sht` is strictly larger than the constants**: some element is not `Sht.const` of anything. -/
theorem exists_not_const : ∃ Z : L.Sub Unit, legField L n Z ∧ ∀ C : (Const L).Sub Unit, Sht.leg₁ L n Z ≠ Sht.const _ n C := by
  obtain ⟨Z, h, nc⟩ := exists_legField_not_const L n
  exact ⟨Z, h, fun C e => nc C ((leg₁_inj' h (legField_const C)).1 (e.trans (Sht.leg₁_const C).symm))⟩

end ShtukaLegNotes

#print axioms ShtukaLegNotes.theta_mem_legField
#print axioms ShtukaLegNotes.frob_theta
#print axioms ShtukaLegNotes.exists_frob_theta_ne
#print axioms ShtukaLegNotes.exists_linearGL_log_absDet
#print axioms ShtukaLegNotes.frob_eq_of_legs_eq
#print axioms ShtukaLegNotes.frob_eq_of_legs_eq_all
#print axioms ShtukaLegNotes.exists_leg₁_ne_leg₂
#print axioms ShtukaLegNotes.exists_legField_not_const
#print axioms ShtukaLegNotes.exists_not_const
