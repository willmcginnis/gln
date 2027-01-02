import Motives.AbelianVarieties.Shtukas.Statement.RepresentationHasShtuka

/-!
Zero height and reductions in a `HeightedPlaceSystem` (constantterm/gln at 9924a353).
The argument of the first two theorems is jaradfor's (comment on issue 238, 2027-01-01);
the Lean is ours and was written by an AI model (Claude).
-/

noncomputable section
open MeasureTheory Topology
open scoped ENNReal
open GaussianFoundations (rk eq_of_le_of_rk_le)

namespace ReductionNotes
open ShtukaTheory
variable (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω]

theorem rk_red (ω : W.Place) (Δ : ℝ) (X : W.L Ω) : rk ((W.red ω Δ).sub X) = rk X := by
  have := ((W.red ω Δ).grade Ω).rk_eq X
  simpa only [System.Hom.coe_subFlagMap₂] using this

theorem meet_self (ω : W.Place) (Δ : ℝ) (X : W.L Ω) : W.meet ω Δ X X = rk X := by
  simp only [Preworld.meet, inf_idem]
  exact rk_red W ω Δ X

/-- Equality of two reductions, read off from one number. -/
theorem red_eq_iff (ω : W.Place) (Δ : ℝ) (X Y : W.L Ω) :
    (W.red ω Δ).sub X = (W.red ω Δ).sub Y ↔ W.meet ω Δ X Y = rk X ∧ W.meet ω Δ X Y = rk Y := by
  constructor
  · intro e
    have h : W.meet ω Δ X Y = W.meet ω Δ X X := by simp only [Preworld.meet, e]
    have k : W.meet ω Δ X Y = W.meet ω Δ Y Y := by simp only [Preworld.meet, e]
    exact ⟨h.trans (meet_self W ω Δ X), k.trans (meet_self W ω Δ Y)⟩
  · rintro ⟨h, k⟩
    have a : (W.red ω Δ).sub X ⊓ (W.red ω Δ).sub Y = (W.red ω Δ).sub X :=
      eq_of_le_of_rk_le inf_le_left (((rk_red W ω Δ X).trans h.symm).le)
    have b : (W.red ω Δ).sub X ⊓ (W.red ω Δ).sub Y = (W.red ω Δ).sub Y :=
      eq_of_le_of_rk_le inf_le_right (((rk_red W ω Δ Y).trans k.symm).le)
    exact a.symm.trans b

/-- Two objects of height zero with equal reductions at one place and one depth are equal. -/
theorem eq_of_red_eq (ω : W.Place) (Δ : ℝ) {X Y : W.L Ω} (hX : W.ht X = 0) (hY : W.ht Y = 0)
    (e : (W.red ω Δ).sub X = (W.red ω Δ).sub Y) : X = Y := by
  obtain ⟨h, k⟩ := (red_eq_iff W ω Δ X Y).1 e
  rw [W.meet_neutral ω Δ hX hY] at h k
  exact (eq_of_le_of_rk_le inf_le_left h.ge).symm.trans (eq_of_le_of_rk_le inf_le_right k.ge)

/-- Agreement at one place and depth with separation at any other place and depth forces
positive height on one of the two, and then some object on the same `Ω` has finite positive height. -/
theorem positive_of_agree_of_separate (ω ω' : W.Place) (Δ Δ' : ℝ) {X Y : W.L Ω}
    (e : (W.red ω Δ).sub X = (W.red ω Δ).sub Y) (n : (W.red ω' Δ').sub X ≠ (W.red ω' Δ').sub Y) :
    (W.ht X ≠ 0 ∨ W.ht Y ≠ 0) ∧ ∃ Z : W.L Ω, 0 < W.ht Z ∧ W.ht Z ≠ ∞ := by
  have p : W.ht X ≠ 0 ∨ W.ht Y ≠ 0 := by
    by_contra h
    push_neg at h
    exact n (congrArg _ (eq_of_red_eq W ω Δ h.1 h.2 e))
  refine ⟨p, ?_⟩
  have op : IsOpen {Z : W.L Ω | 0 < W.ht Z} := (W.height_lowerSemicontinuous Ω).isOpen_preimage 0
  have ne : {Z : W.L Ω | 0 < W.ht Z}.Nonempty := p.elim (fun h => ⟨X, pos_iff_ne_zero.2 h⟩) fun h => ⟨Y, pos_iff_ne_zero.2 h⟩
  obtain ⟨Z, a, b⟩ := (W.ht_dense Ω).inter_open_nonempty _ op ne
  exact ⟨Z, a, b⟩

/-- At one place, a depth that separates two objects is larger than every depth at which they agree. -/
theorem depth_lt (ω : W.Place) {Δ Δ' : ℝ} {X Y : W.L Ω}
    (e : (W.red ω Δ).sub X = (W.red ω Δ).sub Y) (n : (W.red ω Δ').sub X ≠ (W.red ω Δ').sub Y) : Δ < Δ' := by
  by_contra h
  apply n
  obtain ⟨a, b⟩ := (red_eq_iff W ω Δ X Y).1 e
  have mono := W.antitone_meet ω X Y (not_lt.1 h)
  simp only at mono
  have up (Z : W.L Ω) (i : W.meet ω Δ' X Y ≤ rk ((W.red ω Δ').sub Z)) : W.meet ω Δ' X Y ≤ rk Z := i.trans_eq (rk_red W ω Δ' Z)
  exact (red_eq_iff W ω Δ' X Y).2
    ⟨(up X (GaussianFoundations.rk_mono inf_le_left)).antisymm (a ▸ mono),
      (up Y (GaussianFoundations.rk_mono inf_le_right)).antisymm (b ▸ mono)⟩

/-- Distinct objects of finite height cannot agree at every positive depth on a set of places of
positive measure. -/
theorem exists_separation {A : Set W.Place} (hA : MeasurableSet A) (pos : volume A ≠ 0) {X Y : W.L Ω}
    (ne : X ≠ Y) (r : rk X = rk Y) (fX : W.ht X ≠ ∞) (fY : W.ht Y ≠ ∞) :
    ∃ ω ∈ A, ∃ Δ > 0, (W.red ω Δ).sub X ≠ (W.red ω Δ).sub Y := by
  by_contra! h
  have c : 0 < rk X - rk (X ⊓ Y) := by
    by_contra hc
    have a : X ⊓ Y = X := eq_of_le_of_rk_le inf_le_left (by linarith)
    have b : X ⊓ Y = Y := eq_of_le_of_rk_le inf_le_right (by linarith)
    exact ne (a.symm.trans b)
  have key (n : ℕ) : ENNReal.ofReal ((n + 1) * (rk X - rk (X ⊓ Y))) * volume A ≤ W.ht X + W.ht Y := by
    refine le_trans ?_ (W.liouville X Y (Δ := A.indicator fun _ => (n + 1 : ℝ)) (measurable_const.indicator hA))
    rw [← setLIntegral_const]
    refine le_trans (le_of_eq (setLIntegral_congr_fun hA fun ω m => ?_)) (setLIntegral_le_lintegral A _)
    have e := ((red_eq_iff W ω (n + 1) X Y).1 (h ω m (n + 1) (by positivity))).1
    simp only [Set.indicator_of_mem m, e]
  have top : W.ht X + W.ht Y ≠ ∞ := ENNReal.add_ne_top.2 ⟨fX, fY⟩
  have q : ENNReal.ofReal (rk X - rk (X ⊓ Y)) * volume A ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 c).ne' pos
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt q top
  refine absurd (key n) (not_le.2 (hn.trans_le ?_))
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  gcongr
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end ReductionNotes

#print axioms ReductionNotes.eq_of_red_eq
#print axioms ReductionNotes.positive_of_agree_of_separate
#print axioms ReductionNotes.depth_lt
#print axioms ReductionNotes.exists_separation
