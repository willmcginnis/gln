import Results.Clauses.Shtukas.SlidingLegs

/-!
For `α ≠ 0` and `b < a`, the simple datum satisfies `IsSimple`, and its bar satisfies `ShtukaCondition` for every dense subgroup, with legs `![b, a]` and the displayed types.

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[Field K]` `[CharZero K]`.
-/

open MainClauses.ShtukasOverIntegers
open MainClauses.ShtukasOverIntegers.JetFiltration

namespace ShtukaScaffoldNotes
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

theorem steps_succ_bot (k : ℕ) : steps (⊥ : Submodule K (Forms K n)) (k + 1) = ⊥ := by
  cases k <;> rfl

theorem finrank_forms : Module.finrank K (Forms K n) = n := by
  rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]

section
variable (U : Submodule K (Forms K n)) (hU : Module.finrank K U = 1)
include hU

theorem d_zero_ofSubspace (i j : ℕ) :
    d (0 : JetFiltration K n) (ofSubspace U) i j =
      if i = 0 then (if j = 0 then n else if j = 1 then 1 else 0) else 0 := by
  unfold d
  show Module.finrank K ↥(steps ⊥ i ⊓ steps U j) = _
  rcases i with _ | i
  · rcases j with _ | _ | j
    · show Module.finrank K ↥((⊤ : Submodule K (Forms K n)) ⊓ ⊤) = n
      rw [inf_top_eq, finrank_top, finrank_forms]
    · show Module.finrank K ↥((⊤ : Submodule K (Forms K n)) ⊓ U) = 1
      rw [top_inf_eq, hU]
    · show Module.finrank K ↥((⊤ : Submodule K (Forms K n)) ⊓ ⊥) = 0
      rw [inf_bot_eq, finrank_bot]
  · simp [steps_succ_bot]

theorem pos_zero_ofSubspace :
    pos (0 : JetFiltration K n) (ofSubspace U) = 1 ::ₘ Multiset.replicate (n - 1) 0 := by
  classical
  unfold pos
  rw [finsum_eq_sum_of_support_subset (s := {(0, 0), (0, 1)})]
  · simp [m, d_zero_ofSubspace U hU]
    rw [add_comm, Multiset.singleton_add]
  · intro p hp
    rw [Function.mem_support] at hp
    obtain ⟨i, j⟩ := p
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    by_contra hne
    apply hp
    rcases i with _ | i
    · rcases j with _ | _ | j
      · simp at hne
      · simp at hne
      · simp [m, d_zero_ofSubspace U hU]
    · simp [m, d_zero_ofSubspace U hU]
theorem d_ofSubspace_zero (i j : ℕ) :
    d (ofSubspace U) (0 : JetFiltration K n) i j =
      if j = 0 then (if i = 0 then n else if i = 1 then 1 else 0) else 0 := by
  have : d (ofSubspace U) (0 : JetFiltration K n) i j = d (0 : JetFiltration K n) (ofSubspace U) j i := by
    unfold d; rw [inf_comm]
  rw [this, d_zero_ofSubspace U hU]

theorem pos_ofSubspace_zero :
    pos (ofSubspace U) (0 : JetFiltration K n) = (-1) ::ₘ Multiset.replicate (n - 1) 0 := by
  classical
  unfold pos
  rw [finsum_eq_sum_of_support_subset (s := {(0, 0), (1, 0)})]
  · simp [m, d_ofSubspace_zero U hU]
    rw [add_comm, Multiset.singleton_add]
  · intro p hp
    rw [Function.mem_support] at hp
    obtain ⟨i, j⟩ := p
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    by_contra hne
    apply hp
    rcases j with _ | j
    · rcases i with _ | _ | i
      · simp at hne
      · simp at hne
      · simp [m, d_ofSubspace_zero U hU]
    · simp [m, d_ofSubspace_zero U hU]
end

/-! ## The simple band function -/

theorem type_bar_lower (α : Forms K n) (b a : PositiveReals) (hα : α ≠ 0) (hba : b < a) :
    (BandFunction.bar α b a).type b = 1 ::ₘ Multiset.replicate (n - 1) 0 := by
  have hT : (BandFunction.bar α b a).T b = 0 := by
    rw [bandFunction_bar_T, if_neg (fun h => lt_irrefl _ h.1)]
  have hr : (BandFunction.bar α b a).right b = ofSubspace (K ∙ α) :=
    bandFunction_right_eq _ b a _ hba fun μ h1 h2 => by
      rw [bandFunction_bar_T, if_pos ⟨h1, not_lt.2 h2⟩]
  have h1 : Module.finrank K ↥(K ∙ α) = 1 := finrank_span_singleton hα
  unfold BandFunction.type
  rw [hT, hr]
  exact pos_zero_ofSubspace (K ∙ α) h1

theorem isSimple_bar (α : Forms K n) (b a : PositiveReals) (hα : α ≠ 0) (hba : b < a) :
    (BandFunction.bar α b a).IsSimple :=
  ⟨b, a, hba, bandFunction_legs_bar α b a hα hba, type_bar_lower α b a hα hba⟩

theorem isSimple_simple (g : GL (Fin n) Adele) (α : Forms Qbar n) (b a : PositiveReals)
    (hα : α ≠ 0) (hba : b < a) : (FramedDatum.simple g α b a hα hba).IsSimple :=
  isSimple_bar α b a hα hba

/-! ## The shtuka condition for the simple band function -/

theorem shtukaCondition_bar (α : Forms K n) (b a : PositiveReals) (hα : α ≠ 0) (hba : b < a)
    (𝒯 : Subgroup PositiveReals) (h𝒯 : Dense (𝒯 : Set PositiveReals)) :
    ShtukaCondition 𝒯 (BandFunction.bar α b a).T ![b, a]
      ![1 ::ₘ Multiset.replicate (n - 1) 0, (-1) ::ₘ Multiset.replicate (n - 1) 0] := by
  classical
  have hU : Module.finrank K ↥(K ∙ α) = 1 := finrank_span_singleton hα
  have hT := bandFunction_bar_T α b a
  have hb := b.2
  have hba' : b.1 < a.1 := hba
  refine ⟨h𝒯, ⟨b, a, fun μ hμ => ?_⟩, fun μ => ?_, ?_, ?_, ?_⟩
  · rw [hT, if_neg]
    rintro ⟨h1, h2⟩
    exact hμ ⟨h1.le, not_lt.1 h2⟩
  · by_cases h1 : b < μ
    · by_cases h2 : a < μ
      · refine ⟨a, h2, fun ξ hξ => ?_⟩
        rw [hT, hT, if_neg (fun h => h.2 hξ.1), if_neg (fun h => h.2 h2)]
      · refine ⟨b, h1, fun ξ hξ => ?_⟩
        rw [hT, hT, if_pos ⟨hξ.1, fun h => h2 (h.trans_le hξ.2)⟩, if_pos ⟨h1, h2⟩]
    · refine ⟨⟨μ.1 / 2, half_pos μ.2⟩, ?_, fun ξ hξ => ?_⟩
      · change μ.1 / 2 < μ.1
        exact half_lt_self μ.2
      · rw [hT, hT, if_neg (fun h => h1 (h.1.trans_le hξ.2)), if_neg (fun h => h1 h.1)]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp [Multiset.eq_replicate]
  · refine ⟨a.1 / b.1 - 1, by rw [sub_pos, lt_div_iff₀ b.2, one_mul]; exact hba', ?_⟩
    intro t _ ht1 htε
    have htb : t.1 * b.1 < a.1 := by
      rw [← lt_div_iff₀ b.2]; linarith
    have hBT : b.1 < t.1 * b.1 := by nlinarith
    have hAT : a.1 < t.1 * a.1 := by nlinarith [a.2]
    have cl : ∀ x μ : PositiveReals, x < μ / t ↔ t.1 * x.1 < μ.1 := fun x μ => by
      rw [← Subtype.coe_lt_coe]
      change x.1 < μ.1 / t.1 ↔ _
      rw [lt_div_iff₀ t.2, mul_comm]
    refine ⟨fun μ hμ => ?_, fun i μ hμ => ?_⟩
    · have h0 : ¬ (b.1 < μ.1 ∧ μ.1 ≤ t.1 * b.1) := hμ 0
      have h1 : ¬ (a.1 < μ.1 ∧ μ.1 ≤ t.1 * a.1) := hμ 1
      rw [hT, hT]
      refine if_congr ?_ rfl rfl
      rw [cl, cl]
      change (t.1 * b.1 < μ.1 ∧ ¬ t.1 * a.1 < μ.1) ↔ (b.1 < μ.1 ∧ ¬ a.1 < μ.1)
      push Not at h0 h1 ⊢
      constructor
      · rintro ⟨p, q⟩
        exact ⟨by linarith, le_of_not_gt fun hc => absurd (h1 hc) (not_lt.2 q)⟩
      · rintro ⟨p, q⟩
        exact ⟨h0 p, by linarith⟩
    · fin_cases i
      · have hμ' : b.1 < μ.1 ∧ μ.1 ≤ t.1 * b.1 := hμ
        change pos _ _ = 1 ::ₘ Multiset.replicate (n - 1) 0
        rw [hT, hT, if_neg, if_pos]
        · exact pos_zero_ofSubspace (K ∙ α) hU
        · exact ⟨hμ'.1, fun h => absurd (show a.1 < μ.1 from h) (by linarith [hμ'.2])⟩
        · rintro ⟨p, _⟩
          rw [cl] at p
          linarith [hμ'.2]
      · have hμ' : a.1 < μ.1 ∧ μ.1 ≤ t.1 * a.1 := hμ
        change pos _ _ = (-1) ::ₘ Multiset.replicate (n - 1) 0
        rw [hT, hT, if_pos, if_neg]
        · exact pos_ofSubspace_zero (K ∙ α) hU
        · exact fun h => h.2 hμ'.1
        · rw [cl, cl]
          exact ⟨by linarith [hμ'.1], not_lt.2 hμ'.2⟩

/-- The scaffold's `ShtukaCondition` holds for the simple band function with the whole group
`⊤` as the dense subgroup. -/
theorem shtukaCondition_bar_top (α : Forms K n) (b a : PositiveReals) (hα : α ≠ 0) (hba : b < a) :
    ShtukaCondition ⊤ (BandFunction.bar α b a).T ![b, a]
      ![1 ::ₘ Multiset.replicate (n - 1) 0, (-1) ::ₘ Multiset.replicate (n - 1) 0] :=
  shtukaCondition_bar α b a hα hba ⊤ (by simp)

end ShtukaScaffoldNotes

#print axioms ShtukaScaffoldNotes.isSimple_simple
#print axioms ShtukaScaffoldNotes.shtukaCondition_bar
#print axioms ShtukaScaffoldNotes.shtukaCondition_bar_top
#print axioms ShtukaScaffoldNotes.pos_ofSubspace_zero
#print axioms ShtukaScaffoldNotes.steps_succ_bot
#print axioms ShtukaScaffoldNotes.finrank_forms
#print axioms ShtukaScaffoldNotes.d_zero_ofSubspace
#print axioms ShtukaScaffoldNotes.pos_zero_ofSubspace
#print axioms ShtukaScaffoldNotes.d_ofSubspace_zero
#print axioms ShtukaScaffoldNotes.pos_ofSubspace_zero
#print axioms ShtukaScaffoldNotes.type_bar_lower
#print axioms ShtukaScaffoldNotes.isSimple_bar
#print axioms ShtukaScaffoldNotes.isSimple_simple
#print axioms ShtukaScaffoldNotes.shtukaCondition_bar
#print axioms ShtukaScaffoldNotes.shtukaCondition_bar_top
