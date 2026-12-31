import Results.Clauses.Shtukas.SlidingLegs

/-!
Every band function satisfies `ShtukaCondition` for every dense subgroup when its legs are listed in strictly increasing order with their own nonzero types. For subgroup `⊤`, the zero function satisfies the condition with no legs, whereas a bar with `α ≠ 0` and `b < a` fails with no legs.

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[Field K]` `[CharZero K]`.
-/
open MainClauses.ShtukasOverIntegers
namespace ShtukaConditionNotes
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The `T (μ / t)` of `ShtukaCondition.modification` is the scaffold's own dilation. -/
theorem dilate_apply (t μ : PositiveReals) (T : BandFunction K n) :
    (T.dilateBandFunction t).T μ = T.T (μ / t) := rfl

theorem general (𝒯 : Subgroup PositiveReals) (h𝒯 : Dense (𝒯 : Set PositiveReals))
    (T : BandFunction K n) {m : ℕ} (a : Fin m → PositiveReals) (ha : StrictMono a)
    (hlegs : Set.range a = T.legs)
    (hne : ∀ i, T.type (a i) ≠ Multiset.replicate n 0) :
    ShtukaCondition 𝒯 T.T a (fun i => T.type (a i)) := by
  classical
  obtain ⟨C₀, hC₀⟩ := T.bands
  let C : Finset PositiveReals := insert 1 (C₀ ∪ Finset.univ.image a)
  have hsub : ∀ x ∈ C₀, x ∈ C := fun x hx => by simp [C, hx]
  have haC : ∀ i, a i ∈ C := fun i => by simp [C]
  have const : ∀ μ ν, (∀ x ∈ C, x < μ ↔ x < ν) → T.T μ = T.T ν :=
    fun μ ν h => hC₀.const μ ν fun x hx => h x (hsub x hx)
  have hCne : C.Nonempty := ⟨1, by simp [C]⟩
  have gap : ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 1 < s → s < 1 + ε →
      ∀ x ∈ C, ∀ y ∈ C, x < y → s * x.1 < y.1 := by
    have ev : ∀ᶠ s in nhds (1 : ℝ), ∀ x ∈ C, ∀ y ∈ C, x < y → s * x.1 < y.1 := by
      rw [Filter.eventually_all_finset]; intro x _
      rw [Filter.eventually_all_finset]; intro y _
      by_cases hxy : x < y
      · have hxy' : x.1 < y.1 := hxy
        have : Filter.Tendsto (fun s : ℝ => s * x.1) (nhds 1) (nhds (1 * x.1)) :=
          (continuous_id.mul continuous_const).tendsto 1
        rw [one_mul] at this
        exact (this.eventually (gt_mem_nhds hxy')).mono fun s hs _ => hs
      · exact Filter.Eventually.of_forall fun s h => absurd h hxy
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 ev
    refine ⟨ε, hε, fun s h1 h2 => h ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  refine ⟨h𝒯, ⟨C.min' hCne, C.max' hCne, fun μ hμ => ?_⟩, fun μ => ?_, ha, hne, ?_⟩
  · by_cases h : C.min' hCne ≤ μ
    · have h2 : C.max' hCne < μ := not_le.1 fun h' => hμ ⟨h, h'⟩
      exact hC₀.above μ fun x hx => (C.le_max' x (hsub x hx)).trans_lt h2
    · exact hC₀.below μ fun x hx => (not_le.1 h).le.trans (C.min'_le x (hsub x hx))
  · let D := insert (⟨μ.1 / 2, half_pos μ.2⟩ : PositiveReals) (C.filter (· < μ))
    have hD : D.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
    refine ⟨D.max' hD, ?_, fun ξ hξ => const ξ μ fun x hx => ⟨fun h => h.trans_le hξ.2, fun h => ?_⟩⟩
    · rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · change μ.1 / 2 < μ.1; exact half_lt_self μ.2
      · exact (Finset.mem_filter.1 hy).2
    · exact (D.le_max' x (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hx, h⟩))).trans_lt hξ.1
  · obtain ⟨ε, hε, hgap⟩ := gap
    refine ⟨ε, hε, fun t _ h1 h2 => ?_⟩
    have g := hgap t.1 h1 h2
    have cl : ∀ x μ : PositiveReals, x < μ / t ↔ t.1 * x.1 < μ.1 := fun x μ => by
      rw [← Subtype.coe_lt_coe]
      change x.1 < μ.1 / t.1 ↔ _
      rw [lt_div_iff₀ t.2, mul_comm]
    have near : ∀ x ∈ C, ∀ μ : PositiveReals, x.1 < μ.1 → μ.1 ≤ t.1 * x.1 →
        T.T (μ / t) = T.T x ∧ T.right x = T.T μ := by
      intro x hx μ hxμ hμx
      constructor
      · refine const _ _ fun y hy => ?_
        rw [cl]
        constructor
        · intro h
          have : t.1 * y.1 < t.1 * x.1 := h.trans_le hμx
          exact show y.1 < x.1 from lt_of_mul_lt_mul_left this t.2.le
        · intro h; exact (g y hy x hx h).trans hxμ
      · refine ShtukaScaffoldNotes.bandFunction_right_eq T x μ _ hxμ fun ν hν hνμ =>
          const _ _ fun y hy => ⟨fun h => h.trans_le hνμ, fun h => ?_⟩
        refine lt_of_le_of_lt (not_lt.1 fun hxy => ?_) hν
        have h3 := g x hx y hy hxy
        have h4 : y.1 < μ.1 := h
        linarith
    refine ⟨fun μ hμ => ?_, fun i μ hμ => ?_⟩
    · by_cases hx : ∃ x ∈ C, x.1 < μ.1 ∧ μ.1 ≤ t.1 * x.1
      · obtain ⟨x, hxC, h3, h4⟩ := hx
        obtain ⟨e1, e2⟩ := near x hxC μ h3 h4
        have hnl : x ∉ T.legs := by
          rw [← hlegs]; rintro ⟨i, rfl⟩; exact hμ i ⟨h3, h4⟩
        have : T.T x = T.right x := not_not.1 hnl
        rw [e1, this, e2]
      · refine const _ _ fun y hy => ?_
        rw [cl]
        constructor
        · intro h
          have := y.2
          exact show y.1 < μ.1 by nlinarith
        · intro h
          exact not_le.1 fun h' => hx ⟨y, hy, h, h'⟩
    · obtain ⟨e1, e2⟩ := near (a i) (haC i) μ hμ.1 hμ.2
      change (T.T (μ / t)).pos (T.T μ) = (T.T (a i)).pos (T.right (a i))
      rw [e1, e2]

/-- The empty datum also qualifies, with no legs. -/
theorem zero_ok : ShtukaCondition ⊤ (0 : BandFunction K n).T (![] : Fin 0 → PositiveReals) ![] :=
  ⟨by simp, ⟨1, 1, fun _ _ => rfl⟩, fun μ => ⟨⟨μ.1 / 2, half_pos μ.2⟩,
    (half_lt_self μ.2 : μ.1 / 2 < μ.1), fun _ _ => rfl⟩, fun i => i.elim0, fun i => i.elim0,
    1, one_pos, fun _ _ _ _ => ⟨fun _ _ => rfl, fun i => i.elim0⟩⟩

/-- The condition does reject: a nonzero bar cannot be given no legs. -/
theorem bar_not_legless (α : Forms K n) (b a : PositiveReals) (hα : α ≠ 0) (hba : b < a)
    (l : Fin 0 → Multiset ℤ) :
    ¬ ShtukaCondition ⊤ (BandFunction.bar α b a).T (![] : Fin 0 → PositiveReals) l := by
  classical
  intro h
  obtain ⟨ε, hε, H⟩ := h.modification
  have hb := b.2
  have hba' : b.1 < a.1 := hba
  let s : ℝ := 1 + min (ε / 2) ((a.1 / b.1 - 1) / 2)
  have hr : 0 < a.1 / b.1 - 1 := by rw [sub_pos, lt_div_iff₀ hb, one_mul]; exact hba'
  have hm : 0 < min (ε / 2) ((a.1 / b.1 - 1) / 2) := lt_min (by linarith) (by linarith)
  have hs1 : 1 < s := by simp only [s]; linarith
  have hs2 : s < 1 + ε := by
    have := min_le_left (ε / 2) ((a.1 / b.1 - 1) / 2); simp only [s]; linarith
  have hs3 : s * b.1 < a.1 := by
    rw [← lt_div_iff₀ hb]
    have := min_le_right (ε / 2) ((a.1 / b.1 - 1) / 2); simp only [s]; linarith
  let t : PositiveReals := ⟨s, by linarith⟩
  have e := (H t trivial hs1 hs2).1 (t * b) (fun i => i.elim0)
  rw [mul_div_cancel_left, ShtukaScaffoldNotes.bandFunction_bar_T,
    ShtukaScaffoldNotes.bandFunction_bar_T, ite_eq_right (fun h => lt_irrefl _ h.1),
    ite_eq_left] at e
  · exact ShtukaScaffoldNotes.jetFiltration_ofSubspace_ne_zero (by simpa using hα) e.symm
  · exact ⟨show b.1 < s * b.1 by nlinarith, not_lt.2 (show s * b.1 ≤ a.1 from hs3.le)⟩
end ShtukaConditionNotes
#print axioms ShtukaConditionNotes.general
#print axioms ShtukaConditionNotes.zero_ok
#print axioms ShtukaConditionNotes.bar_not_legless
#print axioms ShtukaConditionNotes.dilate_apply
