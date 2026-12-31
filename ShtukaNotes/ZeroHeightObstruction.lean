/-
ZeroHeightObstruction.lean  (round 2, direction (B) and consequences of `ht ≡ 0`)

Checked against gln commit 9924a353b78b with `lake env lean` (Lean 4.34.1). No sorry/admit/native_decide/axiom.

Direction (B): "take a `HeightedPlaceSystem` W, replace `ht` by `0`, keep everything else".
* `zeroed`            : the construction. All fields of `HeightedPlaceSystem` are reused verbatim except the
                        eight trivial `ht_*` fields and four that need an argument:
                        `meet_neutral` (H1), `liouville` (from H1), `le_pair_harderNarasimhan` (H2),
                        `size_harderNarasimhan` (H3).
* `hyps_of_ht_zero`   : a zero-height system satisfies H1, H2, H3.
* `exists_zeroed_iff` : the zeroed preworld is a `HeightedPlaceSystem` iff H1 ∧ H2 ∧ H3.
* `zeroed_in_iff`     : keeping the embedding data `I : W.In S`, every field of `In` (in particular `hn_eq`
                        and `full`) is reused verbatim except `ht_eq`; and `ht_eq` holds for the zeroed
                        system iff `W.ht` was already identically zero.  So the failing field is `In.ht_eq`.
* `in_neutral_of_ht_zero` : any `In` on a zero-height system has neutral image.
Consequences of `ht ≡ 0` (no `In`):
* `red_injective`, `red_flag_injective` : all reductions are injective.
* `theoremC_global`   : `Scaling.TheoremC` becomes a global identity of horizontal flags.
Criteria for (A) (contrapositives): `exists_ht_ne_zero_of_meet`, `exists_ht_ne_zero_of_red_eq`,
`exists_ht_ne_zero_of_horizontal`.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[GaussianFoundations.World L]` `[Sheaves L]` `[Places L]`.
-/
import Motives.AbelianVarieties.Shtukas.Model.Defs
import Motives.AbelianVarieties.Shtukas.Scaling.Defs
open scoped FiniteCoverTheory.Flags

set_option linter.unusedVariables false
noncomputable section
namespace ZeroHeightObstruction
open ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology
open scoped ENNReal

open GaussianFoundations (Lin Sheaves Places)
open GaussianFoundations.Flag (extendedHeight)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Z : ModelOverPrimes.Zones L}
variable (W : HeightedPlaceSystem)

/-- (H1) every reduction preserves the rank of every meet. -/
def MeetsGeneric (W : Preworld) : Prop := ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) (X Y : W.L Ω),
  W.meet ω Δ X Y = GaussianFoundations.rk (X ⊓ Y)

/-- (H2) `hn C` dominates the mean of the marks against every test flag. -/
def PairDominates (W : Preworld) : Prop := ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {C : AlgebraicPrime → GaussianFoundations.Flag (W.L Ω)}
  (z : GaussianFoundations.Flag (W.L Ω)), AlgebraicPrime.Simple C →
  (∫ v, GaussianFoundations.Flag.pair (C v) z) ≤ GaussianFoundations.Flag.pair (W.hn C) z

/-- (H3) the `size_harderNarasimhan` estimate with its two height hypotheses deleted. -/
def SizeUnconditional (W : Preworld) : Prop := ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {C C' : AlgebraicPrime → GaussianFoundations.Flag (W.L Ω)} {b : AlgebraicPrime → ℝ} {n : ℕ} {P : ℕ → W.L Ω},
    AlgebraicPrime.Simple C → AlgebraicPrime.Simple C' → AlgebraicPrime.Simple b → (∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b v)) (GaussianFoundations.Flag.const (b v)))) → (∀ v, (C' v ∈ Set.Icc (GaussianFoundations.Flag.const (-b v)) (GaussianFoundations.Flag.const (b v)))) →
    (Finset.range n).sup P = ⊤ → ∑ k ∈ .range n, GaussianFoundations.rk (P k) = 1 →
    (∀ v t (X : W.L Ω), X = (C' v) t → ∑ k ∈ .range n, GaussianFoundations.rk (X ⊓ P k) = GaussianFoundations.rk X) →
    ‖W.hn C‖ ^ 2 ≤ ‖W.hn C'‖ ^ 2 + 1000 * (∫ v, b v) * √((∫ v, b v) * ∫ ω,
      let v := W.pri ω; let r := W.red ω (2 * b v)
      gradedFlagDist n (fun k => r.sub ((Finset.range k).sup P)) (r.flag (C v)) (r.flag (C' v)))

/-- The library's `W` with `ht` replaced by `0`: every field is reused verbatim except the eight
trivial `ht_*` fields and exactly four that need an argument:
`meet_neutral` (needs H1), `liouville` (follows from H1), `le_pair_harderNarasimhan` (needs H2),
`size_harderNarasimhan` (needs H3). -/
def zeroed (h1 : MeetsGeneric W.toPreworld) (h2 : PairDominates W.toPreworld) (h3 : SizeUnconditional W.toPreworld) : HeightedPlaceSystem :=
  { W with
    ht := fun _ => 0
    ht_bot := by intros; rfl
    ht_top := by intros; rfl
    ht_submod := by intros; simp
    height_lowerSemicontinuous := by intros; exact lowerSemicontinuous_const
    ht_dense := by intros; simp
    ht_map := by intros; rfl
    ht_inl := by intros; rfl
    ht_chart := by intros; rfl
    meet_neutral := by intros; exact h1 _ _ _ _
    liouville := by
      intro Ω _ _ X Y Δ _
      have e : ∀ ω, W.meet ω (Δ ω) X Y - GaussianFoundations.rk (X ⊓ Y) = 0 := fun ω => by rw [h1]; simp
      show (∫⁻ ω, ENNReal.ofReal (Δ ω * (W.meet ω (Δ ω) X Y - GaussianFoundations.rk (X ⊓ Y)))) ≤ _
      simp [e]
    le_pair_harderNarasimhan := by
      intro Ω _ _ C z hC
      rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (h2 z hC))]; exact bot_le
    height_harderNarasimhan := by intros; simp [Preworld.height]
    size_harderNarasimhan := by
      intro Ω _ _ C C' b n P hC hC' hb c c' _ sup sum hX
      exact h3 hC hC' hb c c' sup sum fun v t X e => (hX v t X e).2 }

theorem zeroed_ht (h1 : MeetsGeneric W.toPreworld) (h2 : PairDominates W.toPreworld) (h3 : SizeUnconditional W.toPreworld) {Ω : Type} (X : W.L Ω) :
    (zeroed W h1 h2 h3).ht X = 0 := rfl


/-- Conversely a system whose heights vanish satisfies H1, H2, H3. -/
theorem hyps_of_ht_zero (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) :
    MeetsGeneric W.toPreworld ∧ PairDominates W.toPreworld ∧ SizeUnconditional W.toPreworld := by
  refine ⟨fun ω Δ X Y => W.meet_neutral ω Δ (h0 _ X) (h0 _ Y), fun {Ω} _ _ {C} z hC => ?_, ?_⟩
  · have hz : W.height z = 0 := by unfold Preworld.height; simp [h0]
    have := W.le_pair_harderNarasimhan z hC
    rw [hz] at this
    exact sub_nonpos.1 (ENNReal.ofReal_eq_zero.1 (le_antisymm this bot_le))
  · intro Ω _ _ C C' b n P hC hC' hb c c' sup sum hX
    exact W.size_harderNarasimhan hC hC' hb c c' (fun k _ => h0 _ _) sup sum fun v t X e => ⟨h0 _ _, hX v t X e⟩

/-- **Zeroing criterion.** The preworld of `W` with `ht` replaced by `0` underlies a
`HeightedPlaceSystem` iff H1, H2, H3 hold for `W`. -/
theorem exists_zeroed_iff :
    (∃ Z : HeightedPlaceSystem, Z.toPreworld = { W.toPreworld with ht := fun _ => 0 }) ↔
      MeetsGeneric W.toPreworld ∧ PairDominates W.toPreworld ∧ SizeUnconditional W.toPreworld := by
  constructor
  · rintro ⟨Z, e⟩
    have h0 : ∀ (P : Preworld), Z.toPreworld = P → (∀ (Ω : Type) (X : P.L Ω), P.ht X = 0) →
        ∀ (Ω : Type) (X : Z.L Ω), Z.ht X = 0 := by
      intro P e hP; subst e; exact hP
    have h := hyps_of_ht_zero Z (h0 _ e fun _ _ => rfl)
    rw [e] at h
    exact h
  · rintro ⟨h1, h2, h3⟩
    exact ⟨zeroed W h1 h2 h3, rfl⟩

variable {W}

/-- Any `In`-structure on a zero-height system has neutral image (field `In.ht_eq`). -/
theorem in_neutral_of_ht_zero {S : ModelOverPrimes.Sites Z.D} (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0)
    (I : W.In S) {Ω : Type} (X : W.L Ω) : extendedHeight (I.sub X) = 0 := by rw [← I.ht_eq, h0]

/-- **The failing field.** Keep the library's embedding data `I` and replace `ht` by `0`.
Every field of `In` is reused verbatim except `ht_eq`, and `ht_eq` holds for the zeroed system
iff the heights of `W` were already zero. -/
theorem zeroed_in_iff {S : ModelOverPrimes.Sites Z.D} (I : W.In S)
    (h1 : MeetsGeneric W.toPreworld) (h2 : PairDominates W.toPreworld) (h3 : SizeUnconditional W.toPreworld) :
    (∃ I' : (zeroed W h1 h2 h3).In S, ∀ (Ω : Type) (X : W.L Ω), I'.sub X = I.sub X) ↔
      ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0 := by
  constructor
  · rintro ⟨I', e⟩ Ω X
    rw [I.ht_eq, ← e]
    exact (I'.ht_eq X).symm
  · intro h0
    exact ⟨{ I with ht_eq := fun X => (in_neutral_of_ht_zero h0 I X).symm }, fun _ _ => rfl⟩


/-! ### What `ht ≡ 0` would force (no `In` needed) -/

/-- With vanishing heights every reduction is injective on each `W.L Ω`. -/
theorem red_injective (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) {Ω : Type} [Finite Ω] [Nonempty Ω]
    (ω : W.Place) (Δ : ℝ) : Function.Injective (fun X : W.L Ω => (W.red ω Δ).sub X) := by
  obtain ⟨g, hg, e⟩ := (W.red ω Δ).exists_sub Ω
  have key : ∀ X Y : W.L Ω, (W.red ω Δ).sub X = (W.red ω Δ).sub Y → X ≤ Y := by
    intro X Y h
    have m := W.meet_neutral ω Δ (h0 _ X) (h0 _ Y)
    unfold Preworld.meet at m
    rw [h, inf_idem, ← e, hg.rk_eq] at m
    have : X ⊓ Y = Y := GaussianFoundations.eq_of_le_of_rk_le inf_le_right m.le
    have m' := W.meet_neutral ω Δ (h0 _ X) (h0 _ Y)
    unfold Preworld.meet at m'
    rw [← h, inf_idem, ← e, hg.rk_eq] at m'
    exact inf_eq_left.1 (GaussianFoundations.eq_of_le_of_rk_le inf_le_left m'.le)
  intro X Y h
  exact le_antisymm (key X Y h) (key Y X h.symm)

/-- ... and injective on flags. -/
theorem red_flag_injective (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) {Ω : Type} [Finite Ω] [Nonempty Ω]
    (ω : W.Place) (Δ : ℝ) : Function.Injective (fun y : W.Flag Ω => (W.red ω Δ).flag y) := by
  obtain ⟨g, hg, e⟩ := (W.red ω Δ).exists_sub Ω
  intro y z h
  ext t
  apply red_injective h0 ω Δ
  have h' := congrArg (fun y : (W.R ω Δ).Flag Ω => y t) h
  simp only [System.Hom.flag, ← e, FiniteCoverTheory.Flags.flagImage_eq_map, GaussianFoundations.Flag.map_apply] at h'
  simpa only [← e] using h'

/-- **Theorem C becomes a global identity.** In a zero-height system satisfying `TheoremC`, the
horizontal flag is exactly invariant under `s ↦ p s`, `σ ↦ frob⁻¹ σ` — globally, not only after
reduction at depth `0`. -/
theorem theoremC_global (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) (hC : Scaling.TheoremC W)
    {Ω : Type} [Finite Ω] [Nonempty Ω] (K : Scaling.Level) (w : Weight) (C : AlgebraicPrime → W.Flag Ω) (p : ℕ)
    (sd : K.Sees w.d) (sC : K.Sees C) (g : K.Good p) (supp : ∀ v, w.d v ≠ 0 → K.Good v.p ∧ v.p ≠ p)
    (ω : W.Place) (hω : W.char ω = p) {s : ℝ} (hs : 0 < s) (σ : GalQ) :
    Scaling.horizontal W w C (p * s) ((W.frob ω)⁻¹ * σ) = Scaling.horizontal W w C s σ :=
  red_flag_injective h0 ω 0 (hC Ω K w C p sd sC (fun v => by unfold Preworld.height; simp [h0]) g supp ω hω s hs σ)

/-! ### Criteria for direction (A): each of these forces some nonzero height -/

/-- A single reduction meet that differs from the generic one forces a nonzero height. -/
theorem exists_ht_ne_zero_of_meet {Ω : Type} [Finite Ω] [Nonempty Ω] {ω : W.Place} {Δ : ℝ} {X Y : W.L Ω}
    (h : W.meet ω Δ X Y ≠ GaussianFoundations.rk (X ⊓ Y)) : ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 := by
  by_contra h0
  push_neg at h0
  exact h (W.meet_neutral ω Δ (h0 _ X) (h0 _ Y))

/-- Two distinct elements with the same reduction at one place and depth force a nonzero height. -/
theorem exists_ht_ne_zero_of_red_eq {Ω : Type} [Finite Ω] [Nonempty Ω] {ω : W.Place} {Δ : ℝ} {X Y : W.L Ω}
    (ne : X ≠ Y) (h : (W.red ω Δ).sub X = (W.red ω Δ).sub Y) : ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 := by
  by_contra h0
  push_neg at h0
  exact ne (red_injective h0 ω Δ h)

/-- Under `TheoremC`, one horizontal flag that is not invariant under `s ↦ p s`, `σ ↦ frob⁻¹ σ`
forces a nonzero height. -/
theorem exists_ht_ne_zero_of_horizontal (hC : Scaling.TheoremC W)
    {Ω : Type} [Finite Ω] [Nonempty Ω] (K : Scaling.Level) (w : Weight) (C : AlgebraicPrime → W.Flag Ω) (p : ℕ)
    (sd : K.Sees w.d) (sC : K.Sees C) (g : K.Good p) (supp : ∀ v, w.d v ≠ 0 → K.Good v.p ∧ v.p ≠ p)
    (ω : W.Place) (hω : W.char ω = p) {s : ℝ} (hs : 0 < s) (σ : GalQ)
    (ne : Scaling.horizontal W w C (p * s) ((W.frob ω)⁻¹ * σ) ≠ Scaling.horizontal W w C s σ) :
    ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 := by
  by_contra h0
  push_neg at h0
  exact ne (theoremC_global h0 hC K w C p sd sC g supp ω hω hs σ)

end ZeroHeightObstruction

#print axioms ZeroHeightObstruction.zeroed
#print axioms ZeroHeightObstruction.zeroed_ht
#print axioms ZeroHeightObstruction.hyps_of_ht_zero
#print axioms ZeroHeightObstruction.exists_zeroed_iff
#print axioms ZeroHeightObstruction.in_neutral_of_ht_zero
#print axioms ZeroHeightObstruction.zeroed_in_iff
#print axioms ZeroHeightObstruction.red_injective
#print axioms ZeroHeightObstruction.red_flag_injective
#print axioms ZeroHeightObstruction.theoremC_global
#print axioms ZeroHeightObstruction.exists_ht_ne_zero_of_meet
#print axioms ZeroHeightObstruction.exists_ht_ne_zero_of_red_eq
#print axioms ZeroHeightObstruction.exists_ht_ne_zero_of_horizontal
