/-
ZeroHeightRound3.lean  (round 3)

Checked against gln commit 9924a353b78b with `lake env lean` (Lean 4.34.1). No sorry/admit/native_decide/axiom.
Notes only (not a Lake target). Written by an AI model (Claude); not by, and not endorsed by, the library's author.

Namespace `ZeroHeightCore` (item 3: slope inequalities of `Theta.Mx.Avg.core`):
* `height_marked_inf`       : relative version of `height_marked`, for an arbitrary sheaf `G`.
* `height_marked_inf_sheaf` : for neutral marks and neutral `Y`,
                              `height (marked ⊓ sheaf Y) = ∑ a, (rk Y - rk (U a ⊓ Y)) * ddeg (V a)`.
* `phi`, `phi_supermodular` : the rank functional `u * rk Y - ∑ a, (rk Y - rk (U a ⊓ Y)) * ddeg (V a)`.
* `core_maximizes`          : a neutral core of neutral marks maximises `phi` over ALL neutral `Y`.
* `le_step`                 : (no neutrality) the step maximises `u * rk (sat G) - height G` over subsheaves.
* `le_phi_core`, `not_neutral_core_of_gain` : the core is non-neutral as soon as one subsheaf of `marked`
                              strictly beats every neutral subobject.
* `core_fixed`              : the core is fixed by every automorphism fixing the marks.
* `no_gain_of_indep`, `no_gain_of_indep'` (item 4): a subsheaf of `marked` whose saturation is independent
                              of the marks is worth at most `max 0 (phi ⊤)`; `ZeroHeightLocal.no_gain_off_sites`
                              is the same for saturations supported off the sites of an embedding.

Namespace `ZeroHeightLocal`:
* item 2: `ht_ne_zero_of_meet`, `eq_of_red_eq`, `ht_ne_zero_of_red_eq`, `flag_eq_of_red_eq`,
  `ht_ne_zero_of_horizontal` : the three criteria are local, they can only fire at a pair (resp. flag)
  containing an element of nonzero height.
* items 1 and 4: `sub_eq_bot_or_top_of_on_compl`, `rk_inf_of_on_compl`, `smul_sub_eq_self`, `of_full_hyp`.
* `exists_ht_ne_zero_of_gain` : direction (A) from one subsheaf with a strict gain.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[GaussianFoundations.World L]` `[Sheaves L]` `[Places L]`.
-/
import Motives.AbelianVarieties.Shtukas.Model.Defs
import Motives.AbelianVarieties.Shtukas.Scaling.Defs
import Motives.AbelianVarieties.Model.Matrix.AverageStep
open scoped FiniteCoverTheory.Flags

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ZeroHeightCore
open GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Lin.Sub MeasureTheory
open GaussianFoundations.Motives (Aut)
open ShtukaTheory.Theta.Mx.Avg

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] {β : Type*} {A : Finset β} {V : β → L.Div} {u : ℝ} {U : β → L.Sub Unit}

theorem sup_inf_eq (G : L.Sheaf Unit) {D E : L.Div} (hD : 0 ≤ D) (hE : 0 ≤ E) (z : D ⊓ E = 0) :
    (ideal D ⊓ G) ⊔ (ideal E ⊓ G) = G := by
  apply le_antisymm (sup_le inf_le_right inf_le_right)
  have h : (ideal D ⊔ ideal E) • G = ideal D • G ⊔ ideal E • G := Apart.sup_smul .ideal_left .ideal_left
  rw [← ideal_inf hD hE, z, ideal_zero, top_smul] at h
  exact h.le.trans (sup_le_sup (le_inf ((smul_le_pow _ _).trans_eq (pow_unit _)) (smul_le_self _ _))
    (le_inf ((smul_le_pow _ _).trans_eq (pow_unit _)) (smul_le_self _ _)))

theorem height_marked_inf (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0) (G : L.Sheaf Unit) :
    height (marked A V U ⊓ G) = height G + ∑ a ∈ A, (height ((sheaf (U a) ⊔ ideal (V a)) ⊓ G) - height G) := by
  induction A using Finset.cons_induction with
  | empty => simp [marked]
  | cons a s n ih =>
    have z : V a ⊓ ∑ a ∈ s, V a = 0 := Reduction.inf_sum_eq_zero (p a) fun a' m => d (ne_of_mem_of_not_mem m n).symm
    have t : ((sheaf (U a) ⊔ ideal (V a)) ⊓ G) ⊔ (marked s V U ⊓ G) = G := by
      apply le_antisymm (sup_le inf_le_right inf_le_right)
      exact (sup_inf_eq G (p a) (Finset.sum_nonneg fun a _ => p a) z).ge.trans
        (sup_le_sup (inf_le_inf_right _ le_sup_right) (inf_le_inf_right _ (ideal_le_marked p)))
    have k := height_sup_add_inf ((sheaf (U a) ⊔ ideal (V a)) ⊓ G) (marked s V U ⊓ G)
    have e : ((sheaf (U a) ⊔ ideal (V a)) ⊓ G) ⊓ (marked s V U ⊓ G) = marked (Finset.cons a s n) V U ⊓ G := by
      simp only [marked, Finset.inf_cons]; exact (inf_inf_distrib_right _ _ _).symm
    rw [t, e, ih] at k
    rw [Finset.sum_cons]; linarith

theorem neutral_sup {X Y : L.Sub Unit} (hX : Neutral X) (hY : Neutral Y) : Neutral (X ⊔ Y) := by
  exact Class.sup Neutral hX hY

theorem sat_marked_inf_sheaf (p : ∀ a, 0 ≤ V a) {Y : L.Sub Unit} (hY : Bdl Y) : sat (marked A V U ⊓ sheaf Y) = Y := by
  apply le_antisymm
  · exact (sat.mono inf_le_right).trans_eq (sat_sheaf hY)
  · have : ideal (∑ a ∈ A, V a) • sheaf Y ≤ marked A V U ⊓ sheaf Y :=
      le_inf (((smul_le_pow _ _).trans_eq (pow_unit _)).trans (ideal_le_marked p)) (smul_le_self _ _)
    have h := sat.mono this
    rwa [sat_ideal_smul, sat_sheaf hY] at h

theorem height_sup_ideal_inf_sheaf {D : L.Div} {X Y : L.Sub Unit} (p : 0 ≤ D) (hX : Neutral X) (hY : Neutral Y) :
    height ((sheaf X ⊔ ideal D) ⊓ sheaf Y) = (rk Y - rk (X ⊓ Y)) * ddeg D := by
  have k := height_sup_add_inf (sheaf X ⊔ ideal D) (sheaf Y)
  have e : sheaf X ⊔ ideal D ⊔ sheaf Y = sheaf (X ⊔ Y) ⊔ ideal D := by rw [sheaf_sup hX hY]; ac_rfl
  rw [e, height_sup_ideal p (neutral_sup hX hY).1, height_sup_ideal p hX.1, height_neutral hY] at k
  have r := rk_sup_add_inf X Y
  have : rk (X ⊔ Y) = rk X + rk Y - rk (X ⊓ Y) := by linarith
  rw [this] at k
  linear_combination k

theorem height_marked_inf_sheaf (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0)
    (hU : ∀ a ∈ A, Neutral (U a)) {Y : L.Sub Unit} (hY : Neutral Y) :
    height (marked A V U ⊓ sheaf Y) = ∑ a ∈ A, (rk Y - rk (U a ⊓ Y)) * ddeg (V a) := by
  rw [height_marked_inf p d, height_neutral hY, zero_add]
  exact Finset.sum_congr rfl fun a m => by rw [height_sup_ideal_inf_sheaf (p a) (hU a m) hY, sub_zero]

theorem ddeg_nonneg' {D : L.Div} (p : 0 ≤ D) : 0 ≤ ddeg D := height_ideal p ▸ height_nonneg _

/-- the rank functional -/
def phi (A : Finset β) (V : β → L.Div) (u : ℝ) (U : β → L.Sub Unit) (Y : L.Sub Unit) : ℝ :=
  u * rk Y - ∑ a ∈ A, (rk Y - rk (U a ⊓ Y)) * ddeg (V a)

theorem phi_supermodular (p : ∀ a, 0 ≤ V a) (X Y : L.Sub Unit) :
    phi A V u U X + phi A V u U Y ≤ phi A V u U (X ⊓ Y) + phi A V u U (X ⊔ Y) := by
  have r := rk_sup_add_inf X Y
  have key : ∑ a ∈ A, (rk (X ⊓ Y) - rk (U a ⊓ (X ⊓ Y))) * ddeg (V a) + ∑ a ∈ A, (rk (X ⊔ Y) - rk (U a ⊓ (X ⊔ Y))) * ddeg (V a)
      ≤ ∑ a ∈ A, (rk X - rk (U a ⊓ X)) * ddeg (V a) + ∑ a ∈ A, (rk Y - rk (U a ⊓ Y)) * ddeg (V a) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have m := rk_sup_add_inf (U a ⊓ X) (U a ⊓ Y)
    have l : rk (U a ⊓ X ⊔ U a ⊓ Y) ≤ rk (U a ⊓ (X ⊔ Y)) := rk_mono (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
    have e : U a ⊓ X ⊓ (U a ⊓ Y) = U a ⊓ (X ⊓ Y) := (inf_inf_distrib_left _ _ _).symm
    rw [e] at m
    have dn := ddeg_nonneg' (p a)
    nlinarith
  unfold phi
  have : u * rk X + u * rk Y = u * rk (X ⊓ Y) + u * rk (X ⊔ Y) := by linear_combination -u * r
  linarith

/-- **Slope inequalities of a neutral core.** -/
theorem core_maximizes (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0)
    (hU : ∀ a ∈ A, Neutral (U a)) (hQ : Neutral (core A V u U)) {Y : L.Sub Unit} (hY : Neutral Y) :
    phi A V u U Y ≤ phi A V u U (core A V u U) := by
  set Q := core A V u U with Qdef
  have S : marked A V U ⊓ sheaf Q = Step ⊥ (marked A V U) (-u) := Step_saturated bot_le (-u)
  have satS : sat (Step ⊥ (marked A V U) (-u)) = Q := rfl
  have lower : ∀ Y', Neutral Y' → Y' ≤ Q → phi A V u U Y' ≤ phi A V u U Q := by
    intro Y' hY' le
    have ab := above_Step (bot_le (a := marked A V U)) (-u) (marked A V U ⊓ sheaf Y') bot_le
      (S ▸ inf_le_inf_left _ (sheaf_mono hQ.1 le))
    rw [satS, ← S, sat_marked_inf_sheaf p hY'.1, height_marked_inf_sheaf p d hU hY', height_marked_inf_sheaf p d hU hQ] at ab
    unfold phi; linarith
  have upper : ∀ Y', Neutral Y' → Q ≤ Y' → phi A V u U Y' ≤ phi A V u U Q := by
    intro Y' hY' le
    have be := below_Step (bot_le (a := marked A V U)) (-u) (marked A V U ⊓ sheaf Y')
      (S ▸ inf_le_inf_left _ (sheaf_mono hY'.1 le)) inf_le_left
    rw [satS, ← S, sat_marked_inf_sheaf p hY'.1, height_marked_inf_sheaf p d hU hY', height_marked_inf_sheaf p d hU hQ] at be
    unfold phi; linarith
  have sm := phi_supermodular (A := A) (u := u) (U := U) p Y Q
  have l1 := lower (Y ⊓ Q) (Class.inf Neutral hY hQ) inf_le_right
  have l2 := upper (Y ⊔ Q) (neutral_sup hY hQ) le_sup_right
  linarith

/-- The core is fixed by every automorphism fixing the marks. -/
theorem core_fixed (τ : Aut L) (h : ∀ a, τ • U a = U a) : τ • core A V u U = core A V u U := by
  rw [← core_smul]; simp only [h]

/-- **Variational bound, no neutrality needed.** The step maximises `G ↦ u * rk (sat G) - height G`
over all subsheaves of `marked`. -/
theorem le_step (G : L.Sheaf Unit) (le : G ≤ marked A V U) :
    u * rk (sat G) - height G ≤ u * rk (core A V u U) - height (Step ⊥ (marked A V U) (-u)) := by
  have hS : Step ⊥ (marked A V U) (-u) ≤ marked A V U := Step_le bot_le (-u)
  have ab := above_Step (bot_le (a := marked A V U)) (-u) (G ⊓ Step ⊥ (marked A V U) (-u)) bot_le inf_le_right
  have be := below_Step (bot_le (a := marked A V U)) (-u) (G ⊔ Step ⊥ (marked A V U) (-u)) le_sup_right (sup_le le hS)
  have hm := height_sup_add_inf G (Step ⊥ (marked A V U) (-u))
  have rm := rk_sat_fibre (1 : Mat Unit Unit) G (Step ⊥ (marked A V U) (-u))
  simp at rm
  have i : sat (G ⊓ Step ⊥ (marked A V U) (-u)) = sat G ⊓ sat (Step ⊥ (marked A V U) (-u)) := by simp
  have j : sat (G ⊔ Step ⊥ (marked A V U) (-u)) = sat G ⊔ sat (Step ⊥ (marked A V U) (-u)) := by simp
  rw [i] at ab
  rw [j] at be
  have cq : rk (core A V u U) = rk (sat (Step ⊥ (marked A V U) (-u))) := rfl
  rw [cq]
  have rm' := congrArg (fun x => u * x) rm
  simp only [mul_add] at rm'
  linarith

/-- If the core of neutral marks is neutral, no subsheaf of `marked` beats the best neutral subobject. -/
theorem le_phi_core (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0)
    (hU : ∀ a ∈ A, Neutral (U a)) (hQ : Neutral (core A V u U)) (G : L.Sheaf Unit) (le : G ≤ marked A V U) :
    u * rk (sat G) - height G ≤ phi A V u U (core A V u U) := by
  have h := le_step (u := u) G le
  have S : marked A V U ⊓ sheaf (core A V u U) = Step ⊥ (marked A V U) (-u) := Step_saturated bot_le (-u)
  rw [← S, height_marked_inf_sheaf p d hU hQ] at h
  exact h

/-- **Criterion for a non-neutral core** (the missing lemma for direction (A), route (i), in sharp form):
a subsheaf of `marked` whose value `u * rk (sat G) - height G` strictly beats `phi` of every neutral
subobject forces the core to be non-neutral. -/
theorem not_neutral_core_of_gain (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0)
    (hU : ∀ a ∈ A, Neutral (U a)) (G : L.Sheaf Unit) (le : G ≤ marked A V U)
    (gain : ∀ Y : L.Sub Unit, Neutral Y → phi A V u U Y < u * rk (sat G) - height G) : ¬Neutral (core A V u U) :=
  fun hQ => (gain _ hQ).not_ge (le_phi_core p d hU hQ G le)

/-! ### Item 4: subsheaves whose saturation is independent of the marks never gain -/

theorem sheaf_sup_of_indep {X P : L.Sub Unit} (i : Indep X P) (b : Bdl X) (b' : Bdl P) : sheaf (X ⊔ P) = sheaf X ⊔ sheaf P := by
  have := sheaf_sat_eq_iff (F := sheaf X ⊔ sheaf P)
  rw [Hom.map_sup, sat_sheaf b, sat_sheaf b', height_sheaf_sup b b', i.ht_inf b b', i.ht_sup b b'] at this
  exact this.2 (by linarith)

theorem height_sup_ideal_inf_sheaf_indep {D : L.Div} {X P : L.Sub Unit} (p : 0 ≤ D) (hX : Neutral X) (bP : Bdl P) (i : Indep X P) :
    height ((sheaf X ⊔ ideal D) ⊓ sheaf P) = ht P + (rk P - rk X * rk P) * ddeg D := by
  have k := height_sup_add_inf (sheaf X ⊔ ideal D) (sheaf P)
  have e : sheaf X ⊔ ideal D ⊔ sheaf P = sheaf (X ⊔ P) ⊔ ideal D := by rw [sheaf_sup_of_indep i hX.1 bP]; ac_rfl
  rw [e, height_sup_ideal p (Bdl.sup hX.1 bP), height_sup_ideal p hX.1, height_sheaf bP] at k
  have r := rk_sup_add_inf X P
  rw [i.rk_inf] at r
  have : rk (X ⊔ P) = rk X + rk P - rk X * rk P := by linarith
  rw [this] at k
  linear_combination k

/-- A subsheaf of `marked` whose saturation is independent of every mark (for instance supported off the
sites of the marks) is worth at most `rk * phi ⊤ - ht`: it never beats the neutral candidates `⊥`, `⊤`. -/
theorem no_gain_of_indep (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0)
    (hU : ∀ a ∈ A, Neutral (U a)) (G : L.Sheaf Unit) (le : G ≤ marked A V U) (ind : ∀ a ∈ A, Indep (U a) (sat G)) :
    u * rk (sat G) - height G ≤ rk (sat G) * (u - ∑ a ∈ A, (1 - rk (U a)) * ddeg (V a)) - ht (sat G) := by
  have bP : Bdl (sat G) := isBundle_sat G
  have h1 : height (marked A V U ⊓ sheaf (sat G)) ≤ height G :=
    height_anti (le_inf le (le_sheaf_sat G)) (sat_marked_inf_sheaf p bP).le
  have h2 : height (marked A V U ⊓ sheaf (sat G)) = ht (sat G) + rk (sat G) * ∑ a ∈ A, (1 - rk (U a)) * ddeg (V a) := by
    rw [height_marked_inf p d, height_sheaf bP, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a m => by
      rw [height_sup_ideal_inf_sheaf_indep (p a) (hU a m) bP (ind a m)]; ring
  rw [h2] at h1
  linarith

theorem no_gain_of_indep' (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0)
    (hU : ∀ a ∈ A, Neutral (U a)) (G : L.Sheaf Unit) (le : G ≤ marked A V U) (ind : ∀ a ∈ A, Indep (U a) (sat G)) :
    u * rk (sat G) - height G ≤ max 0 (u - ∑ a ∈ A, (1 - rk (U a)) * ddeg (V a)) := by
  have h := no_gain_of_indep (u := u) p d hU G le ind
  have n := Degrees.ht_nonneg (isBundle_sat G)
  have r0 := rk_nonneg (sat G)
  have r1 := rk_le_one (sat G)
  rcases le_total 0 (u - ∑ a ∈ A, (1 - rk (U a)) * ddeg (V a)) with c | c
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

end ZeroHeightCore

noncomputable section
namespace ZeroHeightLocal
open ShtukaTheory
open GaussianFoundations (Lin Sheaves Places On Neutral)
open GaussianFoundations.Flag (extendedHeight eheight_eq_zero)
open GaussianFoundations.Motives (Aut)

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Z : ModelOverPrimes.Zones L}
  {S : ModelOverPrimes.Sites Z.D} {W : HeightedPlaceSystem}

/-! ### Item 2: the criteria are local -/

theorem ht_ne_zero_of_meet {Ω : Type} [Finite Ω] [Nonempty Ω] {ω : W.Place} {Δ : ℝ} {X Y : W.L Ω}
    (h : W.meet ω Δ X Y ≠ GaussianFoundations.rk (X ⊓ Y)) : W.ht X ≠ 0 ∨ W.ht Y ≠ 0 := by
  by_contra c
  push_neg at c
  exact h (W.meet_neutral ω Δ c.1 c.2)

theorem eq_of_red_eq {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) {X Y : W.L Ω}
    (hX : W.ht X = 0) (hY : W.ht Y = 0) (h : (W.red ω Δ).sub X = (W.red ω Δ).sub Y) : X = Y := by
  obtain ⟨g, hg, e⟩ := (W.red ω Δ).exists_sub Ω
  have m := W.meet_neutral ω Δ hX hY
  unfold Preworld.meet at m
  have m' := m
  rw [h, inf_idem, ← e, hg.rk_eq] at m
  rw [← h, inf_idem, ← e, hg.rk_eq] at m'
  have a : X ⊓ Y = Y := GaussianFoundations.eq_of_le_of_rk_le inf_le_right m.le
  have b : X ⊓ Y = X := GaussianFoundations.eq_of_le_of_rk_le inf_le_left m'.le
  exact b.symm.trans a

theorem ht_ne_zero_of_red_eq {Ω : Type} [Finite Ω] [Nonempty Ω] {ω : W.Place} {Δ : ℝ} {X Y : W.L Ω}
    (ne : X ≠ Y) (h : (W.red ω Δ).sub X = (W.red ω Δ).sub Y) : W.ht X ≠ 0 ∨ W.ht Y ≠ 0 := by
  by_contra c
  push_neg at c
  exact ne (eq_of_red_eq ω Δ c.1 c.2 h)

theorem flag_eq_of_red_eq {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) {y z : W.Flag Ω}
    (hy : ∀ t, W.ht (y t) = 0) (hz : ∀ t, W.ht (z t) = 0) (h : (W.red ω Δ).flag y = (W.red ω Δ).flag z) : y = z := by
  obtain ⟨g, hg, e⟩ := (W.red ω Δ).exists_sub Ω
  ext t
  apply eq_of_red_eq ω Δ (hy t) (hz t)
  have h' := congrArg (fun y : (W.R ω Δ).Flag Ω => y t) h
  simp only [System.Hom.flag, ← e, FiniteCoverTheory.Flags.flagImage_eq_map, GaussianFoundations.Flag.map_apply] at h'
  simpa only [← e] using h'

theorem ht_ne_zero_of_horizontal (hC : Scaling.TheoremC W)
    {Ω : Type} [Finite Ω] [Nonempty Ω] (K : Scaling.Level) (w : Weight) (C : AlgebraicPrime → W.Flag Ω) (p : ℕ)
    (sd : K.Sees w.d) (sC : K.Sees C) (hCv : ∀ v, W.height (C v) = 0) (g : K.Good p) (supp : ∀ v, w.d v ≠ 0 → K.Good v.p ∧ v.p ≠ p)
    (ω : W.Place) (hω : W.char ω = p) {s : ℝ} (hs : 0 < s) (σ : GalQ)
    (ne : Scaling.horizontal W w C (p * s) ((W.frob ω)⁻¹ * σ) ≠ Scaling.horizontal W w C s σ) :
    ∃ t, W.ht (Scaling.horizontal W w C (p * s) ((W.frob ω)⁻¹ * σ) t) ≠ 0 ∨ W.ht (Scaling.horizontal W w C s σ t) ≠ 0 := by
  by_contra c
  push_neg at c
  exact ne (flag_eq_of_red_eq ω 0 (fun t => (c t).1) (fun t => (c t).2) (hC Ω K w C p sd sC hCv g supp ω hω s hs σ))

/-! ### Items 1 and 4: supports -/

theorem sub_eq_bot_or_top_of_on_compl {T : System} (I : T.In L) {Ω : Type} [Finite Ω] [Nonempty Ω] (X : T.L Ω)
    (h : On I.sitesᶜ (I.sub X)) : I.sub X = ⊥ ∨ I.sub X = ⊤ := by
  by_cases n : I.sub X = ⊥
  · exact .inl n
  · right
    have := (GaussianFoundations.On.indep_compl (I.on_sub X) h).rk_inf
    rw [inf_idem, left_eq_mul₀ (mt GaussianFoundations.rk_eq_zero.1 n)] at this
    exact GaussianFoundations.eq_of_le_of_rk_le le_top (by simp [this])

theorem rk_inf_of_on_compl {T : System} (I : T.In L) {Ω : Type} [Finite Ω] [Nonempty Ω] (X : T.L Ω) {P : L.Sub Unit}
    (h : On I.sitesᶜ P) : GaussianFoundations.rk (I.sub X ⊓ P) = GaussianFoundations.rk (I.sub X) * GaussianFoundations.rk P :=
  (GaussianFoundations.On.indep_compl (I.on_sub X) h).rk_inf

theorem smul_sub_eq_self {T : System} (I : T.In L) {Ω : Type} [Finite Ω] [Nonempty Ω] (X : T.L Ω) {τ : Aut L}
    (h : On I.sitesᶜ (Aut.graph τ)) : τ • I.sub X = I.sub X :=
  Aut.smul_eq_self h (by rw [compl_compl]; exact I.on_sub X)

theorem of_full_hyp {T : System} (I : T.In L) {Ω : Type} [Finite Ω] [Nonempty Ω] {Y : L.Sub Unit}
    (a : ∀ σ τ : Aut L, (∀ X : T.L Ω, σ • I.sub X = τ • I.sub X) → σ • Y = τ • Y)
    (b : ∀ (τ : Aut L) (U : Set GaussianFoundations.Site), U.Countable → (∀ X : T.L Ω, On U (τ • I.sub X)) → On U (τ • Y)) :
    On I.sites Y ∧ ∀ τ : Aut L, On I.sitesᶜ (Aut.graph τ) → τ • Y = Y := by
  refine ⟨?_, fun τ h => ?_⟩
  · have := b 1 I.sites I.countable fun X => by rw [one_smul]; exact I.on_sub X
    rwa [one_smul] at this
  · have := a τ 1 fun X => by rw [one_smul]; exact smul_sub_eq_self I X h
    rwa [one_smul] at this

/-! ### Direction (A), route (i), as a criterion on `W` -/

/-- Under `In`: if for some finite family `A` of elements of `W`, pairwise coprime effective divisors and a
threshold `u` some subsheaf of the marked sheaf strictly beats every neutral subobject, then `W` has an
element of nonzero height. -/
theorem exists_ht_ne_zero_of_gain (I : W.In S) {Ω : Type} (A : Finset (W.L Ω)) (V : W.L Ω → L.Div) (u : ℝ)
    (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0)
    (G : L.Sheaf Unit) (le : G ≤ Theta.Mx.Avg.marked A V fun a => I.sub a)
    (gain : ∀ Y : L.Sub Unit, Neutral Y → ZeroHeightCore.phi A V u (fun a => I.sub a) Y <
      u * GaussianFoundations.rk (GaussianFoundations.Sheaf.sat G) - GaussianFoundations.Sheaf.height G) :
    ∃ (Ω' : Type) (X : W.L Ω'), W.ht X ≠ 0 := by
  by_contra c
  push_neg at c
  have n : ∀ X : W.L Ω, Neutral (I.sub X) := fun X => by
    have := c Ω X; rwa [I.ht_eq, eheight_eq_zero] at this
  obtain ⟨Q, e⟩ := I.full Ω (Y := Theta.Mx.Avg.core A V u fun a => I.sub a)
    (fun σ τ h => by rw [← Theta.Mx.Avg.core_smul, ← Theta.Mx.Avg.core_smul, funext h])
    (fun τ U' _ o => by rw [← Theta.Mx.Avg.core_smul]; exact Theta.Mx.Avg.on_core A V u o)
  exact ZeroHeightCore.not_neutral_core_of_gain p d (fun a _ => n a) G le gain (e ▸ n Q)

/-- Item 4 on `W`: a subsheaf of the marked sheaf whose saturation is supported off the sites of the
embedding (as the `left` kernel and code objects are) gains nothing over `⊥` and `⊤`. -/
theorem no_gain_off_sites {T : System} (I : T.In L) {Ω : Type} [Finite Ω] [Nonempty Ω] (A : Finset (T.L Ω)) (V : T.L Ω → L.Div) (u : ℝ)
    (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0) (n : ∀ a ∈ A, Neutral (I.sub a))
    (G : L.Sheaf Unit) (le : G ≤ Theta.Mx.Avg.marked A V fun a => I.sub a)
    (off : On I.sitesᶜ (GaussianFoundations.Sheaf.sat G)) :
    u * GaussianFoundations.rk (GaussianFoundations.Sheaf.sat G) - GaussianFoundations.Sheaf.height G ≤
      max 0 (u - ∑ a ∈ A, (1 - GaussianFoundations.rk (I.sub a)) * GaussianFoundations.ddeg (V a)) :=
  ZeroHeightCore.no_gain_of_indep' p d n G le fun a _ => GaussianFoundations.On.indep_compl (I.on_sub a) off

end ZeroHeightLocal

#print axioms ZeroHeightCore.sup_inf_eq
#print axioms ZeroHeightCore.height_marked_inf
#print axioms ZeroHeightCore.neutral_sup
#print axioms ZeroHeightCore.sat_marked_inf_sheaf
#print axioms ZeroHeightCore.height_sup_ideal_inf_sheaf
#print axioms ZeroHeightCore.height_marked_inf_sheaf
#print axioms ZeroHeightCore.ddeg_nonneg'
#print axioms ZeroHeightCore.phi
#print axioms ZeroHeightCore.phi_supermodular
#print axioms ZeroHeightCore.core_maximizes
#print axioms ZeroHeightCore.core_fixed
#print axioms ZeroHeightCore.le_step
#print axioms ZeroHeightCore.le_phi_core
#print axioms ZeroHeightCore.not_neutral_core_of_gain
#print axioms ZeroHeightCore.sheaf_sup_of_indep
#print axioms ZeroHeightCore.height_sup_ideal_inf_sheaf_indep
#print axioms ZeroHeightCore.no_gain_of_indep
#print axioms ZeroHeightCore.no_gain_of_indep'
#print axioms ZeroHeightLocal.no_gain_off_sites
#print axioms ZeroHeightLocal.ht_ne_zero_of_meet
#print axioms ZeroHeightLocal.eq_of_red_eq
#print axioms ZeroHeightLocal.ht_ne_zero_of_red_eq
#print axioms ZeroHeightLocal.flag_eq_of_red_eq
#print axioms ZeroHeightLocal.ht_ne_zero_of_horizontal
#print axioms ZeroHeightLocal.sub_eq_bot_or_top_of_on_compl
#print axioms ZeroHeightLocal.rk_inf_of_on_compl
#print axioms ZeroHeightLocal.smul_sub_eq_self
#print axioms ZeroHeightLocal.of_full_hyp
#print axioms ZeroHeightLocal.exists_ht_ne_zero_of_gain
