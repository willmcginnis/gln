import ProjectNative238
import ZeroHeightReductions
import Motives.AbelianVarieties.Shtukas.Scaling.ExactLawDepthZero
import Motives.AbelianVarieties.Model.Main

/-!
For every `AbelianMotives.Base`, every `Sites` over its zones and every `W.In S`: two objects of finite
height on one finite nonempty `Ω` whose reductions agree at depth `0` and separate at a positive depth at
the same place. Depth `0` is the library's own: the rank of a meet of two reductions there is the limit of its
values at depths tending to `0` from above (`tendsto_meet`).

Inputs: the library's `HasStages.theoremC` (exact Frobenius law at depth zero), and itzikgolo's
`canonical_windows` and `arithmetic_closed` from `ProjectNative238` (Apache-2.0), imported unchanged.
Written by an AI model (Claude). Not by, and not endorsed by, the author of the library.
-/

noncomputable section
set_option maxHeartbeats 4000000
open scoped FiniteCoverTheory.Flags ENNReal Topology
open MeasureTheory Filter TensorProduct
open ShtukaTheory ShtukaTheory.Scaling ShtukaTheory.ModelOverPrimes
open GaussianFoundations (Flag rk)
open FiniteCoverTheory.Flags (clip clip_mem_Icc_const tendsto_truncation)

namespace ReductionNotes
variable (W : HeightedPlaceSystem)

/-- A horizontal average of zero-height marks, seen by a level and weighted at good primes, that has
nonzero height. -/
structure LiveAverage where
  Ω : Type
  [fin : Finite Ω]
  [ne : Nonempty Ω]
  K : Level
  w : Weight
  C : AlgebraicPrime → W.Flag Ω
  b : ℝ
  b_nonneg : 0 ≤ b
  sees_d : K.Sees w.d
  sees : K.Sees C
  neutral (v) : W.height (C v) = 0
  good (v) : w.d v ≠ 0 → K.Good v.p
  cap (v) : C v ∈ Set.Icc (Flag.const (-b)) (Flag.const b)
  live : W.height (horizontal W w C 1 1) ≠ 0

attribute [instance] LiveAverage.fin LiveAverage.ne

section
variable {W} {Ω : Type} [Finite Ω] [Nonempty Ω] [HeightAverageLaws]

theorem clip_live {K : Level} {w : Weight} {C : AlgebraicPrime → W.Flag Ω} (sd : K.Sees w.d) (sC : K.Sees C)
    (neutral : ∀ v, W.height (C v) = 0) (good : ∀ v, w.d v ≠ 0 → K.Good v.p)
    (live : W.height (W.avg w 1 C) ≠ 0) : Nonempty (LiveAverage W) := by
  classical
  have near : {y : W.Flag Ω | 0 < W.height y} ∈ 𝓝 (W.avg w 1 C) :=
    W.height_lowerSemicontinuous₂ _ _ (pos_iff_ne_zero.2 live)
  obtain ⟨ε, he, ball⟩ := Metric.mem_nhds_iff.mp near
  have loc : AlgebraicPrime.LocConst C := ⟨K.H.toOpenSubgroup, sC⟩
  obtain ⟨S, supp⟩ := w.simple.supp
  have close : ∀ᶠ b : ℝ in atTop, ∀ y ∈ C '' {v | v.p ∈ S}, dist (clip y (-b) b) y < ε / 2 :=
    (loc.finite_image S).eventually_all.2 fun y _ => (Metric.tendsto_nhds.mp (tendsto_truncation y)) _ (half_pos he)
  obtain ⟨b, hb, close⟩ := ((eventually_gt_atTop (0 : ℝ)).and close).exists
  have sD : K.Sees fun v => clip (C v) (-b) b := fun g hg v =>
    congrArg (fun y => clip y (-b) b) (sC g hg v)
  have locD : AlgebraicPrime.LocConst fun v => clip (C v) (-b) b := ⟨K.H.toOpenSubgroup, sD⟩
  have bound : dist (W.avg w 1 fun v => clip (C v) (-b) b) (W.avg w 1 C) ≤ ε / 2 :=
    W.dist_avg_le one_pos locD.marks loc.marks fun v d =>
      (close _ ⟨v, not_imp_comm.1 (supp v) d, rfl⟩).le
  refine ⟨⟨Ω, K, w, fun v => clip (C v) (-b) b, b, hb.le, sd, sD, fun v => ?_, good,
    fun v => clip_mem_Icc_const _ (by linarith), ?_⟩⟩
  · exact nonpos_iff_eq_zero.mp ((W.height_clip_le₂ (C v) (-b) b).trans (neutral v).le)
  · have e : horizontal W w (fun v => clip (C v) (-b) b) 1 1 = W.avg w 1 fun v => clip (C v) (-b) b := by
      simp only [horizontal, mean, Preworld.avg, inv_one, one_smul]
    rw [e]
    exact (ball (Metric.mem_ball.mpr (bound.trans_lt (half_lt_self he)))).ne'

variable {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [Module.Finite R O]

omit [Finite Ω] [Nonempty Ω] in
theorem live_of_shtuka (T : GalRep R O) {n t : ℕ} {u : ℝ} (h : W.ht (T.shtuka W 1 n t u) ≠ 0) :
    Nonempty (LiveAverage W) := by
  classical
  rw [Height238.canonical_height W T one_pos] at h
  have hh : W.height (W.hn (Height238.rawMarks W T 1 n t)) ≠ 0 := fun z => h ((W.height_eq_zero _).1 z _)
  have pos : 0 < ∫ v, T.raw T.frame (GalRep.win n) v := by
    refine (integral_nonneg fun v => T.unnormalised_nonneg _ _ v).lt_of_ne fun z => hh ?_
    have zero : Height238.rawMarks W T 1 n t = fun _ => 0 := by
      funext v
      unfold Height238.rawMarks
      rw [← z, div_zero, mul_zero, Flag.zero_smul]
    have sm : AlgebraicPrime.Simple (Height238.rawMarks W T 1 n t) := Height238.raw_simple W T 1 n t
    have sb : AlgebraicPrime.Simple (fun _ : AlgebraicPrime => (0 : ℝ)) :=
      ⟨⟨⊤, fun _ _ _ => rfl⟩, ∅, fun _ _ => rfl⟩
    have l := W.height_harderNarasimhan (b := fun _ => 0) sm sb fun v => by
      rw [zero, neg_zero]
      exact ⟨FiniteCoverTheory.Flags.anchor_nonpos le_rfl, FiniteCoverTheory.Flags.anchor_nonneg le_rfl⟩
    simpa using l
  let w := T.weight T.frame (GalRep.win n)
  have wd (v) : w.d v = T.raw T.frame (GalRep.win n) v / ∫ x, T.raw T.frame (GalRep.win n) x :=
    T.stable_frame.weight_d pos v
  let m := max n (T.expo + 1)
  let K := T.level m
  have inK {g : GalQ} (hg : g ∈ K.H) : g ∈ T.ker m := T.ker_of_level hg
  have sf := T.stable_frame.mono (le_max_right n (T.expo + 1))
  have mem {v : AlgebraicPrime} (hv : v.p ∈ Galois.window T.S (GalRep.win n)) {g : GalQ} (hg : g ∈ K.H) :
      (g • v).frob ∈ T.frame ↔ v.frob ∈ T.frame := by
    rw [sf.frob_smul (Galois.mem_window.1 hv).1 (Galois.mem_window.1 hv).2.1 g, sf.mul_mem_iff (inv_mem (inK hg)),
      sf.left_iff (inK hg)]
  have sraw : K.Sees (T.raw T.frame (GalRep.win n)) := fun g hg v => by
    unfold GalRep.raw
    rw [AlgebraicPrime.smul_p]
    by_cases hv : v.p ∈ Galois.window T.S (GalRep.win n)
    · simp only [hv, true_and, mem hv hg]
    · simp only [hv, false_and, ite_false]
  have sd : K.Sees w.d := fun g hg v => by rw [wd, wd, sraw g hg v]
  have win {v} (d : w.d v ≠ 0) : v.p ∈ Galois.window T.S (GalRep.win n) ∧ v.frob ∈ T.frame :=
    T.raw_ne_zero_iff_mem_window.1 fun z => d (by rw [wd, z, zero_div])
  let C (v : AlgebraicPrime) : W.Flag (Res R (O ⊗[R] R) n) :=
    if w.d v = 0 then 0 else (Module.finrank R O : ℝ) • GalRep.mark W (T.ρ v.frob) (W.β R n t)
  have sC : K.Sees C := fun g hg v => by
    simp only [C, sd g hg v]
    split_ifs with d
    · rfl
    · have e := T.frob_smul_sub (Galois.mem_window.1 (win d).1).1 (Galois.mem_window.1 (win d).1).2.1
        (T.ker_antitone (le_max_left n (T.expo + 1)) (inK hg)) (T.stable_frame.sub _ (win d).2)
      rw [GalRep.mark_eq_of_mk_eq (W := W) (Res.mk_eq_mk.2 e) (W.β R n t)]
  have neutral (v) : W.height (C v) = 0 := by
    simp only [C]
    split_ifs with d
    · exact W.height_zero
    · have hb := (W.height_eq_zero _).mpr (DerivedFlagNotes.zeroHeight_β W R n t)
      have hm : W.height (GalRep.mark W (T.ρ v.frob) (W.β R n t)) = 0 := by
        unfold GalRep.mark
        exact le_bot_iff.mp ((W.height_along _ _).trans hb.le)
      rw [W.height_dil, hm, mul_zero]
  refine clip_live sd sC neutral (fun v d => T.level_good.2
    ⟨(Galois.mem_window.1 (win d).1).1, (Galois.mem_window.1 (win d).1).2.1⟩) ?_
  have e : W.avg w 1 C = (1⁻¹ : ℝ) • W.hn (Height238.rawMarks W T 1 n t) := by
    unfold Preworld.avg Height238.rawMarks
    congr 2
    funext v
    simp only [C]
    split_ifs with d
    · rw [← wd v, d, mul_zero, Flag.zero_smul, Flag.zero_smul]
    · rw [← wd v]
  rw [e, W.height_dil, inv_one, ENNReal.ofReal_one, one_mul]
  exact hh

end

theorem exists_live [W.HasScaling] : Nonempty (LiveAverage W) := by
  let _ := elementFunctorNoiseTheory_holds
  let _ : W.HasShtukas := ShtukaTheory.Shtuka.hasShtukas W
  obtain ⟨ρ, d⟩ := Height238.arithmetic_closed
  obtain ⟨T, _, _, K, _, N, h⟩ := Height238.canonical_windows W d
  obtain ⟨n, _, _, ⟨t, _, u, hu⟩, _⟩ := h N le_rfl 1 one_pos
  exact live_of_shtuka T hu

namespace LiveAverage
variable {W} (A : LiveAverage W)

abbrev hor (s : ℝ) (σ : GalQ) : W.Flag A.Ω := horizontal W A.w A.C s σ

theorem height_hor {s : ℝ} (hs : 0 < s) (σ : GalQ) : W.height (A.hor s σ) ≤ .ofReal (4 * s * A.b ^ 2) := by
  have k := W.height_avg (w := Shtuka.Loc.moved A.sees_d σ) (C := fun v => A.C (σ⁻¹ • v)) (b := A.b) hs
    (Shtuka.Loc.sees_smul A.sees σ).marks fun v _ => A.cap _
  exact k

/-- Frobenius at a prime outside the support moves some horizontal average. -/
theorem exists_moved {p : ℕ} (hp : p.Prime) (F : GalQ) :
    ∃ s > 0, ∃ σ, A.hor (p * s) (F⁻¹ * σ) ≠ A.hor s σ := by
  by_contra! h
  have p0 : (0 : ℝ) < p := mod_cast hp.pos
  have step (k : ℕ) : A.hor 1 1 = A.hor ((p : ℝ)⁻¹ ^ k) (F ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, ← h ((p : ℝ)⁻¹ ^ (k + 1)) (by positivity) (F ^ (k + 1)), pow_succ', pow_succ' F, inv_mul_cancel_left,
        mul_inv_cancel_left₀ p0.ne']
  apply A.live
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto' (x := atTop) (f := fun k : ℕ => ENNReal.ofReal (4 * (p : ℝ)⁻¹ ^ k * A.b ^ 2)) ?_ fun k => ?_)
  · rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have z := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt))
    simpa using (z.const_mul 4).mul_const (A.b ^ 2)
  · have e := step k
    change W.height (A.hor 1 1) ≤ _
    rw [e]
    exact A.height_hor (by positivity) _

end LiveAverage

/-- What is proved: agreement at depth `0` and separation at a positive depth, at the same place,
for two objects of finite height. -/
def AgreeThenSeparate : Prop :=
  ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ (X Y : W.L Ω) (ω : W.Place) (Δ : ℝ), 0 < Δ ∧ W.ht X ≠ ∞ ∧ W.ht Y ≠ ∞ ∧
    (W.red ω 0).sub X = (W.red ω 0).sub Y ∧ (W.red ω Δ).sub X ≠ (W.red ω Δ).sub Y

theorem measurable_ht_step {Ω : Type} [Finite Ω] [Nonempty Ω] (y : W.Flag Ω) : Measurable fun t => W.ht (y t) :=
  measurable_of_Ioi fun c => y.measurableSet_step ((W.height_lowerSemicontinuous Ω).isOpen_preimage c)

theorem flag_sub_eq {Ω : Type} [Finite Ω] [Nonempty Ω] {ω : W.Place} {Δ : ℝ} {y z : W.Flag Ω}
    (e : (W.red ω Δ).flag y = (W.red ω Δ).flag z) (t : ℝ) : (W.red ω Δ).sub (y t) = (W.red ω Δ).sub (z t) := by
  rw [System.Hom.flag_eq_map, System.Hom.flag_eq_map] at e
  simpa only [Flag.map_apply, System.Hom.coe_subFlagMap₂] using congrArg (fun q => q t) e

theorem agreeThenSeparate_of_scaling [W.HasScaling] (c : TheoremC W) : AgreeThenSeparate W := by
  classical
  obtain ⟨A⟩ := exists_live W
  obtain ⟨S, supp⟩ := A.w.simple.supp
  obtain ⟨p, le, hp⟩ := Nat.exists_infinite_primes (max 5 ((A.K.S ∪ S).sup id + 1))
  have out : p ∉ A.K.S ∪ S := fun m => by
    have := Finset.le_sup (f := id) m
    have := (le_max_right _ _).trans le
    simp only [id] at *
    omega
  rw [Finset.mem_union, not_or] at out
  have gp : A.K.Good p := ⟨hp, (le_max_left _ _).trans le, out.1⟩
  have law := c A.Ω A.K A.w A.C p A.sees_d A.sees A.neutral gp fun v d =>
    ⟨A.good v d, fun e => d (supp v (e ▸ out.2))⟩
  -- a coset of the level that contains Frobenius on a set of places of positive measure
  have hH : IsOpen (A.K.H : Set GalQ) := A.K.H.toOpenSubgroup.isOpen
  let B (g : GalQ) : Set W.Place := {ω | W.char ω = p ∧ g⁻¹ * W.frob ω ∈ A.K.H}
  have mB (g) : MeasurableSet (B g) :=
    (W.measurableSet_char (· = p)).inter (W.measurable_frob ((hH.preimage (continuous_const.mul continuous_id)).measurableSet))
  have : A.K.H.toSubgroup.FiniteIndex := ShtukaTheory.finiteIndex_of_isOpen hH
  obtain ⟨g, hg⟩ : ∃ g, volume (B g) ≠ 0 := by
    by_contra! z
    have n : volume (⋃ q : GalQ ⧸ A.K.H.toSubgroup, B q.out) = 0 := measure_iUnion_null fun q => z _
    have one := (W.isProbability_above (.inr hp)).measure_univ
    rw [W.above_apply, Set.univ_inter] at one
    refine one_ne_zero (one.symm.trans (measure_mono_null (fun ω hω => ?_) n))
    refine Set.mem_iUnion.2 ⟨QuotientGroup.mk (W.frob ω), hω, ?_⟩
    exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  obtain ⟨ω₀, h₀⟩ := nonempty_of_measure_ne_zero hg
  obtain ⟨s, hs, σ, ne⟩ := A.exists_moved hp g
  have p0 : (0 : ℝ) < p := mod_cast hp.pos
  have same {ω} (m : ω ∈ B g) : A.hor (p * s) ((W.frob ω)⁻¹ * σ) = A.hor (p * s) (g⁻¹ * σ) := by
    have i := A.K.H.isNormal'.conj_mem _ (inv_mem m.2) (g⁻¹ * σ)⁻¹
    have j := Shtuka.Laws.horizontal_mul W (s := p * s) A.sees_d A.sees (g⁻¹ * σ) i
    refine Eq.trans (congrArg (A.hor (p * s)) ?_) j
    group
  set y := A.hor (p * s) (g⁻¹ * σ) with hy
  set z := A.hor s σ with hz
  have agree {ω} (m : ω ∈ B g) : (W.red ω 0).flag y = (W.red ω 0).flag z := by
    have l := law ω m.1 s hs σ
    exact (congrArg (W.red ω 0).flag (same m)).symm.trans l
  have fy : ∀ᵐ t, W.ht (y t) < ∞ := ae_lt_top (measurable_ht_step W y)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (A.height_hor (mul_pos p0 hs) _))
  have fz : ∀ᵐ t, W.ht (z t) < ∞ := ae_lt_top (measurable_ht_step W z)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (A.height_hor hs _))
  obtain ⟨t, ty, tz, tne⟩ : ∃ t, W.ht (y t) < ∞ ∧ W.ht (z t) < ∞ ∧ y t ≠ z t := by
    by_contra! h
    exact ne (Flag.ext_ae (by filter_upwards [fy, fz] with t a b using h t a b))
  have r : rk (y t) = rk (z t) := by
    obtain ⟨a, b⟩ := (red_eq_iff W ω₀ 0 (y t) (z t)).1 (flag_sub_eq W (agree h₀) t)
    exact a.symm.trans b
  obtain ⟨ω, m, Δ, pos, sep⟩ := exists_separation W (mB g) hg tne r ty.ne tz.ne
  exact ⟨A.Ω, A.fin, A.ne, y t, z t, ω, Δ, pos, ty.ne, tz.ne, flag_sub_eq W (agree m) t, sep⟩

open GaussianFoundations (Lin World Sheaves Places) in
/-- Any `W.In S` over zones with tables, in particular over a `Base`. The auxiliary system has the same objects
and heights and only fewer places. -/
theorem agreeThenSeparate_of_tables {L : Lin} [World L] [Sheaves L] [Places L] {Z : Zones L} (h : HasTables Z)
    {S : Sites Z.D} (I : W.In S) : AgreeThenSeparate W := by
  obtain ⟨Q, q, st⟩ := h.hasStages
  obtain ⟨S', s'⟩ := exists_sites Z.D (P := fun x => Q x ∧ x ∈ S.good)
    ((ae_allPlaces Z.D (P := fun x => Q x ∧ x ∈ S.good)).1 (q.and S.conull))
  let V := ShtukaTheory.Model.world (Z := Z) I.toIn S'
  let K : V.In S' := ShtukaTheory.Model.modelInCategory (Z := Z) I.toIn S'
  have stages : HasStages V := st S' (fun ω m => (s' ω m).1) V K
  let _ : V.HasScaling := stages.hasScaling
  obtain ⟨Ω, _, _, X, Y, ω', Δ, pos, hX, hY, a, b⟩ := agreeThenSeparate_of_scaling V stages.theoremC
  obtain ⟨ω, hω⟩ := I.site_surjective (⟨(K.site ω').x, (s' _ (K.site ω').mem).2⟩ : Site S)
  have meet (D : ℝ) : W.meet ω D X Y = V.meet ω' D X Y := by
    have e₁ := I.len_eval ω D (.inf (.var X) (.var Y))
    have e₂ := K.len_eval ω' D (.inf (.var X) (.var Y))
    rw [hω] at e₁
    exact e₁.trans e₂.symm
  have fwd (D : ℝ) (e : (V.red ω' D).sub X = (V.red ω' D).sub Y) : (W.red ω D).sub X = (W.red ω D).sub Y := by
    obtain ⟨u, v⟩ := (red_eq_iff V ω' D X Y).1 e
    exact (red_eq_iff W ω D X Y).2 ⟨(meet D).trans u, (meet D).trans v⟩
  have back (D : ℝ) (e : (W.red ω D).sub X = (W.red ω D).sub Y) : (V.red ω' D).sub X = (V.red ω' D).sub Y := by
    obtain ⟨u, v⟩ := (red_eq_iff W ω D X Y).1 e
    exact (red_eq_iff V ω' D X Y).2 ⟨(meet D).symm.trans u, (meet D).symm.trans v⟩
  exact ⟨Ω, inferInstance, inferInstance, X, Y, ω, Δ, pos, (I.ht_eq X).trans_ne hX, (I.ht_eq Y).trans_ne hY, fwd 0 a,
    fun e => b (back Δ e)⟩

/-- Every `Base`, every `Sites` over its zones, every `W.In S`. -/
theorem base_agreeThenSeparate (B : AbelianMotives.Base) {S : Sites B.zones.D} (I : W.In S) : AgreeThenSeparate W :=
  agreeThenSeparate_of_tables W B.tied.hasTables I

end ReductionNotes

#print axioms ReductionNotes.exists_live
#print axioms ReductionNotes.agreeThenSeparate_of_scaling
#print axioms ReductionNotes.agreeThenSeparate_of_tables
#print axioms ReductionNotes.base_agreeThenSeparate
