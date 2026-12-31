import Mathlib
import Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Motives.AbelianVarieties.Shtukas.Model.Defs

/- GLN #238, revision 9924a353b78b2920c20fdf585ae0e302d6206451.
   AI-assisted work for itzikgolo. Apache-2.0. No D or scaling in the proof.
   The issue asks whether the zero branch can hold. This file proves the
   alternative in full when there is one nonzero value. Ω is allowed to vary. -/


section
/-!
# Independent products amplify height

Let P r h mean that an object of rank r and finite height h occurs on
some finite nonempty domain. Meet and join of two independent copies
give the same two update laws as intersection and union of independent
events, with height following the derivative of the rank polynomial.
No a priori bounds on r are needed for this argument.
-/
namespace Height238Mini
set_option autoImplicit false

/-- A meet or a join always improves the height by a factor 6/5 outside
[2/5,3/5]. In the middle one first moves the rank out of this interval
without losing height. Each step takes one or two independent products. -/
theorem product_boost {P : ℝ → ℝ → Prop}
    (andRule : ∀ {r h}, P r h → P (r*r) (2*r*h))
    (orRule : ∀ {r h}, P r h → P (2*r-r*r) (2*(1-r)*h))
    {r h : ℝ} (start : P r h) (pos : 0 < h) :
    ∃ r' h', P r' h' ∧ (6/5)*h ≤ h' := by
  rcases le_or_gt r (2/5) with lo | lo
  · exact ⟨_, _, orRule start, mul_le_mul_of_nonneg_right (by linarith) pos.le⟩
  rcases le_or_gt (3/5) r with hi | hi
  · exact ⟨_, _, andRule start, mul_le_mul_of_nonneg_right (by linarith) pos.le⟩
  rcases le_or_gt (1/2) r with above | below
  · have ge : h ≤ 2*r*h := le_mul_of_one_le_left pos.le (by linarith)
    have rk : 6/5 ≤ 2*(1-r*r) := by
      nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ r) hi.le]
    exact ⟨_, _, orRule (andRule start), mul_le_mul rk ge pos.le (by linarith)⟩
  · have ge : h ≤ 2*(1-r)*h := le_mul_of_one_le_left pos.le (by linarith)
    have rk : 6/5 ≤ 2*(2*r-r*r) := by
      nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 1-r) (show 1-r ≤ 3/5 by linarith)]
    exact ⟨_, _, andRule (orRule start), mul_le_mul rk ge pos.le (by linarith)⟩

/-- The rank and height can vary with the cutoff. -/
theorem unbounded_by_products {P : ℝ → ℝ → Prop}
    (andRule : ∀ {r h}, P r h → P (r*r) (2*r*h))
    (orRule : ∀ {r h}, P r h → P (2*r-r*r) (2*(1-r)*h))
    {r h : ℝ} (start : P r h) (pos : 0 < h) (M : ℝ) :
    ∃ r' h', P r' h' ∧ M < h' := by
  have iter (n : ℕ) : ∃ x y, P x y ∧ (6/5)^n*h ≤ y := by
    induction n with
    | zero => exact ⟨_, _, start, by simp⟩
    | succ n ih =>
      obtain ⟨x, y, ready, bound⟩ := ih
      obtain ⟨u, v, done, gain⟩ := product_boost andRule orRule ready
        (lt_of_lt_of_le (by positivity) bound)
      refine ⟨u, v, done, le_trans ?_ gain⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left bound (by norm_num)
  obtain ⟨n, exceeds⟩ := pow_unbounded_of_one_lt (M/h) (show (1 : ℝ) < 6/5 by norm_num)
  obtain ⟨x, y, ready, bound⟩ := iter n
  exact ⟨x, y, ready, lt_of_lt_of_le ((div_lt_iff₀ pos).mp exceeds) bound⟩

#print axioms product_boost
#print axioms unbounded_by_products
end Height238Mini
end


section

/-!
# Prescribing the rank and height simultaneously
The domain can change. Keep the embedding fixed throughout.
-/
namespace Height238Mini
set_option autoImplicit false
set_option maxHeartbeats 1800000

structure SpectrumLaws (P : ℝ → ℝ → Prop) : Prop where
  unitRank : ∀ {r h}, P r h → 0 ≤ r ∧ r ≤ 1
  zero : ∀ q : ℝ, 0 < q → q < 1 → P q 0
  meet : ∀ {r h t k}, P r h → P t k → P (r*t) (t*h+r*k)
  join : ∀ {r h t k}, P r h → P t k → P (r+t-r*t) ((1-t)*h+(1-r)*k)

namespace SpectrumLaws
variable {P : ℝ → ℝ → Prop} (laws : SpectrumLaws P)
include laws

theorem unbounded {r h : ℝ} (a : P r h) (hh : 0 < h) (M : ℝ) :
    ∃ r' h', P r' h' ∧ M < h' := by
  refine unbounded_by_products ?_ ?_ a hh M
  · intro x y u
    convert laws.meet u u using 1
    ring
  · intro x y u
    convert laws.join u u using 1
    <;> ring

/-- A large finite witness is first intersected with a neutral object,
then joined with a second independent neutral object.  The two ranks
are chosen to set both coordinates of the output exactly. -/
theorem prescribe {r h : ℝ} (a : P r h) (hh : 0 < h)
    {q t : ℝ} (hq : 0 < q) (hq' : q < 1) (ht : 0 ≤ t) : P q t := by
  rcases ht.eq_or_lt with e|ht
  · rw [← e]
    exact laws.zero q hq hq'
  obtain ⟨x, H, witness, large⟩ := laws.unbounded a hh (max (t/q) (t/(1-q)))
  obtain ⟨x0, x1⟩ := laws.unitRank witness
  have qa := (max_lt_iff.mp large).1
  have qb := (max_lt_iff.mp large).2
  have H0 := lt_trans (div_pos ht hq) qa
  let u := t / H
  have up : 0 < u := div_pos ht H0
  have uq : u < q := (div_lt_iff₀ H0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hq).mp qa)
  have uq' : u < 1-q :=
    (div_lt_iff₀ H0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hq')).mp qb)
  let b := q - x*u
  have bp : 0 < b := sub_pos.mpr ((mul_le_of_le_one_left up.le x1).trans_lt uq)
  have ub : u < 1-b := by dsimp [b]; linarith [mul_nonneg x0 up.le]
  have bp' : 0 < 1-b := up.trans ub
  let c := u/(1-b)
  have cp : 0 < c := div_pos up bp'
  have cl : c < 1 := (div_lt_one bp').mpr ub
  have cancel : (1-b)*c = u := mul_div_cancel₀ u bp'.ne'
  have ratio : u * H = t := div_mul_cancel₀ t H0.ne'
  have v := laws.join (laws.meet witness (laws.zero c cp cl)) (laws.zero b bp (by linarith))
  have rEq : x*c + b - x*c*b = q := by
    calc
      _ = b + x*((1-b)*c) := by ring
      _ = q := by rw [cancel]; dsimp [b]; ring
  have hEq : (1-b)*(c*H+x*0)+(1-x*c)*0 = t := by
    rw [mul_zero, add_zero, mul_zero, add_zero, ← mul_assoc, cancel, ratio]
  rwa [rEq,hEq] at v

#print axioms unbounded
#print axioms prescribe
end SpectrumLaws
end Height238Mini
end


section

/-! Exact neutral interpolation on the two-element domain.
The construction uses a genuine Gaussian chart of the given system. -/
noncomputable section
open ShtukaTheory
open GaussianFoundations (Lin World Neutral rk)
open MeasureTheory ProbabilityTheory Filter Set
open scoped FiniteCoverTheory.Flags Topology

namespace Height238Mini
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem quantile238 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : ∃ t : ℝ, μ.real (Iio t) = q := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually_le_const h0).exists
  obtain ⟨b, hb, ba⟩ :=
    (((tendsto_cdf_atTop μ).eventually_const_le h1).and (eventually_ge_atTop a)).exists
  have c : ContinuousOn (cdf μ) (Icc a b) := by
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Iic b) μ :=
      (integrable_const (μ := μ) (1 : ℝ)).integrableOn
    have hc := hi.continuousOn_Iic_primitive_Iic.mono (Icc_subset_Iic_self (a := a))
    rw [show (⇑(cdf μ)) = (fun x => μ.real (Iic x)) from funext (cdf_eq_real μ)]
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using hc
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc ba c (show q ∈ Icc (cdf μ a) (cdf μ b) from ⟨ha, hb⟩)
  exact ⟨t, (measureReal_congr Iio_ae_eq_Iic).trans ((cdf_eq_real μ t).symm.trans ht)⟩

/-- A finite domain with only two elements already supplies every strict
intermediate rank, through neutral chart steps. -/
theorem whole_rank238 (T : ShtukaTheory.System) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    ∃ t : ℝ, rk ((T.whole (Fin 2) 1) t) = q := by
  let F := T.whole (Fin 2) 1
  have e : F.law = gaussianReal 0 (Real.log 2).toNNReal := by
    have h := T.displ_zero_chart (isChart_bot (Ω := Fin 2)) (fun _ => (1 : ℝ))
    change F.law = gaussianReal 0 (‖F‖ ^ 2).toNNReal at h
    have hs : ‖F‖ ^ 2 = Real.log 2 := by
      simpa using T.size_whole_sq (Ω := Fin 2) 1
    rw [h, hs]
  have hp : IsProbabilityMeasure F.law := by rw [e]; infer_instance
  have hn : NullSingletonClass F.law := by
    rw [e]
    apply nullSingletonClass_gaussianReal
    exact (Real.toNNReal_pos.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2))).ne'
  obtain ⟨t, ht⟩ := quantile238 F.law (q := 1 - q) (sub_pos.mpr h1) (sub_lt_self 1 h0)
  rw [F.law_Iio, T.total_eq] at ht
  exact ⟨t, show rk (F t) = q by linarith only [ht]⟩

theorem neutral_rank {L : Lin} [World L] {T : ShtukaTheory.System} (J : T.In L)
    {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    ∃ X : T.L (Fin 2), rk X = q ∧ Neutral (J.sub X) := by
  obtain ⟨t, ht⟩ := whole_rank238 T h0 h1
  exact ⟨T.whole (Fin 2) 1 t, ht, GaussianFoundations.Flag.eheight_eq_zero.mp
    (J.clear (fun _ => (1 : ℝ)) t (isChart_bot (Ω := Fin 2)))⟩

#print axioms quantile238
#print axioms whole_rank238
#print axioms neutral_rank
end Height238Mini
end
end


section
/-!
Product rules for actual System.In embeddings.
This file uses only their `prod` and `embed` fields.
The degree identities use the two tensor axioms of a World directly.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open ShtukaTheory
open GaussianFoundations GaussianFoundations.Motives
open GaussianFoundations.TestsBoundedBy (move exists_move)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsProd)
open scoped FiniteCoverTheory.Flags
namespace Height238Mini

variable {L : Lin} [World L] {T : ShtukaTheory.System}
namespace Product

theorem aut (τ : Aut L) {X : L.Sub Unit} (b : Bdl X) :
    Bdl (τ • X) ∧ ht (τ • X) = ht X := by
  have aux (σ : Aut L) {Y : L.Sub Unit} (h : Bdl Y) : Bdl (σ • Y) ∧ ht (σ • Y) ≤ ht Y := by
    have hR : Bdl (Aut.graph σ) := σ.2.1.1
    have hz : ht (Aut.graph σ) = 0 := σ.2.1.2
    have hc : Bdl (Y.comap (Mat.fst (κ := Unit))) := Bdl.comap h
    exact ⟨Bdl.relImage hR h,
      (ht_map_le _ (Bdl.inf hc hR)).trans ((ht_inf_le hc hR).trans
        ((add_le_add (ht_comap_le _ h) hz.le).trans_eq (add_zero _)))⟩
  obtain ⟨b', h⟩ := aux τ b
  exact ⟨b', h.antisymm (by simpa using (aux τ⁻¹ b').2)⟩

theorem shifted (u : Site ↪ Site) {X : L.Sub Unit} (h : Bdl X) :
    On (Set.range u) (move u X) ∧ Bdl (move u X) ∧ ht (move u X) = ht X ∧ rk (move u X) = rk X := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨g, a⟩ := Site.exists_extend c u.injective.injOn
  have he : move u X = perm g X := (exists_move u).choose_spec o a
  refine ⟨?_, ?_, ?_, (move u).rk_eq X⟩ <;> rw [he]
  · exact On.mono (On.image o g) ((Set.image_congr a).subset.trans (Set.image_subset_range ..))
  · exact Invariant.bdl_perm g h
  · exact Invariant.ht_perm g h

theorem meet_height {X Y : L.Sub Unit} (ind : Indep X Y) (a : Bdl X) (b : Bdl Y) :
    ht (X ⊓ Y) = rk Y * ht X + rk X * ht Y := by
  obtain ⟨S, h, k⟩ := ind
  have e := World.deg_tens (fun _ => 0) (fun _ => 0) h k a b
  have r := ht_reindex (Equiv.prodPUnit Unit) (Bdl.tens a b)
  rw [Lin.Sub.tens_unit, Lin.Sub.pow_unit] at r
  rw [r]
  simp only [deg, add_zero, vol_zero, zero_sub] at e
  linarith

theorem join_height {X Y : L.Sub Unit} (ind : Indep X Y) (a : Bdl X) (b : Bdl Y) :
    ht (X ⊔ Y) = (1 - rk Y) * ht X + (1 - rk X) * ht Y := by
  obtain ⟨S, h, k⟩ := ind
  have e := (World.slopes_tens (fun _ => 0) (fun _ => 0) h ((On S).top (ι := Unit)) k
    ((On Sᶜ).top (ι := Unit)) a Bdl.top b Bdl.top le_top le_top).1
  have ri := ht_reindex (Equiv.prodPUnit Unit) (Bdl.tens a b)
  have rl := ht_reindex (Equiv.prodPUnit Unit) (Bdl.tens a (Bdl.top (ι := Unit)))
  have rr := ht_reindex (Equiv.prodPUnit Unit) (Bdl.tens (Bdl.top (ι := Unit)) b)
  have rs := ht_reindex (Equiv.prodPUnit Unit)
    (Bdl.sup (Bdl.tens a (Bdl.top (ι := Unit))) (Bdl.tens (Bdl.top (ι := Unit)) b))
  simp only [Lin.Sub.reindex_sup, Lin.Sub.tens_unit, Lin.Sub.pow_unit, inf_top_eq, top_inf_eq] at ri rl rr rs
  simp only [deg, add_zero, vol_zero, zero_sub] at e
  linarith [meet_height ⟨S, h, k⟩ a b]

end Product

/-- The product implementation may depend on the embedding. The two rank
and height formulas hold in the image of this same fixed embedding. -/
theorem product_rules (J : T.In L) {Ω A : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A]
    {X : T.L Ω} {Y : T.L A} (bX : Bdl (J.sub X)) (bY : Bdl (J.sub Y)) :
    let P := J.sub (T.inl A X ⊓ T.inr Ω Y)
    let Q := J.sub (T.inl A X ⊔ T.inr Ω Y)
    Bdl P ∧ rk P = rk (J.sub X) * rk (J.sub Y) ∧
    ht P = rk (J.sub Y) * ht (J.sub X) + rk (J.sub X) * ht (J.sub Y) ∧
    Bdl Q ∧ rk Q = rk (J.sub X) + rk (J.sub Y) - rk (J.sub X) * rk (J.sub Y) ∧
    ht Q = (1 - rk (J.sub Y)) * ht (J.sub X) + (1 - rk (J.sub X)) * ht (J.sub Y) := by
  obtain ⟨φ, ψ, ⟨τ, u, v, d, f, g⟩, l, r⟩ := J.prod Ω A
  obtain ⟨ou, bu, hu, ru⟩ := Product.shifted u bX
  obtain ⟨ov, bv, hv, rv⟩ := Product.shifted v bY
  have i := On.indep ou ov d
  obtain ⟨bi, hi⟩ := Product.aut τ (Bdl.inf bu bv)
  obtain ⟨bs, hs⟩ := Product.aut τ (Bdl.sup bu bv)
  dsimp only
  rw [(J.embed (Ω × A)).inf, (J.embed (Ω × A)).sup, l X, r Y, f, g,
      ← Aut.smul_inf, ← Aut.smul_sup]
  refine ⟨bi, ?_, ?_, bs, ?_, ?_⟩
  · rw [Aut.rk_smul, i.rk_inf, ru, rv]
  · rw [hi, Product.meet_height i bu bv, ru, rv, hu, hv]
  · rw [Aut.rk_smul, i.rk_sup, ru, rv]
    ring
  · rw [hs, Product.join_height i bu bv, ru, rv, hu, hv]

#print axioms product_rules
#check product_rules
end Height238Mini
end
end


section

/-!
# GLN #238. The finite rank-height spectrum of one fixed embedding

In these statements Ω is allowed to vary over finite nonempty domains.
There is no change to the fixed ambient space or to the embedding.
-/
noncomputable section
open ShtukaTheory Filter
open GaussianFoundations (Lin World rk ht Neutral Bdl)
open GaussianFoundations.Flag (extendedHeight eheight_eq_zero eheight_ne_top
    eht_eq_ofReal_of_finiteHeight)
open scoped ENNReal FiniteCoverTheory.Flags
namespace Height238Mini
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {L : Lin} [World L] {T : ShtukaTheory.System}

def Occurs (J : T.In L) (r h : ℝ) : Prop :=
  ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : T.L Ω,
    Bdl (J.sub X) ∧ rk (J.sub X) = r ∧ ht (J.sub X) = h

theorem occurs_laws (J : T.In L) : SpectrumLaws (Occurs J) where
  unitRank := by
    rintro _ _ ⟨Ω, _, _, X, _, rfl, _⟩
    exact ⟨GaussianFoundations.rk_nonneg _, GaussianFoundations.rk_le_one _⟩
  zero := by
    intro q h0 h1
    obtain ⟨X,r,n⟩ := neutral_rank J h0 h1
    exact ⟨Fin 2, inferInstance, inferInstance, X, n.1, ((J.embed _).rk_eq X).trans r, n.2⟩
  meet := by
    rintro _ _ _ _ ⟨Ω, f, n, X, a, rfl, rfl⟩ ⟨A, g, m, Y, b, rfl, rfl⟩
    obtain ⟨p, pr, ph, _⟩ := product_rules J a b
    exact ⟨Ω × A, inferInstance, inferInstance, T.inl A X ⊓ T.inr Ω Y, p, pr, ph⟩
  join := by
    rintro _ _ _ _ ⟨Ω, f, n, X, a, rfl, rfl⟩ ⟨A, g, m, Y, b, rfl, rfl⟩
    obtain ⟨_, _, _, p, pr, ph⟩ := product_rules J a b
    exact ⟨Ω × A, inferInstance, inferInstance, T.inl A X ⊔ T.inr Ω Y, p, pr, ph⟩

def FullSpectrum (J : T.In L) : Prop :=
  ∀ q t : ℝ, 0 < q → q < 1 → 0 ≤ t → Occurs J q t

theorem of_positive_image (J : T.In L)
    (p : ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : T.L Ω,
      Bdl (J.sub X) ∧ 0 < ht (J.sub X) ∧ ¬ Neutral (J.sub X)) : FullSpectrum J := by
  obtain ⟨Ω, f, n, X, b, pos, _⟩ := p
  have e : Occurs J (rk (J.sub X)) (ht (J.sub X)) := ⟨Ω, f, n, X, b, rfl, rfl⟩
  exact fun _ _ h k l => (occurs_laws J).prescribe e pos h k l

open scoped Topology
def HasNonzero (W : HeightedPlaceSystem) : Prop :=
  ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : W.L Ω, W.ht X ≠ 0

variable {W : HeightedPlaceSystem}
theorem positive_near {Ω : Type} [Finite Ω] [Nonempty Ω]
    (x : W.L Ω) {a : ℝ≥0∞} (ha : a < W.ht x) {U : Set (W.L Ω)} (hu : U ∈ 𝓝 x) :
    ∃ y ∈ U, a < W.ht y ∧ W.ht y ≠ ∞ := by
  have hv : {y : W.L Ω | a < W.ht y} ∈ 𝓝 x := W.height_lowerSemicontinuous Ω x a ha
  obtain ⟨y, hf, hy, hp⟩ := (W.ht_dense Ω).inter_nhds_nonempty (Filter.inter_mem hu hv)
  exact ⟨y, hy, hp, hf⟩

theorem finite_positive (h : HasNonzero W) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ x : W.L Ω, 0 < W.ht x ∧ W.ht x ≠ ∞ := by
  obtain ⟨Ω, f, n, x, hx⟩ := h
  obtain ⟨y, -, hy⟩ := positive_near (W := W) x
    (show 0 < W.ht x from pos_iff_ne_zero.mpr hx) Filter.univ_mem
  exact ⟨Ω, f, n, y, hy⟩

theorem positive_image {L : Lin} [World L]
    (sub : ∀ {Ω : Type}, W.L Ω → L.Sub Unit)
    (he : ∀ {Ω : Type} (x : W.L Ω), W.ht x = extendedHeight (sub x))
    (h : HasNonzero W) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∃ x : W.L Ω, Bdl (sub x) ∧ 0 < ht (sub x) ∧ ¬ Neutral (sub x) := by
  obtain ⟨Ω, f, n, x, hp, hf⟩ := finite_positive h
  rw [he] at hp hf
  have b := eheight_ne_top.mp hf
  refine ⟨Ω, f, n, x, b, ?_, fun hn => hp.ne' (eheight_eq_zero.mpr hn)⟩
  rw [eht_eq_ofReal_of_finiteHeight b] at hp
  exact ENNReal.ofReal_pos.mp hp

variable (I : W.toSystem.In L)
    (he : ∀ {Ω : Type} (X : W.L Ω), W.ht X = extendedHeight (I.sub X))

include he in
theorem spectrum_iff : FullSpectrum I ↔ HasNonzero W := by
  constructor
  · intro h
    obtain ⟨Ω, f, n, X, b, _, e⟩ := h (1/2) 1 (by norm_num) (by norm_num) zero_le_one
    refine ⟨Ω, f, n, X, ?_⟩
    rw [he, eht_eq_ofReal_of_finiteHeight b,e]
    simp
  · intro h
    exact of_positive_image I (positive_image (W := W) (L := L) (fun {_} X => I.sub X) he h)

include he in
theorem spectrum_witness (p : FullSpectrum I) {q t : ℝ} (hq : 0 < q) (hq' : q < 1) (ht : 0 ≤ t) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : W.L Ω, rk X = q ∧ W.ht X = ENNReal.ofReal t := by
  obtain ⟨Ω,f,n,X,b,r,h⟩ := p q t hq hq' ht
  refine ⟨Ω, f, n, X, ((I.embed _).rk_eq X).symm.trans r, ?_⟩
  rw [he, eht_eq_ofReal_of_finiteHeight b,h]


/- The zero branch is restricted to finite nonempty domains, exactly as in #238. -/
include he in
theorem height_dichotomy :
    (∀ {Ω : Type} [Finite Ω] [Nonempty Ω], ∀ X : W.L Ω, W.ht X = 0) ∨
    ∀ q t : ℝ, 0 < q → q < 1 → 0 ≤ t →
      ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : W.L Ω,
        rk X = q ∧ W.ht X = ENNReal.ofReal t := by
  by_cases h : HasNonzero W
  · exact .inr fun _ _ hq hq' ht =>
      spectrum_witness (W := W) I he ((spectrum_iff (W := W) I he).mpr h) hq hq' ht
  · exact .inl fun {Ω} f n X => by
      by_contra z
      exact h ⟨Ω, f, n, X, z⟩

#print axioms occurs_laws
#print axioms of_positive_image
#print axioms spectrum_iff
#print axioms spectrum_witness
#print axioms height_dichotomy
#check height_dichotomy
end Height238Mini
end
end
