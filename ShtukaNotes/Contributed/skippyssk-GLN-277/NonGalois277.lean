/-
Issue 277. All number fields under the standing hypotheses.
GLN 9924a353b78b2920c20fdf585ae0e302d6206451. Lean 4.34.1.
ShtukaNotes by Will McGinnis at 86bc6077a1dda6be37fc473d8fbedb7352ccbbcd.
Uses the square and packing strategy of itzikgolo and Will McGinnis.
Parts adapt GLN Refinement, LucasCongruence, CodeFiniteCover, RankOneShtukas,
Square, Abelian and the last descent in ShtukaNotes.LegsToOne.
See https://github.com/constantterm/gln/issues/277.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GaussianModel.FormsAsCovers.Cover.ClassField.Refinement
import GaussianModel.Foundations.Integers.PrimeIntervals
import GaussianModel.Foundations.Places.Values
import GaussianModel.AllRanks.DegreeOnePrimes.PrimeDivisor
import GaussianModel.AllRanks.DegreeOnePrimes.Mertens
import GaussianModel.AllRanks.AmbientModel.Defs
import GaussianModel.AllRanks.ShtukaField.Cone.GaloisAction
import GaussianModel.AllRanks.ShtukaField.Cone.Cover
import GaussianModel.FormsAsCovers.Cover.ClassField.CodeFiniteCover
import Mathlib.GroupTheory.Index
import GaussianModel.AllRanks.Heights.Limit
import GaussianModel.FormsAsCovers.Cover.ClassField.SplitPrimeDivisor
import GaussianModel.FormsAsCovers.FibrePowers.Cover.Heights
import GaussianModel.AllRanks.Heights.FarHeight.SmallDirections
import GaussianModel.FormsAsCovers.Cover.ClassField.LucasCongruence
import GaussianModel.FormsAsCovers.Cover.ClassField.WeilGroupAction
import GaussianModel.FormsAsCovers.Cover.ClassField.Square
import ShtukaNotes.LegsToOne

/- Multiplicity -/
section
open MeasureTheory Filter Topology Finset
open scoped BigOperators
noncomputable section
namespace Multiplicity
open Classical

variable {I G : Type} [Fintype I]

def count (P : I → Prop) : ℕ := ∑ i, if P i then 1 else 0

lemma cast_count (P : I → Prop) :
    (count P : ℝ) = ∑ i, if P i then (1:ℝ) else 0 := by
  simp [count]

/-- The periods may vary by place. Only their total number of successful labels
    has to be constant off the exceptional set. Losses are already divided by
    the separation threshold. -/
theorem local_count {V : Type} [MeasurableSpace V] {μ : Measure V} [IsProbabilityMeasure μ]
    {r c : ℕ} (w loss : I → V → ℝ) (bad : V → ℝ) (ok : V → I → Prop)
    (wi : ∀ i, Integrable (w i) μ) (li : ∀ i, Integrable (loss i) μ)
    (bi : Integrable bad μ)
    (mass : (∑ i, ∫ v, w i v ∂μ) = (r:ℝ))
    (errors : (∑ i, ∫ v, loss i v ∂μ) + Fintype.card I * (∫ v, bad v ∂μ) < 1)
    (localData : ∀ᵐ v ∂μ, (∀ i, w i v ≤ 1 ∧ 0 ≤ loss i v) ∧ 0 ≤ bad v ∧
        (1 ≤ bad v ∨ (count (ok v) = c ∧ ∀ i, ¬ok v i → w i v ≤ loss i v))) :
    r ≤ c := by
  let W := fun v => ∑ i, w i v
  let E := fun v => ∑ i, loss i v
  have iW : Integrable W μ := integrable_finsetSum _ fun i _ => wi i
  have iE : Integrable E μ := integrable_finsetSum _ fun i _ => li i
  have point : W ≤ᵐ[μ] fun v => (c:ℝ) + E v + (Fintype.card I : ℝ) * bad v := by
    filter_upwards [localData] with v hv
    obtain ⟨bound, b, fail | ⟨same, cert⟩⟩ := hv
    · have h : W v ≤ ∑ _i : I, bad v := sum_le_sum fun i _ => (bound i).1.trans fail
      have e : 0 ≤ E v := sum_nonneg fun i _ => (bound i).2
      simp only [sum_const, card_univ, nsmul_eq_mul] at h
      exact h.trans (le_add_of_nonneg_left (by positivity))
    · have h : W v ≤ ∑ i, ((if ok v i then (1:ℝ) else 0) + loss i v) := by
        refine sum_le_sum fun i _ => ?_
        by_cases a : ok v i
        · rw [ite_eq_left a]; exact (bound i).1.trans (le_add_of_nonneg_right (bound i).2)
        · rw [ite_eq_right a, zero_add]; exact cert i a
      rw [sum_add_distrib, ← cast_count, same] at h
      exact h.trans (le_add_of_nonneg_right (by positivity))
  have z := integral_mono_ae iW (((integrable_const (c:ℝ)).add iE).add
    (bi.const_mul (Fintype.card I:ℝ))) point
  simp only [Pi.add_apply] at z
  rw [integral_add (f := fun v => (c:ℝ) + E v) ((integrable_const (c:ℝ)).add iE) (bi.const_mul (Fintype.card I:ℝ)),
    integral_add (integrable_const (c:ℝ)) iE, integral_const_mul, integral_const] at z
  simp only [W, E, integral_finsetSum _ (fun i _ => wi i),
    integral_finsetSum _ (fun i _ => li i), mass, probReal_univ, one_smul] at z
  by_contra! h
  have hc : (c:ℝ) + 1 ≤ r := by exact_mod_cast h
  linarith

variable [Group G] [Fintype G] [Nonempty I]

/-- Label movement is a transitive right action. A hit implies its label is fixed,
    and shifting the label conjugates the element being tested. -/
structure Test (G I : Type) [Group G] where
  move : I → G → I
  mul : ∀ i g h, move (move i g) h = move i (g*h)
  one : ∀ i, move i 1 = i
  transitive : ∀ i j, ∃ g, move i g = j
  hit : I → G → Prop
  anchored : ∀ i g, hit i g → move i g = i
  cov : ∀ i x g, hit i (x*g*x⁻¹) ↔ hit (move i x) g

namespace Test
variable (T : Test G I)
def score (g : G) := count fun i => T.hit i g
def fixed (g : G) := count fun i => T.move i g = i

omit [Fintype G] [Nonempty I] in
lemma central (x g : G) : T.score (x*g*x⁻¹) = T.score g := by
  let e : I ≃ I := ⟨fun i => T.move i x, fun i => T.move i x⁻¹,
    fun i => by simp [T.mul, T.one], fun i => by simp [T.mul, T.one]⟩
  unfold score count
  simp_rw [T.cov]
  exact Equiv.sum_comp e (fun i => if T.hit i g then (1:ℕ) else 0)

lemma burnside : (∑ g, T.fixed g) = Fintype.card G := by
  let f (i j : I) : ℕ := ∑ g : G, if T.move i g = j then 1 else 0
  have c (i j : I) : f i i = f i j := by
    obtain ⟨x, rfl⟩ := T.transitive i j
    have h (g) : T.move i (g*x) = T.move i x ↔ T.move i g = i := by
      rw [← T.mul]
      exact ⟨fun a => by simpa only [T.mul, mul_inv_cancel, mul_inv_cancel_right, T.one] using (congrArg (fun k => T.move k x⁻¹) a), fun a => by rw [a]⟩
    unfold f
    rw [← Equiv.sum_comp (Equiv.mulRight x) (fun g => if T.move i g = T.move i x then 1 else 0)]
    simp only [Equiv.coe_mulRight, h]
  have a (i : I) : Fintype.card I * f i i = Fintype.card G := by
    calc
      _ = ∑ j : I, f i j := by rw [← card_univ, ← Nat.nsmul_eq_mul, ← sum_const]; exact sum_congr rfl fun j _ => c i j
      _ = _ := by unfold f; rw [sum_comm]; simp
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := I))
  unfold fixed count
  rw [sum_comm, mul_sum]
  exact (sum_congr rfl fun i _ => a i).trans (by simp)

lemma full (lower : Fintype.card G ≤ ∑ g, T.score g) :
    ∀ i g, T.move i g = i → T.hit i g := by
  have le (g : G) (i : I) :
      (if T.hit i g then 1 else 0 : ℕ) ≤ (if T.move i g = i then 1 else 0) := by
    by_cases h : T.hit i g
    · simp [h, T.anchored i g h]
    · simp [h]
  have b (g : G) (_ : g ∈ univ) : T.score g ≤ T.fixed g := sum_le_sum fun i _ => le g i
  have eq := (sum_eq_sum_iff_of_le b).mp
    (le_antisymm (sum_le_sum b) (T.burnside.trans_le lower))
  intro i g h
  have z := (sum_eq_sum_iff_of_le (s := univ) fun j _ => le g j).mp (eq g (mem_univ _)) i (mem_univ _)
  by_contra n
  simp [h, n] at z
end Test


/- Descend the two tests to ONE finite quotient. H need not be normal.
    In the application labels are H right cosets, or the marked diagonal orbit.
    The kernel of q hits every label, hence fixes its position. -/
section
variable {U : Type} [Group U]
omit [Nonempty I] [Fintype G] [Fintype I] in
theorem descend (q : U →* G) (onto : Function.Surjective q)
    (m : I → U → I) (B : I → G → Prop)
    (unit : ∀ i, m i 1 = i) (mul : ∀ i x y, m (m i x) y = m i (x*y))
    (trans : ∀ i j, ∃ x, m i x = j)
    (base : ∀ i, B i 1)
    (anchor : ∀ i x, B i (q x) → m i x = i)
    (compat : ∀ i x y, B i (q (x*y*x⁻¹)) ↔ B (m i x) (q y)) :
    ∃ T : Test G I, T.hit = B ∧ ∀ i x, T.move i (q x) = m i x := by
  let lift := Function.surjInv onto
  have sec : ∀ g, q (lift g) = g := Function.surjInv_eq onto
  have same (i : I) (x y : U) (e : q x = q y) : m i x = m i y := by
    have a : m i (x*y⁻¹) = i := anchor _ _ (by rw [map_mul, map_inv, e, mul_inv_cancel]; exact base i)
    simpa only [mul, inv_mul_cancel_right] using congrArg (fun k => m k y) a
  let M := fun i g => m i (lift g)
  have eq (i x) : M i (q x) = m i x := same i _ _ (sec _)
  refine ⟨⟨M, ?_, ?_, ?_, B, ?_, ?_⟩, rfl, eq⟩
  · intro i g h
    obtain ⟨x,rfl⟩ := onto g
    obtain ⟨y,rfl⟩ := onto h
    rw [eq, eq, ← map_mul, eq, mul]
  · intro i
    rw [← map_one q, eq, unit]
  · intro i j
    obtain ⟨x, e⟩ := trans i j
    exact ⟨q x, (eq i x).trans e⟩
  · intro i g
    obtain ⟨x,rfl⟩ := onto g
    rw [eq]
    exact anchor i x
  · intro i g h
    obtain ⟨x,rfl⟩ := onto g
    obtain ⟨y,rfl⟩ := onto h
    rw [eq, ← map_inv, ← map_mul, ← map_mul, compat]
end

/-- The measured data at one prime. No assumption of independence or a uniform
    distribution on individual conjugacy classes is made. -/
structure Reading (hit : I → G → Prop) (V : Type) [MeasurableSpace V] (r : ℕ) (g : G) where
  μ : Measure V
  prob : IsProbabilityMeasure μ
  w : I → V → ℝ
  loss : I → V → ℝ
  bad : V → ℝ
  wi : ∀ i, Integrable (w i) μ
  li : ∀ i, Integrable (loss i) μ
  bi : Integrable bad μ
  mass : (∑ i, ∫ v, w i v ∂μ) = (r:ℝ)
  errors : (∑ i, ∫ v, loss i v ∂μ) + Fintype.card I * (∫ v, bad v ∂μ) < 1
  data : ∀ᵐ v ∂μ, (∀ i, w i v ≤ 1 ∧ 0 ≤ loss i v) ∧ 0 ≤ bad v ∧
    (1 ≤ bad v ∨ ∃ x : G, ∀ i, ¬hit i (x*g*x⁻¹) → w i v ≤ loss i v)

omit [Fintype G] [Nonempty I] in
theorem Reading.bound {V : Type} [MeasurableSpace V]
    {r : ℕ} {g : G} (T : Test G I) (R : Reading T.hit V r g) : r ≤ T.score g := by
  let := R.prob
  let P (v : V) (x : G) := ∀ i, ¬T.hit i (x*g*x⁻¹) → R.w i v ≤ R.loss i v
  let x (v : V) := if h : ∃ a, P v a then h.choose else 1
  refine local_count R.w R.loss R.bad (fun v i => T.hit i (x v*g*(x v)⁻¹))
    R.wi R.li R.bi R.mass R.errors ?_
  filter_upwards [R.data] with v a
  refine ⟨a.1, a.2.1, a.2.2.imp_right fun ex => ⟨T.central (x v) g, ?_⟩⟩
  change P v (x v)
  have h : ∃ a, P v a := ex
  simpa only [x, dite_eq_left h] using h.choose_spec

/-- If degree-one mass converges to one in unit windows and continuous
    majorants give the Chebotarev upper bound, every fixed label is a hit. -/
theorem recovery {P V : Type} [MeasurableSpace V]
    (T : Test G I) (win : ℝ → Finset P) (wt : P → ℝ) (r : P → ℕ) (fr : P → G)
    (pos : ∀ p, 0 ≤ wt p)
    (readings : ∀ᶠ t in atTop, ∀ p ∈ win t, Nonempty (Reading T.hit V (r p) (fr p)))
    (degree : Tendsto (fun t => ∑ p ∈ win t, wt p * r p) atTop (𝓝 1))
    (cheb : ∀ ε : ℝ, 0 < ε → ∃ (B : ℝ → ℝ) (b : ℝ),
      Tendsto B atTop (𝓝 b) ∧
      (∀ᶠ t in atTop, (∑ p ∈ win t, wt p * T.score (fr p)) ≤ B t) ∧
      Fintype.card G * b ≤ (1+ε) * (∑ g, (T.score g:ℝ))) :
    ∀ i g, T.move i g = i → T.hit i g := by
  apply T.full
  suffices h : (Fintype.card G:ℝ) ≤ ∑ g, (T.score g:ℝ) by exact_mod_cast h
  have h (ε : ℝ) (e : 0 < ε) : (Fintype.card G:ℝ) ≤ (1+ε) * (∑ g, (T.score g:ℝ)) := by
    obtain ⟨B,b,lim,major,avg⟩ := cheb ε e
    have lb : 1 ≤ b := by
      refine le_of_tendsto_of_tendsto degree lim ?_
      filter_upwards [readings, major] with t R up
      exact le_trans (sum_le_sum fun p m =>
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Reading.bound T (R p m).some)) (pos p)) up
    exact (le_mul_of_one_le_right (by positivity) lb).trans avg
  have t : Tendsto (fun ε : ℝ => (1+ε) * (∑ g, (T.score g:ℝ))) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((1+0) * (∑ g, (T.score g:ℝ)))) :=
    (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const _
  simpa using ge_of_tendsto t (eventually_mem_nhdsWithin.mono h)

/- Application to a marked point in a square. The full group U can be infinite.
    I enumerates the diagonal orbit, with the base label o. Only the hit tests on
    the second factor must factor through a common finite quotient q.
    The last implication about the base label is supplied by second-leg markers. -/
omit [Nonempty I] in
theorem square_recovery {U S P V : Type} [Group U] [MeasurableSpace V]
    (pair : U → U → S → S)
    (comp : ∀ x y z w a, pair z w (pair x y a) = pair (x*z) (y*w) a)
    (idp : ∀ a, pair 1 1 a = a)
    (o : I) (A : I → S) (inj : Function.Injective A)
    (m : I → U → I) (diag : ∀ i x, A (m i x) = pair x x (A i))
    (orbit : ∀ i, ∃ x, m o x = i)
    (mark : ∀ x, pair 1 x (A o) = A o → pair x x (A o) = A o)
    (q : U →* G) (onto : Function.Surjective q) (H : I → G → Prop)
    (test : ∀ i x, H i (q x) ↔ pair 1 x (A i) = A i)
    (win : ℝ → Finset P) (wt : P → ℝ) (r : P → ℕ) (fr : P → G)
    (pos : ∀ p, 0 ≤ wt p)
    (readings : ∀ᶠ t in atTop, ∀ p ∈ win t, Nonempty (Reading H V (r p) (fr p)))
    (degree : Tendsto (fun t => ∑ p ∈ win t, wt p * r p) atTop (𝓝 1))
    (cheb : ∀ C : G → ℕ, (∀ x g, C (x*g*x⁻¹) = C g) →
      ∀ ε : ℝ, 0 < ε → ∃ (B : ℝ → ℝ) (b : ℝ), Tendsto B atTop (𝓝 b) ∧
      (∀ᶠ t in atTop, (∑ p ∈ win t, wt p * C (fr p)) ≤ B t) ∧
      Fintype.card G * b ≤ (1+ε) * (∑ g, (C g:ℝ))) :
    ∀ y z, pair y y (A o) = A o → pair z z (A o) = A o → pair y z (A o) = A o := by
  have : Nonempty I := ⟨o⟩
  have one (i) : m i 1 = i := inj ((diag i 1).trans (idp _))
  have mul (i x y) : m (m i x) y = m i (x*y) := by
    apply inj
    rw [diag, diag, diag, comp]
  have tr (i j) : ∃ x, m i x = j := by
    obtain ⟨x,rfl⟩ := orbit i
    obtain ⟨y,rfl⟩ := orbit j
    exact ⟨x⁻¹*y, by rw [mul, mul_inv_cancel_left]⟩
  have unit (i) : H i 1 := by rw [← map_one q, test, idp]
  have compat (i x y) : H i (q (x*y*x⁻¹)) ↔ H (m i x) (q y) := by
    have d : Function.Injective (pair x x) :=
      Function.LeftInverse.injective (g := pair x⁻¹ x⁻¹) (fun a => by simp only [comp, mul_inv_cancel, idp])
    rw [test, test, ← d.eq_iff, comp, diag, comp]
    simp only [mul_one, one_mul, inv_mul_cancel_right]
  have anchor (i x) (h : H i (q x)) : m i x = i := by
    obtain ⟨a,rfl⟩ := orbit i
    have e := mark _ ((test _ _).mp ((compat _ _ _).mpr h))
    have k : m o (a*x*a⁻¹) = o := inj ((diag _ _).trans e)
    simpa only [mul, inv_mul_cancel_right] using congrArg (fun i => m i a) k
  obtain ⟨T,hit,act⟩ := descend q onto m H one mul tr unit anchor compat
  have R := recovery T win wt r fr pos (by rw [hit]; exact readings) degree (cheb _ T.central)
  have second (y) (e : pair y y (A o) = A o) : pair 1 y (A o) = A o := by
    rw [← test, ← hit]
    apply R
    rw [act]
    exact inj ((diag o y).trans e)
  intro y z a b
  have u := congrArg (pair 1 y⁻¹) (second y a)
  simp only [comp, one_mul, mul_inv_cancel, idp] at u
  have v := congrArg (pair y y) u.symm
  simp only [comp, one_mul, inv_mul_cancel, a] at v
  have w := congrArg (pair 1 z) v
  simpa only [comp, mul_one, one_mul, second z b] using w

end Multiplicity

#print axioms Multiplicity.descend
#print axioms Multiplicity.local_count
#print axioms Multiplicity.Test.central
#print axioms Multiplicity.Test.burnside
#print axioms Multiplicity.Reading.bound
#print axioms Multiplicity.recovery
#print axioms Multiplicity.square_recovery
end
end

/- TwistedClusters -/
section
/- Adapted from constantterm/gln, ClassField.Refinement at 9924a353, for a variable embedding. -/
noncomputable section
namespace Grand.Far
open GaussianFoundations GaussianFoundations.Galois RankTwoForms.Planes Filter Topology Grand Grand.𝔸 Matrix Finset Maass NumberField
open GaussianFoundations.Motives (Qbar)
variable {n : ℕ} [HasField n]
abbrev dir277 (ιF : Fld n →+* Qbar) (α : Fin n → 𝓞 (Fld n)) : Fin n → Qbar :=
  fun i => ιF (α i)
theorem site277 (ιF : Fld n →+* Qbar) (g : GL (Fin n) 𝔸) (α : Fin n → 𝓞 (Fld n)) (t) : FarPoint.site ⟨g, dir277 ιF α⟩ t = ιF (∑ i, t i * (α i : Fld n)) := by simp [FarPoint.site, dir277]

theorem FCyclic.site_eq277 {𝔭 q M} {α α' : Fin n → 𝓞 (Fld n)} (c : FCyclic 𝔭 q M α α') (ιF : Fld n →+* Qbar) (g g' : GL (Fin n) 𝔸) (t) :
    FarPoint.site ⟨g', dir277 ιF α'⟩ (M.map (↑) *ᵥ t) = q * FarPoint.site ⟨g, dir277 ιF α⟩ t := by
  have (j : Fin n) : ∑ i, dir277 ιF α' i * M i j = q * dir277 ιF α j := by simpa [vecMul, dotProduct, dir277] using congr(ιF (algebraMap _ _ ($c.vecMul_eq j)))
  simp only [FarPoint.site, mul_sum, mul_left_comm (q : Qbar), ← this, mulVec, dotProduct, Rat.cast_sum, sum_mul]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp; ring)

end Grand.Far
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois RankTwoForms.Planes Filter Topology Grand Grand.𝔸 Matrix Grand.Far Finset Maass NumberField
open Grand.Growth (Shaped shape)
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n N : ℕ} [HasField n] {I : Type} [Finite I] {w ε : ℝ}

theorem clusters277 (ιF : Fld n →+* Qbar) (l : I → Cond n) (z : 0 < w) (pos : 0 < ε) {β : Fin n → 𝓞 (Fld n)} (free : Function.Injective fun t : Fin n → ℚ => ∑ i, t i * (β i : Fld n)) :
    ∀ᶠ N in divisible, ∃ H : ℝ, ∀ᶠ X in atTop, ∀ g, Shaped X g → ∀ {𝔭 q M g' α'}, Refines N M g g' → FCyclic 𝔭 q M (N • β) α' → ¬(𝔭.p : ℕ) ∣ N →
    ∀ {Q Q' : Width τ} [Q.Linear] [Q'.Linear] (F : Frame W Q) (F' : Frame W Q'), 0 < Q.scale → Q'.scale = q * Q.scale → ∃ K K' : I → L.Sub Unit,
      Akin ε K (fun i => FarPoint.frame ⟨g, dir277 ιF (N • β)⟩ F.toActs w (l i)) ∧ Alike K' (fun i => FarPoint.frame ⟨g', dir277 ιF α'⟩ F'.toActs w (l i)) ∧
      (∀ i, Bdl (K i) ∧ ht (K i) ≤ Q.scale * H) ∧
      ∀ {V θ}, PosDiv V → 0 ≤ θ → V ≤ (θ * Q.scale * Real.log 𝔭.p) • 𝔭.div W (ιF) → ∀ i, distAt V (K' i) (K i) ≤ 2 * θ + ε := by
  obtain ⟨U, nhd, one⟩ := eventually_cluster (L := L) (τ := τ) l z pos
  have k : IsCompact (⋃ i, tsupport (l i).1) := isCompact_iUnion fun i => (l i).1.hasCompactSupport
  have supp {i u} (h : (l i).1 u ≠ 0) : u ∈ ⋃ i, tsupport (l i).1 := Set.mem_iUnion_of_mem i (subset_tsupport _ h)
  obtain ⟨N₀, z₀, den⟩ := (divisible_ne_zero.and (eventually_subset_lattice (k.image continuous_finite))).exists
  obtain ⟨N₁, z₁, lev⟩ := (divisible_ne_zero.and (eventually_lattice_subset
    (Continuous.tendsto' (f := 𝔸.vec (0 : Euc (Fin n))) (continuous_vec continuous_const continuous_id) 0 0 vec_zero nhd))).exists
  obtain ⟨R, sites⟩ := exists_vectors k z₀
  obtain ⟨m, mass⟩ := Finite.exists_le fun i => ε + (∫ u, max ((l i).1 u) 0) / w
  obtain ⟨B, B0, bound⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all (p := fun i B => ∀ u, (l i).1 u ≤ B) |>.2 fun i =>
    have ⟨B, h⟩ := (l i).1.continuous.bddAbove_range_of_hasCompactSupport (l i).1.hasCompactSupport
    (eventually_ge_atTop B).mono fun _ le u => (h ⟨u, rfl⟩).trans le)).exists
  obtain ⟨C, C1, small⟩ := exists_small_at (Fld n)
  filter_upwards [divisible_dvd (mul_ne_zero z₁ z₀), divisible_ne_zero] with N dvd nz
  have whole (t : Fin n → ℚ) (m : ratToFinite t ∈ lattice _ (N₀ : ℚ)⁻¹) : ∃ c : 𝓞 (Fld n), c = ∑ i, t i * ((N • β) i : Fld n) := by
    obtain ⟨t, rfl⟩ := ratToFinite_mem_lattice_inv_iff_exists.1 m
    obtain ⟨j, rfl⟩ := dvd_of_mul_left_dvd dvd
    exact ⟨∑ i, t i * j * β i, by simp; congr! 1; field_simp⟩
  replace free : Function.Injective fun t : Fin n → ℚ => ∑ i, t i * ((N • β) i : Fld n) := fun s t e => free (by simpa [mul_left_comm _ (N : Fld n), ← mul_sum, nz] using e)
  generalize N • β = α at whole free
  choose! num whole using whole
  have two {x : ℝ} (h : 0 ≤ x) : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
  have A0 : 0 ≤ (∑ i, |R| * house (α i : Fld n)) ^ fdeg n := pow_nonneg (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (house_nonneg _)) _
  have A1 := two A0
  refine ⟨C * (m * (B / w + Real.log (2 + (∑ i, |R| * house (α i : Fld n)) ^ fdeg n))), (Growth.eventually_shaped one).mono
    fun X one g sh 𝔭 q M g' α' r c co Q Q' _ _ F F' scale scale' => ?_⟩
  specialize one g sh
  replace co : ¬(𝔭.p : ℕ) ∣ N₀ := fun h => co ((h.mul_left _).trans dvd)
  obtain ⟨f, int, dot, inj, onto⟩ := c.exists_clusters co
  choose b near dot using dot
  choose s int' sites using fun a => sites sh r (f a)
  choose! sec sec₁ sec₂ using onto
  obtain ⟨S, s₀, s₁, s₂⟩ : ∃ S : Finset (Fin n → ℚ), (∀ t ∈ S, ratToFinite t ∈ lattice _ (N₀ : ℚ)⁻¹) ∧ (∀ a i t, (l i).1 (address g t + address g' (f a)) ≠ 0 → t ∈ S) ∧
      ∀ i t', (l i).1 (address g' t') ≠ 0 → ∃ t ∈ S, ∃ a, f a + M.map (↑) *ᵥ t = t' := by
    classical
    obtain ⟨S, h⟩ := (eventually_all.2 fun i => (eventually_ge_atTop ((vectors g' (l i).1).image sec)).and
      (eventually_all.2 fun a => eventually_ge_atTop (vectors g ((l i).1.shift (address g' (f a)))))).exists
    refine ⟨{t ∈ S | ratToFinite t ∈ lattice _ (N₀ : ℚ)⁻¹}, by simp, fun a i t e => ?_, fun i t e => ?_⟩ <;> have := den _ ⟨_, supp e, rfl⟩
    · rw [map_add, finite_address_eq, finite_address_eq, add_mem_cancel_right ((integralGL_mem_iff r.2).2 (int a)), integralGL_mem_iff r.1] at this
      exact mem_filter.2 ⟨(h i).2 a (mem_vectors.2 e), this⟩
    · rw [finite_address_eq, integralGL_mem_iff r.2] at this
      exact ⟨_, mem_filter.2 ⟨(h i).1 (mem_image_of_mem _ (mem_vectors.2 e)), sec₁ t this⟩, sec₂ t this⟩
  replace one (a : Fin q) := one (address g' (f a)) S (fun t => address g' (f a + M.map (↑) *ᵥ t)) (s₁ a) fun t m =>
    let ⟨y, h, e⟩ := (r.mono dvd).address_eq (s₀ t m); ⟨_, lev y (by simpa [z₀] using h), by rw [map_add, e]; abel⟩
  obtain ⟨u, P, bij, neutral, off, cong⟩ := F.clusters_near (ιF) F' c.power (fun a => sub_mem (near a) (site_mem_ring α co (int' a))) scale scale'
  obtain ⟨u₀, bij₀, on, keeps, small⟩ := small F (ιF) 𝔭 (one_le_pow₀ (n := n) sh.one_le)
  let y (a : Fin q) (t) : Qbar := FarPoint.site ⟨g, dir277 ιF α⟩ t + FarPoint.site ⟨g, dir277 ιF α⟩ (s a)
  let φ (i a t) := (l i).1 (address g' (f a + M.map (↑) *ᵥ t)) / (w * density g)
  have o (a i) : P.Off (F.model ((l i).2 / w) S (y a) (φ i a)) := off.off_compl F.on_model
  refine ⟨fun i => u₀.image (P.mix fun a => F.model ((l i).2 / w) S (y a) (φ i a)), _,
    (Alike.image bij₀ _).trans_akin ⟨.mix_left P o fun a => ((one a).2 _ _ _).le, .mix_right P o fun a => ((one a).2 _ _ _).ge⟩,
    (Alike.image bij₀ _).trans (.image bij _), fun i => ?_, fun {V θ} v t d i => (keeps v d _ _).trans ?_⟩
  · have mem (a) {t} (m : t ∈ S) := whole (t + s a) (by rw [map_add]; exact add_mem (s₀ t m) (int' a))
    have low (a) := small ((l i).2 / w) S (num <| · + s a) (fun t => max (φ i a t) 0)
      (fun t m t' m' e => add_right_cancel (free ((mem a m).symm.trans ((congrArg _ e).trans (mem a m'))))) fun _ _ => le_max_right ..
    have eq (a) : F.model ((l i).2 / w) S (fun t => ιF (num (t + s a))) (fun t => max (φ i a t) 0) = F.model ((l i).2 / w) S (y a) (φ i a) :=
      (F.model_max ..).trans (F.model_congr (fun t m => by rw [mem a m, ← site277 ιF g, FarPoint.site_add]) fun _ _ => rfl)
    simp only [eq] at low ⊢
    rw [image_mix P (off.off_compl on) (o · i)]
    refine ⟨neutral.bdl_mixture (low · |>.1), (neutral.ht_mix (low · |>.1) fun _ => off.off_compl (Class.relImage _ on F.on_model)).trans_le (P.mean_le fun a _ => (low a).2.trans ?_)⟩
    grw [mul_left_comm, ← mul_assoc C, ← mass i, ← sub_le_iff_le_add.1 (le_of_abs_le ((one a).1 i)), sum_mul]; gcongr _ * ∑ t ∈ S, ?_ with t m
    by_cases e : (l i).1 (address g' (f a + M.map (↑) *ᵥ t)) = 0
    · simp only [φ, e]; simp
    have ⟨_, _, _⟩ := And.intro sh.pos (And.intro (density_pos g) (house_nonneg (num (t + s a) : Fld n)))
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (Real.log_le_log (by positivity) (add_le_add le_rfl ?_))) le_sup_right
    · grw [max_le (c := B / (w * density g)) (by unfold φ; grw [bound]) (by positivity), sh.le_density]; exact le_of_eq (by field_simp)
    · rw [mem a m]; exact house_site_le α sh.one_le (sites a t (supp e))
  have fib (a) : {z ∈ (univ : Finset (Fin q)) ×ˢ S | z.1 = a} = S.map (.sectR a _) := by ext ⟨a', t⟩; simp [and_comm, eq_comm]
  have := (cong v t d ((l i).2 / w) (univ ×ˢ S) Prod.fst (fun z => y z.1 z.2) (fun z => φ i z.1 z.2) fun z m => ?_) ((∫ u, max ((l i).1 u) 0) / w)
  · simp only [fib, Acts.model_finsetMap, sum_map] at this
    refine le_trans (le_of_eq ?_) (this.trans (add_le_add le_rfl (expect_le ⟨⟨0, c.pos⟩, mem_univ _⟩ fun a _ => (one a).1 i)))
    refine congrArg (fun X => distAt V (u.image X) _) ?_
    have i' : Set.InjOn (fun z : Fin q × (Fin n → ℚ) => f z.1 + M.map (↑) *ᵥ z.2) ((univ : Finset (Fin q)) ×ˢ S : Finset _) :=
      fun z m z' m' => inj (s₀ z.2 (by simpa using m)) (s₀ z'.2 (by simpa using m'))
    refine (FarPoint.frame_eq ⟨g', dir277 ιF α'⟩ F'.toActs fun t h => ?_).trans ((F'.model_image i').trans ?_)
    · obtain ⟨t, m, a, e⟩ := s₂ i t h; exact mem_image.2 ⟨(a, t), by simpa, e⟩
    refine Acts.model_congr _ (fun z _ => ?_) fun z _ => by simp only [φ, r.density_eq, c.det_eq]; ring
    rw [FarPoint.site_add, c.site_eq277 ιF g, site277 ιF g', dot]
    simp only [y, site277 ιF, map_add, map_mul, map_sub, map_natCast]; ring
  simp only [y, site277 ιF, ← map_add]
  exact FPrime.powers v.nonneg d (add_mem (site_mem_ring α co (s₀ _ (mem_product.1 m).2)) (site_mem_ring α co (int' _)))

end FormsAsCovers.Cover.ClassField
#print axioms FormsAsCovers.Cover.ClassField.clusters277
end
end

/- Loss277 -/
section
noncomputable section
namespace Return277
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places
open MeasureTheory Filter Topology Finset
open scoped ENNReal

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι]
    {V : L.Div} {D : PrimeDivisors L Nat.Primes} {p : Nat.Primes}

def ratio (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (V : L.Div) (v : L.Place) : ℝ :=
  order V v / order (D.div p) v

lemma ratioNN (v : L.Place) : 0 ≤ ratio D p V v :=
  div_nonneg (order_nonneg _ _) (order_nonneg _ _)

lemma ratio_le (z : 0 ≤ V) (b : V ≤ D.div p) :
    ∀ᵐ v ∂placesOver D p, ratio D p V v ≤ 1 := by
  filter_upwards [ae_order_pos D p, (placesOver_ac D p).ae_le (order_inf z (D.div_nonneg p))] with v pos h
  rw [inf_eq_left.mpr b] at h
  exact (div_le_one pos).mpr (min_eq_left_iff.mp h.symm)

lemma ratio_int (z : 0 ≤ V) (b : V ≤ D.div p) :
    Integrable (ratio D p V) (placesOver D p) :=
  .of_bound ((measurable_order V).div (measurable_order (D.div p))).aestronglyMeasurable 1
    ((ratio_le z b).mono fun v h => by rwa [Real.norm_eq_abs, abs_of_nonneg (ratioNN _)])

lemma ratio_mul (z : 0 ≤ V) (b : V ≤ D.div p) (f : L.Place → ℝ) :
    (∫ v, ratio D p V v * f v ∂placesOver D p) = ∫ v, order V v * f v := by
  rw [integral_placesOver]
  refine integral_congr_ae ?_
  filter_upwards [order_inf z (D.div_nonneg p)] with v h
  rw [inf_eq_left.mpr b] at h
  unfold ratio
  by_cases hv : order (D.div p) v = 0
  · have hz := le_antisymm ((min_eq_left_iff.mp h.symm).trans_eq hv) (order_nonneg _ _)
    simp [hv,hz]
  · rw [← mul_assoc, mul_div_cancel₀ _ hv]

lemma ratio_mass (z : 0 ≤ V) (b : V ≤ D.div p) :
    (∫ v, ratio D p V v ∂placesOver D p) = ddeg V := by
  simpa [integral_order z] using ratio_mul z b (fun _ => 1)

def error (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (V : L.Div)
    (X Y : L.Sub ι) (η : ℝ) (v : L.Place) :=
  ratio D p V v * dist (val v X) (val v Y) / η

lemma error_int (z : 0 ≤ V) (b : V ≤ D.div p) (X Y : L.Sub ι) (η : ℝ) :
    Integrable (error D p V X Y η) (placesOver D p) := by
  refine Integrable.div_const ?_ η
  have h : Measurable (ratio D p V) := (measurable_order V).div (measurable_order (D.div p))
  refine Integrable.mono' (integrable_dist_val X Y _) (h.mul (continuous_dist_val X Y).measurable).aestronglyMeasurable ?_
  filter_upwards [ratio_le z b] with v l
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ratioNN _) dist_nonneg)]
  exact mul_le_of_le_one_left dist_nonneg l

lemma error_bound (z : 0 ≤ V) (b : V ≤ D.div p) (X Y : L.Sub ι)
    {η t ε : ℝ} (hη : 0 < η) (ht : 0 < t)
    (bound : ddeg (t • V) * distAt (t • V) X Y ≤ ddeg (t • V) * ε) :
    (∫ v, error D p V X Y η v ∂placesOver D p) ≤ ddeg V * ε / η := by
  unfold error
  rw [integral_div, ratio_mul z b]
  apply div_le_div_of_nonneg_right _ hη.le
  have h := (Places.integral_dist_le (fun i => mul_nonneg ht.le (z i)) X Y).trans bound
  have eq : (∫ v, order (t • V) v * dist (val v X) (val v Y)) =
      t * ∫ v, order V v * dist (val v X) (val v Y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [order_smul z ht.le] with v e
    rw [e, mul_assoc]
  rw [eq, map_smul, smul_eq_mul, mul_assoc t (ddeg V)] at h
  exact le_of_mul_le_mul_left h ht

end Return277
#print axioms Return277.ratio_mass
#print axioms Return277.error_bound
end
end

/- PrimeMass277 -/
section
noncomputable section
namespace Return277
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places
open Grand Maass MeasureTheory Filter Topology Finset
open GaussianFoundations.Motives (Qbar)
open scoped ENNReal
open Classical

variable {F : Type} [Field F] [NumberField F]
    {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L]
    {ι : Type} [Finite ι]

variable (F) in
def above1 (p : Nat.Primes) : Finset (FPrime F) :=
  {q ∈ FPrime.upTo F (p : ℕ) | q.p = p}

@[simp] theorem mem_above1 {q : FPrime F} {p} : q ∈ above1 F p ↔ q.p = p := by
  simp only [above1, mem_filter, FPrime.mem_upTo]
  exact and_iff_right_of_imp (fun h => by rw [h])

variable (F) in
theorem windows1 :
    Tendsto (fun s => ∑ p ∈ primesIn 1 s, Real.log p / p * (above1 F p).card)
      atTop (𝓝 1) := by
  refine (FPrime.tendsto_sum F (θ := 1) zero_le_one).congr fun s => ?_
  have h : ∀ q ∈ FPrime.window F 1 s, q.p ∈ primesIn 1 s :=
    fun q m => mem_primesIn.mpr (FPrime.mem_window.mp m)
  refine (sum_fiberwise_of_maps_to' h (fun p : Nat.Primes => Real.log p / p)).symm.trans ?_
  refine sum_congr rfl fun p m => ?_
  have e : {q ∈ FPrime.window F 1 s | q.p = p} = above1 F p := by
    ext q
    simp only [mem_filter, mem_above1, FPrime.mem_window]
    exact and_iff_right_of_imp (fun a => a.symm ▸ mem_primesIn.mp m)
  rw [e, sum_const, nsmul_eq_mul, mul_comm]

omit [Sheaves L] [Places L] in
lemma sumBound {α : Type} {s : Finset α} {V : α → L.Div} {D : L.Div}
    (dz : 0 ≤ D) (z : ∀ a, 0 ≤ V a) (b : ∀ a ∈ s, V a ≤ D)
    (h : ∀ ⦃a b⦄, a ≠ b → V a ⊓ V b = 0) :
    (∑ a ∈ s, V a) ≤ D := by
  intro i
  let ev : L.Div →+ ℝ := ⟨⟨fun A => A.1 i, rfl⟩, fun _ _ => rfl⟩
  change ev (∑ a ∈ s, V a) ≤ D.1 i
  rw [map_sum]
  by_cases ex : ∃ a ∈ s, 0 < ev (V a)
  · obtain ⟨a,m,p⟩ := ex
    rw [sum_eq_single_of_mem a m]
    · exact b a m i
    intro u _ ne
    have e : min (ev (V u)) (ev (V a)) = 0 := congrArg ev (h ne)
    exact le_antisymm (le_of_not_gt fun k => (lt_irrefl (0:ℝ)) ((lt_min k p).trans_eq e)) (z u i)
  · exact (sum_nonpos fun a m => le_of_not_gt fun p => ex ⟨a,m,p⟩).trans (dz i)

variable (W : AllFields τ L) (j : F →+* Qbar) (p : Nat.Primes)

def part1 : L.Div := ∑ q ∈ above1 F p, q.div W j

lemma part1_nn : 0 ≤ part1 W j p := sum_nonneg fun q _ => q.div_nonneg W j

lemma part1_le : part1 W j p ≤ W.splitting.div p := by
  refine sumBound (W.splitting.div_nonneg p) (fun q => q.div_nonneg W j)
    (fun q m => ?_) (fun _ _ ne => FPrime.div_inf W j ne)
  rw [← mem_above1.mp m]
  exact q.div_le _ _

lemma part1_mass :
    ddeg (part1 W j p) = (above1 F p).card * (Module.finrank ℚ F : ℝ)⁻¹ := by
  simp [part1, map_sum]

lemma part1_le_one : ddeg (part1 W j p) ≤ 1 := by
  have h := divisor_degree_nonneg (sub_nonneg.mpr (part1_le W j p))
  rw [map_sub, W.splitting.divisorDegree_div] at h
  exact sub_nonneg.mp h

lemma local_error (X Y : L.Sub ι) {η t ε : ℝ} (hη : 0 < η) (ht : 0 < t)
    (bound : ∀ q : FPrime F, q.p = p → distAt (t • q.div W j) X Y ≤ ε) :
    (∫ v, error (primeDivisorsOfAllFields W) p (part1 W j p) X Y η v
      ∂placesOver (primeDivisorsOfAllFields W) p) ≤ ddeg (part1 W j p) * ε / η := by
  refine error_bound (part1_nn W j p) (part1_le W j p) X Y hη ht ?_
  have z (q : FPrime F) : 0 ≤ t • q.div W j := smul_div_nonneg ht.le (q.div_nonneg W j)
  unfold part1
  rw [smul_sum, mul_distAt_sum X Y (fun q _ => z q) (fun a _ b _ n => ?_), map_sum, sum_mul]
  · exact sum_le_sum fun q m => mul_le_mul_of_nonneg_left (bound q (mem_above1.mp m))
      (divisor_degree_nonneg (z q))
  · beta_reduce; rw [Probe.smul_inf ht.le, FPrime.div_inf W j n, smul_zero]

end Return277
#print axioms Return277.windows1
#print axioms Return277.part1_mass
#print axioms Return277.local_error
end
end

/- Reading277 -/
section
noncomputable section
namespace Return277
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places
open Grand Maass MeasureTheory Filter Topology Finset
open GaussianFoundations.Motives (Qbar)
open scoped ENNReal
open Classical

variable {F : Type} [Field F] [NumberField F]
    {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L]
    {ι : Type} [Finite ι] {I G : Type} [Fintype I] [Group G]

def allowance (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ)⁻¹ / 4

lemma allowance_pos : 0 < allowance F := by
  unfold allowance
  have := Module.finrank_pos (R := ℚ) (M := F)
  positivity

theorem measured (W : AllFields τ L) (j : I → F →+* Qbar)
    (card : Fintype.card I = Module.finrank ℚ F)
    (H : I → G → Prop) (p : Nat.Primes) (g : G)
    (X Y : I → L.Sub ι) (η : ℝ) (hη : 0 < η)
    (est : ∀ i, ∃ t : ℝ, 0 < t ∧ ∀ q : FPrime F, q.p = p →
      distAt (t • q.div W (j i)) (X i) (Y i) ≤ η * allowance F)
    (E : Set L.Place)
    (small : (placesOver (primeDivisorsOfAllFields W) p).real E ≤ allowance F)
    (period : ∀ v ∉ E, ∃ x : G, ∀ i, ¬H i (x*g*x⁻¹) →
      η ≤ dist (val v (X i)) (val v (Y i))) :
    Nonempty (Multiplicity.Reading H L.Place (above1 F p).card g) := by
  let D := primeDivisorsOfAllFields W
  let μ := placesOver D p
  let S := toMeasurable μ E
  let w := fun i => ratio D p (part1 W (j i) p)
  let loss := fun i => error D p (part1 W (j i) p) (X i) (Y i) η
  let bad := S.indicator (fun _ => (1:ℝ))
  have s : MeasurableSet S := measurableSet_toMeasurable _ _
  have dpos : 0 < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have d : (Fintype.card I:ℝ) * allowance F = 1/4 := by
    rw [card, allowance, ← mul_div_assoc, mul_inv_cancel₀ dpos.ne']
  have bi : Integrable bad μ := (integrable_const _).indicator s
  have be : (∫ v, bad v ∂μ) ≤ allowance F := by
    unfold bad
    rw [integral_indicator s, setIntegral_const, smul_eq_mul, mul_one]
    change (μ (toMeasurable μ E)).toReal ≤ _
    rw [measure_toMeasurable]
    exact small
  have b i : part1 W (j i) p ≤ D.div p := part1_le W (j i) p
  have z i := part1_nn W (j i) p
  have integral (i) : (∫ v, loss i v ∂μ) ≤ allowance F := by
    obtain ⟨t,ht,a⟩ := est i
    refine (local_error W (j i) p _ _ hη ht a).trans ((div_le_iff₀ hη).mpr ?_)
    rw [mul_comm (allowance F)]
    exact mul_le_of_le_one_left (mul_nonneg hη.le allowance_pos.le) (part1_le_one W _ p)
  refine ⟨⟨μ, inferInstance, w, loss, bad, fun i => ratio_int (z i) (b i),
    fun i => error_int (z i) (b i) _ _ _, bi, ?_, ?_, ?_⟩⟩
  · have mass (i) : (∫ v, w i v ∂μ) = (above1 F p).card * (Module.finrank ℚ F:ℝ)⁻¹ :=
      (ratio_mass (z i) (b i)).trans (part1_mass _ _ _)
    rw [sum_congr rfl (fun i _ => mass i), sum_const, card_univ, nsmul_eq_mul, card,
      mul_left_comm, mul_inv_cancel₀ dpos.ne', mul_one]
  · have l := sum_le_sum (s := univ) (fun i _ => integral i)
    rw [sum_const, card_univ, nsmul_eq_mul, d] at l
    have r := mul_le_mul_of_nonneg_left be (Nat.cast_nonneg (Fintype.card I))
    rw [d] at r
    linarith
  · have all : ∀ᵐ v ∂μ, ∀ i, w i v ≤ 1 := ae_all_iff.mpr fun i => ratio_le (z i) (b i)
    filter_upwards [all] with v hv
    refine ⟨fun i => ⟨hv i, div_nonneg (mul_nonneg (ratioNN _) dist_nonneg) hη.le⟩, ?_, ?_⟩
    · simp [bad, Set.indicator, apply_ite]
    by_cases h : v ∈ S
    · left; simp [bad,h]
    right
    obtain ⟨x,hx⟩ := period v (fun e => h (subset_toMeasurable μ E e))
    exact ⟨x, fun i n => (le_div_iff₀ hη).mpr
      (mul_le_mul_of_nonneg_left (hx i n) (ratioNN _))⟩

end Return277
#print axioms Return277.measured
end
end

/- MoveSites -/
section
noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology 𝔸 Far Finset NumberField
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields (layer)

abbrev raw277 {m : ℕ} [HasField m] (j : Fld m →+* Qbar) (g : GL (Fin m) 𝔸)
    (v : Fin m → Fld m) : FarPoint m := ⟨g, fun i => j (v i)⟩

variable {L : Lin} [World L] [Arith L] {m : ℕ} [HasField m] {ι : Type} [Finite ι]
variable (L m) in
structure Change277 (σ : ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι) where
  j : Fld m →+* Qbar
  counts (g : GL (Fin m) 𝔸) (v : Fin m → Fld m) :
    SameCounts (constants L).incl ((raw277 (embeddingInAlgebraicClosure₂ m) g v).model (matrices L))
      (constants L).incl ((raw277 j g v).model (matrices L))
  gap {κ : Type} [Finite κ] {Z : L.Sub κ} (z : legField L m Z)
    (g : GL (Fin m) 𝔸) (v : Fin m → Fld m) (e : FarFormula L m κ) (ξ : ℝ) :
    e.gap (constants L).incl (((raw277 j g v).model (matrices L)).scale ξ) (frob L ξ (σ Z)) =
      e.gap (constants L).incl ((raw277 (embeddingInAlgebraicClosure₂ m) g v).model (matrices L)) Z

theorem layerChange277 {k : ℕ} (i : Fld m →+* layer k)
    (comp : (algebraMap (layer k) Qbar).comp i = embeddingInAlgebraicClosure₂ m)
    (f : Gal(layer k/ℚ)) (σ : ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι)
    (conj : ∀ {κ : Type} [Finite κ] {Z : L.Sub κ}, Conjugates.field L k Z → σ Z = Conjugates.conj L f Z) :
    Nonempty (Change277 L m @σ) := by
  let j := (algebraMap (layer k) Qbar).comp (f.toAlgHom.toRingHom.comp i)
  let α (v : Fin m → Fld m) (a : Fin m) := i (v a)
  have old (g v) : Conjugates.point g (α v) = raw277 (embeddingInAlgebraicClosure₂ m) g v := by
    rw [← comp]; rfl
  have new (g v) : Conjugates.point g (f • α v) = raw277 j g v := rfl
  refine ⟨j, fun g v => ?_, fun {_ _ Z} z g v e ξ => ?_⟩
  · rw [← old, ← new]
    exact Conjugates.sameCounts (matrices L) g (α v) f
  · have mem : Conjugates.field L k Z := by
      change coverField L (embeddingInAlgebraicClosure₂ m) Z at z
      rw [← comp] at z
      exact FarPoint.invariants_le_coverField _ (fun a => ⟨i (Module.finBasis ℚ (Fld m) a), rfl⟩) z
    rw [← old, ← new, conj mem, FarPoint.gap_frob_of_invariant (Conjugates.conj_mem f mem)]
    exact Conjugates.gap_conj g (α v) f mem e

end Grand
#print axioms Grand.layerChange277
end
end

/- Cheb277 -/
section
noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations Grand Filter Topology MeasureTheory Finset
open GaussianFoundations.Integers (primesIn)

variable {Z : GaussianFoundations.Flow} [Fintype Z.ker]

theorem majorant277 {Fr : ℕ → Z} (pos : ∀ p, Z.pos (Fr p) = Real.log p)
    {p₀ : ℕ} (euler : Zeros.EulerProducts p₀ Fr)
    (C : Z.ker → ℕ) (central : ∀ x g, C (x*g*x⁻¹) = C g)
    (ε : ℝ) (e : 0 < ε) :
    ∃ (B : ℝ → ℝ) (b : ℝ), Tendsto B atTop (𝓝 b) ∧
      (∀ᶠ t in atTop, (∑ p ∈ primesIn 1 t, Real.log p / p * C (phase Z (Fr p))) ≤ B t) ∧
      Fintype.card Z.ker * b ≤ (1+ε) * (∑ g, (C g:ℝ)) := by
  let χ : ContDiffBump (1/2 : ℝ) := ⟨1/2, (1+ε)/2, by norm_num, by linarith⟩
  let g (a : Z.ker) : ℝ := C a
  have cyc (x y : Z.ker) : g (x*y) = g (y*x) := by
    simpa [g,mul_assoc] using congrArg (Nat.cast : ℕ → ℝ) (central x (y*x))
  have mass : ∫ t, χ t ≤ 1+ε := (χ.integral_le_measure_closedBall volume).trans_eq
    ((Real.volume_real_closedBall χ.rOut_pos.le).trans (by dsimp [χ]; ring))
  have lim := euler.chebotarev (fun z => χ (Z.pos z) * g (phase Z z))
    ((χ.continuous.comp Z.continuous_pos).mul (continuous_phase g))
    (compact_pos χ.hasCompactSupport).mul_right fun x y => by
      simp only [Z.pos_mul, map_mul, add_comm (Z.pos x), cyc (phase Z x)]
  refine ⟨_,_,lim, Eventually.of_forall fun s => ?_, ?_⟩
  · have z (p : Nat.Primes) (u) : 0 ≤ Real.log p / p * (χ (Z.pos u) * g (phase Z u)) :=
      mul_nonneg (Integers.weight_pos p).le (mul_nonneg χ.nonneg (Nat.cast_nonneg _))
    refine le_trans ?_ (Summable.sum_le_tsum (primesIn 1 s) (fun p _ => z p _)
      (summable_of_hasFiniteSupport (eventually_cofinite.1 ((Integers.tendsto_log_prime.eventually_ge_atTop
        (s + (1+ε)/2 + 1/2)).mono fun p le => ?_))))
    · refine sum_le_sum fun p m => ?_
      have ⟨a,b⟩ := Integers.mem_primesIn.1 m
      rw [χ.one_of_mem_closedBall (by simp [pos, χ, Real.dist_eq, abs_le]; constructor <;> linarith),
        map_mul, show phase Z (Z.real (-s)) = 1 from Subtype.ext (by simp [← Z.real_add]), mul_one, one_mul]
    · beta_reduce
      rw [χ.zero_of_le_dist (by simp [pos, χ, Real.dist_eq, le_abs]; left; linarith)]
      simp
  · rw [integral_phase χ.continuous χ.hasCompactSupport]
    exact mul_le_mul_of_nonneg_right mass (sum_nonneg fun _ _ => Nat.cast_nonneg _)

end FormsAsCovers.Cover.ClassField
#print axioms FormsAsCovers.Cover.ClassField.majorant277
end
end

/- Period277 -/
section
noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Grand Filter Topology MeasureTheory Finset
open GaussianFoundations.Integers (primesIn likely placesOver)
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Places Return277

variable {L : Lin} [World L] [Arith L] {ι : Type} [Finite ι]
    {F : Type} [Field F] [NumberField F] {I : Type} [Fintype I]
    {Z : GaussianFoundations.Flow} [Fintype Z.ker]

def Compare277 (j : F →+* Qbar) (A : ℝ → L.Sub ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p : Nat.Primes in cofinite, ∃ t : ℝ, 0 < t ∧
    ∀ q : FPrime F, q.p = p →
      distAt (t • q.div (matrices L) j) (A 0) (A (-Real.log p)) ≤ ε

theorem readings277 (P : Integers.Cover (thetaCode L) Z)
    (j : I → F →+* Qbar) (card : Fintype.card I = Module.finrank ℚ F)
    (A : I → ℝ → L.Sub ι) (m : ∀ i, P.field (A i 0))
    (flow : ∀ i t, P.act (Z.real t) (A i 0) = A i t)
    (comp : ∀ i, Compare277 (j i) (A i))
    (Fr : ℕ → Z) (pos : ∀ p, Z.pos (Fr p) = Real.log p)
    (per : ∀ᶠ x in likely (thetaCode L).primes, ∃ u ∈ P.act.periods x.2, IsConj (Fr x.1) u) :
    ∀ᶠ s in atTop, ∀ p ∈ primesIn 1 s,
      Nonempty (Multiplicity.Reading (fun i (g : Z.ker) => P.act g (A i 0) = A i 0)
        L.Place (above1 F p).card (phase Z (Fr p))) := by
  have sep : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i (g : Z.ker), P.act g (A i 0) ≠ A i 0 →
      η + η ≤ dist (A i 0) (P.act g (A i 0)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun g => ?_
    by_cases eq : P.act g (A i 0) = A i 0
    · exact Eventually.of_forall fun _ ne => False.elim (ne eq)
    have d := half_pos (dist_pos.2 (Ne.symm eq))
    filter_upwards [eventually_lt_nhds d |>.filter_mono nhdsWithin_le_nhds] with η h _
    linarith
  obtain ⟨η, sp, hη⟩ := (sep.and self_mem_nhdsWithin).exists
  change 0 < η at hη
  have good : ∀ᶠ x in likely (thetaCode L).primes, ∃ a : Z.ker, ∀ i,
      P.act (a * phase Z (Fr x.1) * a⁻¹ : Z.ker) (A i 0) ≠ A i 0 →
      η ≤ dist (val x.2 (A i 0)) (val x.2 (A i (-Real.log x.1))) := by
    filter_upwards [per, eventually_all.2 fun i => P.dist_period (m i) hη] with x hx step
    obtain ⟨u, hu, c⟩ := hx
    obtain ⟨w,rfl⟩ := isConj_iff.mp c
    refine ⟨phase Z w, fun i ne => ?_⟩
    let u := w * Fr x.1 * w⁻¹
    have bad : P.act (phase Z u) (A i 0) ≠ A i 0 := by simpa [u] using ne
    have t := step i u hu _ (Z.pos_phase u)
    have up : Z.pos u = Real.log x.1 := by simp [u,pos]
    rw [flow,up] at t
    have h := sp i (phase Z u) bad
    change η + η ≤ dist _ (P.act (Z.real (-Z.pos u) * u) _) at h
    rw [up] at h
    exact (lt_of_add_lt_add_right (h.trans_lt t)).le
  have small := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (Integers.likely_iff.mp good)
  rw [ENNReal.toReal_zero,Arith.primes_eq] at small
  apply Integers.eventually_primesIn _ 1
  filter_upwards [small.eventually_le_const (allowance_pos (F := F)),
    eventually_all.2 (fun i => comp i (η * allowance F) (mul_pos hη allowance_pos))] with p hp est
  refine measured (matrices L) j card _ p _ (fun i => A i 0) (fun i => A i (-Real.log p))
    η hη est _ hp ?_
  exact fun v h => not_not.mp h

end FormsAsCovers.Cover.ClassField
#print axioms FormsAsCovers.Cover.ClassField.readings277
end
end

/- Labels277 -/
section
noncomputable section
namespace Multiplicity
open Classical

variable {U S : Type} [Group U]
    (pair : U → U → S → S)
    (comp : ∀ x y z w a, pair z w (pair x y a) = pair (x*z) (y*w) a)
    (idp : ∀ a, pair 1 1 a = a)
    (H : Subgroup U) (a : S)
    (left : ∀ x ∈ H, pair x x a = a)
    (right : ∀ y z, pair y z a = a → z ∈ H)

include comp idp left right in
theorem labels277 :
    ∃ (o : U ⧸ H) (r : U ⧸ H → U) (A : U ⧸ H → S) (m : U ⧸ H → U → U ⧸ H),
      A o = a ∧ (∀ i, A i = pair (r i) (r i) a) ∧ Function.Injective A ∧
      (∀ i x, A (m i x) = pair x x (A i)) ∧ (∀ i, ∃ x, m o x = i) ∧
      (∀ x, pair 1 x (A o) = A o → pair x x (A o) = A o) := by
  let r (i : U ⧸ H) := i.out⁻¹
  let A (i) := pair (r i) (r i) a
  let m (i : U ⧸ H) (x : U) : U ⧸ H := ↑(x⁻¹ * i.out)
  let o : U ⧸ H := ↑(1 : U)
  have eq (u v : U) : pair u u a = pair v v a ↔ (↑u⁻¹ : U ⧸ H) = ↑v⁻¹ := by
    rw [QuotientGroup.eq, inv_inv]
    constructor
    · intro e
      apply right (u*v⁻¹)
      rw [← comp, e, comp, mul_inv_cancel, idp]
    · intro h
      have t := congrArg (pair v v) (left _ h)
      simpa only [comp, mul_assoc, inv_mul_cancel, mul_one] using t
  have rep (i : U ⧸ H) : (↑(r i)⁻¹ : U ⧸ H) = i := by
    rw [show (r i)⁻¹ = i.out from inv_inv _]
    exact QuotientGroup.out_eq' _
  have e : A o = a := by
    unfold A
    exact ((eq _ 1).mpr (by rw [rep, inv_one])).trans (idp _)
  have inj : Function.Injective A := fun i j h => (rep i).symm.trans (((eq _ _).mp h).trans (rep j))
  have diag (i x) : A (m i x) = pair x x (A i) := by
    unfold A
    rw [comp]
    apply (eq _ _).mpr
    rw [rep, mul_inv_rev, show (r i)⁻¹ = i.out from inv_inv _]
  refine ⟨o,r,A,m,e,fun _ => rfl,inj,diag,fun i => ⟨r i, inj ?_⟩, ?_⟩
  · rw [diag,e]
  · rw [e]
    exact fun x h => left x (right _ _ h)

end Multiplicity
#print axioms Multiplicity.labels277
end
end

/- Recover277 -/
section
noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Grand Filter Topology MeasureTheory Finset
open GaussianFoundations.Integers (primesIn)
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Places Return277

variable {L : Lin} [World L] [Arith L] {ι : Type} [Finite ι]
    {F : Type} [Field F] [NumberField F] {I : Type} [Fintype I]
    {Z : GaussianFoundations.Flow} {S : Type}

theorem joint277 {A : I → ℝ → L.Sub ι} {P : Set Nat.Primes}
    (weight : HasPositivePrimeWeight P)
    (pre : ∀ i, Precode (matrices L) P (A i)) (u : ∀ i, UniformContinuous (A i)) :
    ∃ (Y : GaussianFoundations.Flow) (N : Integers.Cover (thetaCode L) Y), Finite Y.ker ∧
      (∀ i, N.field (A i 0)) ∧ ∀ i t, N.act (Y.real t) (A i 0) = A i t := by
  have uniform : UniformContinuous (fun t => Lin.Sub.pi (fun i => A i t)) := by
    refine Metric.uniformContinuous_iff.mpr fun ε he => ?_
    obtain ⟨c,hc,lt⟩ := exists_pos_mul_lt he (Fintype.card I)
    have all : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i (s t : ℝ), dist s t < δ → dist (A i s) (A i t) < c := by
      refine eventually_all.2 fun i => ?_
      obtain ⟨d,hd,w⟩ := Metric.uniformContinuous_iff.mp (u i) c hc
      filter_upwards [(eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds] with δ h s t a
      exact w (a.trans h)
    obtain ⟨δ,k,p⟩ := (all.and self_mem_nhdsWithin).exists
    refine ⟨δ,p,fun {s t} h => ?_⟩
    rw [GaussianFoundations.dist_pi]
    refine (sum_le_sum (s := univ) fun i _ => (k i s t h).le).trans_lt ?_
    simpa using lt
  obtain ⟨Y,N,fin,m,f⟩ := exists_finite (Precode.pi pre) weight uniform
  have b i : N.field (A i 0) := by
    simpa using Class.map _ (f := .pull (fun a : ι => (i,a))) m
  refine ⟨Y,N,fin,b,fun i t => ?_⟩
  have e := f t
  rw [PHom.map_pi _ b] at e
  exact Lin.Sub.pi_inj.mp e i

theorem recover277
    (N : Integers.Cover (thetaCode L) Z) (all : intClosure L ≤ N.field)
    (pair : Z.ker → Z.ker → S → S)
    (comp : ∀ x y z w a, pair z w (pair x y a) = pair (x*z) (y*w) a)
    (idp : ∀ a, pair 1 1 a = a)
    (H : Subgroup Z.ker) (a : S)
    (left : ∀ x ∈ H, pair x x a = a)
    (right : ∀ y z, pair y z a = a → z ∈ H)
    (card : H.index = Module.finrank ℚ F)
    (J : S → L.Sub ι) (inj : Function.Injective J)
    (equiv : ∀ (x : Z.ker) b, N.act x (J b) = J (pair 1 x b))
    (curves : ∀ x, ∃ (j : F →+* Qbar) (A : ℝ → L.Sub ι), A 0 = J (pair x x a) ∧
      UniformContinuous A ∧ Precode (matrices L) {p | SplitsIn F p} A ∧ Compare277 j A) :
    ∀ y ∈ H, ∀ z ∈ H, pair y z a = a := by
  classical
  have pos : 0 < H.index := card.symm ▸ Module.finrank_pos
  have : Finite (Z.ker ⧸ H) := Nat.finite_of_card_ne_zero pos.ne'
  letI := Fintype.ofFinite (Z.ker ⧸ H)
  have num : Fintype.card (Z.ker ⧸ H) = Module.finrank ℚ F :=
    (Nat.card_eq_fintype_card.symm).trans card
  obtain ⟨o,r,b,m,eq,rep,binj,diag,orbit,mark⟩ := Multiplicity.labels277 pair comp idp H a left right
  choose j A e u pre c using (fun i => curves (r i))
  obtain ⟨Y,P,fin,mem,flow⟩ := joint277 (A := A) (hasPositivePrimeWeight_splitsIn F) pre u
  letI := Fintype.ofFinite Y.ker
  obtain ⟨q, -, onto, res⟩ := P.galExt.exists_onto N.galExt (.refl _) (by simp)
    (by simpa using (exists_act_frob P 0).1.trans all)
  obtain ⟨p₀, Fr, fpos, period, euler⟩ := Integers.HasFrobenius.out P
    (Integers.lie_iff.2 ⟨{1}, by simp, fun S s => S.eq_bot_iff_forall.2 s⟩)
  have tests (i) (x : Z.ker) : P.act (q x) (A i 0) = A i 0 ↔ pair 1 x (b i) = b i := by
    have xr : N.act x (A i 0) = P.act (q x) (A i 0) := res x (mem i)
    rw [← xr, e, ← rep, equiv, inj.eq_iff]
  have recov := Multiplicity.square_recovery (V := L.Place) pair comp idp o b binj m diag orbit mark
    q onto (fun i (g : Y.ker) => P.act g (A i 0) = A i 0) tests
    (primesIn 1) (fun p => Real.log p / p) (fun p => (above1 F p).card)
    (fun p => phase Y (Fr p)) (fun p => (Integers.weight_pos p).le)
    (readings277 P j num A mem flow c Fr fpos period) (windows1 F) (majorant277 fpos euler)
  rw [eq] at recov
  exact fun y hy z hz => recov y z (left _ hy) (left _ hz)

end FormsAsCovers.Cover.ClassField
#print axioms FormsAsCovers.Cover.ClassField.recover277
end
end

/- Transport277 -/
section
noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology Powers Real
open GaussianFoundations.Motives (Qbar)
open Powers.Cover (ConstantUltralimit constantModelUltralimit stay)

variable {L M : Lin} [World L] [Arith L] [World M] {ι : Type} [Finite ι]
  {F : Type} [Field F] [NumberField F]

variable (L) in
abbrev power277 (j : F →+* Qbar) (p : FPrime F) (r : ℝ) : L.Div :=
  (r * log (p.p : ℕ)) • p.div (matrices L) j

theorem posDiv_power277 (j : F →+* Qbar) (p : FPrime F)
    {r} (pr : 0 < r) : PosDiv (power277 L j p r) :=
  Height.posDiv_ideal _ _ _ (mul_pos pr (Real.log_pos (mod_cast p.p.2.one_lt)))

theorem transport277 (ψ : Ext (ConstantUltralimit L) M) (j : F →+* Qbar)
    (V : ℝ → ℝ → L.Sub ι) (A : ℝ → (ConstantUltralimit L).Sub ι)
    (back : ∀ ξ, (constantModelUltralimit L).To (fun i => V (-i) (i + ξ)) (A ξ))
    (size : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ s in atTop, ∀ ξ, HasSize (V ξ s) (C * exp (ξ + s)) ε)
    (localEst : ∀ ε > 0, ∃ c > 0, ∀ᶠ q : ℝ × FPrime F in atTop ×ˢ cofinite, ∀ ξ,
        distAt (power277 L j q.2 (c * exp (ξ + q.1))) (V ξ q.1) (V ξ (q.1 + log (q.2.p : ℕ))) ≤ ε) :
    let W := (matrices L).map (ψ.comp (stay L))
    Precode W {p | SplitsIn F p} (fun ξ => ψ (A ξ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ p : Nat.Primes in cofinite, ∃ t : ℝ, 0 < t ∧
        ∀ q : FPrime F, q.p = p → distAt (t • q.div W j) (ψ (A 0)) (ψ (A (-log p))) ≤ ε := by
  let W := (matrices L).map (ψ.comp (stay L))
  have far (ξ : ℝ) : Tendsto (fun i : ℕ => i + ξ) (hyperfilter ℕ) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
  have all (ε : ℝ) (pos : 0 < ε) : ∃ c > 0, ∀ ξ, ∀ᶠ p : Nat.Primes in cofinite, ∀ f,
      distAt ((c * exp ξ * (log (p : ℕ) / (p : ℕ))) • FPrime.div ⟨p,f⟩ W j)
        (ψ (A ξ)) (ψ (A (ξ - log (p : ℕ)))) ≤ ε := by
    obtain ⟨c,c0,cong⟩ := localEst ε pos
    obtain ⟨P, late, Q, large, cong⟩ := eventually_prod_iff.1 cong
    refine ⟨c,c0,fun ξ => ?_⟩
    filter_upwards [FPrime.eventually_over large] with p large f
    have r0 : 0 < c * exp ξ * (log (p : ℕ) / (p : ℕ)) := mul_pos (by positivity) (Integers.weight_pos p)
    have d := Height.posDiv_ideal (matrices L) j (FPrime.place ⟨p,f⟩) r0
    change distAt (_ • ψ.div ((stay L).div _)) _ _ ≤ _
    rw [← map_smul, ← map_smul, ψ.distAt_eq]
    refine le_of_tendsto ((back _).tendsto_distAt (back _) (((stay L).divisorDegree_div _).trans_ne d.pos.ne'))
      (((far (ξ - log (p : ℕ))).eventually late).mono fun i late => ?_)
    rw [show (constantModelUltralimit L).term i ((stay L).div _) = _ from (constantModelUltralimit L).exists_ext.choose_spec.2.1 ..]
    refine le_of_eq_of_le ?_ ((distAt_comm (posDiv_power277 j _ (by positivity)) ..).trans_le (cong late (large f) (-i)))
    simp only [power277, neg_add_cancel_left, add_assoc, sub_add_cancel, exp_sub, exp_log (Integers.prime_pos p)]
    congr 2; ring
  refine ⟨⟨fun ε pos => (size ε pos).imp fun C size ξ => ?_, fun ε pos => ?_⟩, fun ε pos => ?_⟩
  · obtain ⟨B, b, low, near⟩ := ModelUltralimit.hasSize_of_eventually (s := C * exp ξ) (δ := ε) (back ξ)
      (((far ξ).eventually size).mono fun i h => by simpa using h (-i))
    exact ⟨ψ B, ψ.bdl_iff.2 b, by rwa [Emb.dist_eq], by rwa [ψ.ht_eq b]⟩
  · obtain ⟨c,c0,step⟩ := all ε pos
    refine ⟨c,c0,fun ξ => mostPrimes_le ?_⟩
    filter_upwards [step ξ, eventually_distAt_le (ι := ι) W j] with p bound sum split
    exact sum split (mul_pos (by positivity) (Integers.weight_pos p)) bound
  · obtain ⟨c,c0,step⟩ := all ε pos
    filter_upwards [step 0] with p bound
    refine ⟨_,mul_pos (mul_pos c0 (exp_pos 0)) (Integers.weight_pos p), ?_⟩
    rintro ⟨q,f⟩ (rfl : q = p)
    simpa only [zero_sub] using bound f

end FormsAsCovers.Cover.ClassField
#print axioms FormsAsCovers.Cover.ClassField.transport277
end
end

/- Changed277 -/
section
noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points Real Finset
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Graph (base)
open scoped NumberField

variable {L : Lin} [World L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {ε δ : ℝ}


open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields (layer)

variable [Arith L]

theorem degree_power277 (j : Fld (base n) →+* Qbar) (p : FPrime (Fld (base n))) (r) :
    ddeg (power277 L j p r) = r * log (p.p : ℕ) / fdeg (base n) := by
  simp [power277, div_eq_mul_inv]

variable (n) in
theorem direction277 : ∃ β : Fin (base n) → 𝓞 (Fld (base n)), (∃ a : Fld (base n), a ≠ 0 ∧ ∀ i, (β i : Fld (base n)) = a * unitDir (base n) i) ∧ intDir β ∈ linearAt 1 ∧ Function.Injective fun t : Fin (base n) → ℚ => ∑ i, t i * (β i : Fld (base n)) := by
  obtain ⟨e, sum, -⟩ := exists_coord (m := base n) rfl
  obtain ⟨d, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 (Fld (base n)))) (unitDir (base n))
  choose β h using h
  replace h (i) : (β i : Fld (base n)) = d.1 * unitDir (base n) i := h i
  refine ⟨β, ⟨d.1, by simp, h⟩, ?_, fun s t same => e.injective ?_⟩
  · convert (linearAt 1).smul_mem (embeddingInAlgebraicClosure₂ (base n) d.1) (mem_linearAt_one.2 ((isLinDir_linDir (base n) (1 : Fin _ → Fld (base n))).map (Algebra.ofId _ _))) using 1
    ext i; simp [h, intDir, unitDir, algebraMap_eq_fieldEmb]
  · simpa [sum, h, mul_left_comm _ (d.1 : Fld (base n)), ← mul_sum] using same

theorem bounded277 (j : Fld (base n) →+* Qbar) (P : Layout Pos (Cond (base n))) (d : 0 < δ) : ∃ H, ∃ h > 0, ∀ᶠ q : ℝ × FPrime (Fld (base n)) in atTop ×ˢ cofinite,
    ∃ (g : GL (Fin (base n)) 𝔸) (α : Fin (base n) → 𝓞 (Fld (base n))),
      (⟨g,intDir α⟩ : FarPoint _).IsLinear ∧ intDir α ≠ 0 ∧ (density g).log = q.1 + log (q.2.p : ℕ) ∧
      ∀ ξ, CongruentToBoundedModel P δ (H * exp (ξ + q.1)) (power277 L j q.2 (h * exp (ξ + q.1))) (((raw277 j (std n q.1) (unitDir (base n))).model (matrices L)).scale ξ) (((raw277 j g (fun a => α a)).model (matrices L)).scale ξ) := by
  obtain ⟨β, ⟨a₀, a₀ne, βeq⟩, lin, free⟩ := direction277 n
  obtain ⟨N, nz, all⟩ := (divisible_ne_zero.and (eventually_all.2 fun a => clusters277 (matrices L) j P.label (P.kind a).2 (half_pos d) free)).exists
  choose C all using all
  obtain ⟨H, high⟩ := Finite.exists_le fun a => P.kind a * C a
  obtain ⟨h, thin, (h0 : 0 < h)⟩ := (((eventually_all.2 fun a => eventually_le_nhds (mul_pos (div_pos d four_pos) (P.kind a).2)).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := .Ioi 0))).exists
  replace lin : intDir (N • β) ∈ linearAt 1 := by convert nsmul_mem lin N using 1; ext; simp [intDir]
  have ne : N • β ≠ 0 := smul_ne_zero nz fun z => zero_ne_one (congrFun (free (a₁ := 0) (a₂ := 1) (by simp [z])) 0)
  have dir {α : Fin (base n) → 𝓞 (Fld (base n))} (z : α ≠ 0) : intDir α ≠ 0 := fun e => z (funext fun i => by simpa [intDir] using congrFun e i)
  have shaped {X : ℝ} (o : 1 ≤ X) : Growth.Shaped X (shrink (base n) X) := Growth.shaped_shrink o (by positivity) le_rfl (le_mul_of_one_le_left (by positivity) one_le_two)
  refine ⟨H, h, h0, ?_⟩
  filter_upwards [((tendsto_side (n := n)).eventually ((eventually_ge_atTop 1).and (eventually_all.2 all))).prod_mk
    ((FPrime.tendsto_p.eventually_gt_atTop N).and ((shaped le_rfl).eventually_refines nz ((linearAt_of_mem (shrink_mem 1)).ge lin) ne))]
  rintro ⟨s, 𝔭⟩ ⟨⟨one, all⟩, large, M, g, α, r, c, mem, sh⟩
  have dens : density (std n s * g) = (𝔭.p : ℕ) * exp s := (refines_shrink r _).density_eq.trans (congrArg₂ _ (congrArg _ c.1) (density_std s))
  have p0 := Integers.prime_pos 𝔭.p
  refine ⟨std n s * g, α, FarPoint.IsLinear.mul_left (x := ⟨g, _⟩) ⟨(sh _ (by positivity) (rpow_inv_natCast_pow (by positivity) (NeZero.ne _))).stable, mem⟩
    (shrink_mem _), dir fun z => by simpa [z] using c.2.2, by rw [dens, log_mul p0.ne' (exp_ne_zero _), log_exp, add_comm], fun ξ a => ?_⟩
  have w0 := (P.kind a).2
  have scale := (levels (matrices L)).scale_width (l := exp ξ * (P.kind a * density (std n s))) (by rw [density_std]; positivity)
  obtain ⟨K, K', akin, alike, low, near⟩ := all a (std n s) (shaped one) (g' := std n s * g) (refines_shrink r _) ⟨⟨1, (pow_one _).symm⟩, c.1, c.2.1, c.2.2⟩
    (Nat.not_dvd_of_pos_of_lt nz.bot_lt large) ((levels (matrices L)).frame (exp ξ * (P.kind a * density (std n s))))
    ((levels (matrices L)).frame (exp ξ * (P.kind a * density (std n s * g)))) (by rw [scale, density_std]; positivity)
    (by rw [scale, dens, (levels _).scale_width (by positivity), density_std]; ring)
  rw [scale, density_std] at low near
  have ratio : dir277 j (N • β) = (j (N * a₀)) • (raw277 j (std n s) (unitDir (base n))).α := by
    ext b
    simp [dir277, raw277, βeq, mul_assoc]
  have al : Alike ((raw277 j (std n s) (unitDir (base n))).model (matrices L) (.exp ξ * P.kind a))
      (FarPoint.model (matrices L) ⟨std n s,dir277 j (N • β)⟩ (.exp ξ * P.kind a)) := by
    rw [ratio]
    exact (raw277 j (std n s) (unitDir (base n))).alike_smul (l := id) _ (by simp [nz, a₀ne]) (by simp) (by simp) (by simp)
  have same := (al.comp (exp ξ • P.label ·)).symm
  rw [← FarPoint.model_scale (matrices L) ⟨std n s, _⟩] at akin
  refine ⟨K, K', (akin.trans_alike same).mono (half_le_self d.le), by simpa only [FarPoint.model_scale, raw277, dir277] using alike, fun i => ⟨.of_height_le₂ (low i).1 ((low i).2.trans ?_),
    (near (θ := δ / 4) (posDiv_power277 j _ (by positivity)) (by positivity) (smul_le_smul_of_nonneg_right ?_ (𝔭.div_nonneg _ _)) i).trans (by linarith)⟩⟩
  · grw [← high a, exp_add]; exact le_of_eq (by ring)
  · grw [thin a, exp_add]; exact le_of_eq (by ring)


open Shtuka (Kbar)
open GaussianFoundations.Galois
variable (x : (absolute L).Z.ker)
abbrev apply277 (Z : L.Sub ι) : L.Sub ι := (absolute L).N.act x Z

variable (n) in
theorem move277 : Nonempty (Change277 L (base n) (fun {_ _} Z => apply277 x Z)) := by
  obtain ⟨k,i,eq⟩ := (RankTwoForms.Planes.Adm.eventually_layer (embeddingInAlgebraicClosure₂ (base n))).exists
  obtain ⟨f, conj⟩ := (Conjugates.galExt L k).conjugate (.refl _)
    (((absolute L).N.act x).restrict ((coverField_le_closure L _).trans (absolute L).eq.ge))
    fun _ _ _ => (absolute L).N.galExt.fixes x
  exact layerChange277 i eq f⁻¹ (fun {_ _} Z => apply277 x Z) (fun {_ _ _} m => conj m)

variable {σ : ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι}
variable (T : Change277 L (base n) @σ)

include T in
theorem size277 (X : (RankOneShtuka L n).Sub ι) (pos : 0 < ε) : ∃ C, ∀ᶠ s in atTop, ∀ ξ,
    HasSize (frob L ξ (σ (value X s))) (C * exp (ξ + s)) ε := by
  obtain ⟨e, gap⟩ := Sht.exists_gap_lt X (half_pos pos)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos pos) (6 * e.weight)
  obtain ⟨H, h, -, all⟩ := bounded277 (L := L) (n := n) T.j e.toLayout d
  refine ⟨Fintype.card e.Slots * H, ?_⟩
  filter_upwards [all.curry, (tendsto_gap X e).eventually_lt_const gap] with s all gap ξ
  obtain ⟨𝔭, g, α, -, -, -, c⟩ := all.exists
  refine ((c ξ).hasSize d.le _).mono (mul_assoc ..).ge ?_
  rw [T.gap (legField_value X s)]
  change e.gap (constants L).incl (model L n (std n s)) (value X s) + _ ≤ _
  linarith

theorem congruent277 {X : (RankOneShtuka L n).Sub ι} (fix : radial L n X)
    (pos : 0 < ε) : ∃ h > 0, ∀ᶠ q : ℝ × FPrime (Fld (base n)) in atTop ×ˢ cofinite, ∀ ξ,
    distAt (power277 L T.j q.2 (h * exp (ξ + q.1))) (frob L ξ (σ (value X q.1)))
      (frob L ξ (σ (value X (q.1 + log (q.2.p : ℕ))))) ≤ ε := by
  obtain ⟨e, gap⟩ := Sht.exists_gap_lt X (div_pos pos three_pos)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (div_pos pos three_pos) (7 * Fintype.card e.Slots + 7 * e.weight + e.kernel.weight + 4)
  obtain ⟨H, h, h0, all⟩ := bounded277 (L := L) (n := n) T.j e.toLayout d
  have later : Tendsto (fun q : ℝ × FPrime (Fld (base n)) => q.1 + log (q.2.p : ℕ)) (atTop ×ˢ cofinite) atTop := tendsto_fst.atTop_add_atTop (FPrime.tendsto_log.comp tendsto_snd)
  have count (t : FarTest L (base n)) : ∀ᶠ q : ℝ × FPrime (Fld (base n)) in atTop ×ˢ cofinite, ∀ x : FarPoint (base n), x.IsLinear → x.α ≠ 0 →
      (density x.g).log = q.1 + log (q.2.p : ℕ) → ∀ ξ, t.value (constants L).incl ((model L n (std n q.1)).scale ξ) ≤
        t.value (constants L).incl ((x.model (matrices L)).scale ξ) + 2 * δ := by
    filter_upwards [later.eventually (eventually_count t d),
      (((tendsto_count (matrices L) t).comp ((tendsto_onePoint _ rfl).comp tendsto_std)).eventually_lt_const (lt_add_of_pos_right _ d)).prod_inl _] with q a b x lin ne eq ξ
    have := neg_lt_of_abs_lt (a x lin ne (sub_eq_zero.2 eq))
    rw [FarPoint.sameCounts_scale, FarPoint.sameCounts_scale]
    simp only [FarPoint.count, Function.comp] at this b; linarith

  have deg : (0 : ℝ) < fdeg (base n) := mod_cast Module.finrank_pos
  refine ⟨h, h0, ?_⟩
  filter_upwards [all, count e.domain, count e.kernel, ((tendsto_gap X e).eventually_lt_const gap).prod_inl _,
    later.eventually (eventually_gap isCompact_singleton (radial_iff.1 fix) gap), (FPrime.tendsto_log.eventually_ge_atTop (H * fdeg (base n) / h / δ)).prod_inr _]
  rintro ⟨s, 𝔭⟩ ⟨g, α, lin, ne, eq, c⟩ a b old new deep ξ
  let y : FarPoint (base n) := ⟨g,intDir α⟩
  have same (t : FarTest L (base n)) (g : GL (Fin (base n)) 𝔸) (v : Fin (base n) → Fld (base n)) :
      t.value (constants L).incl (((raw277 T.j g v).model (matrices L)).scale ξ) =
      t.value (constants L).incl (((raw277 (embeddingInAlgebraicClosure₂ (base n)) g v).model (matrices L)).scale ξ) := by
    rw [FarPoint.sameCounts_scale, FarPoint.sameCounts_scale]
    exact T.counts g v t
  have dep : H * exp (ξ + s) ≤ ddeg (power277 L T.j 𝔭 (h * exp (ξ + s))) * δ := by
    grw [degree_power277, ← deep]; exact le_of_eq (by field_simp)
  refine ((c ξ).distAt_le (e := e) d.le (posDiv_power277 T.j _ (by positivity)) dep ?_ ?_ _ _).trans ?_
  · rw [same, same]; exact a y lin ne eq ξ
  · rw [same, same]; exact b y lin ne eq ξ
  · rw [T.gap (legField_value X _), T.gap (legField_value X _)]
    have x1 : e.gap (constants L).incl
        ((raw277 (embeddingInAlgebraicClosure₂ (base n)) (std n s) (unitDir (base n))).model (matrices L)) (value X s) < ε / 3 := old
    have x2 : e.gap (constants L).incl
        ((raw277 (embeddingInAlgebraicClosure₂ (base n)) g (fun i => α i)).model (matrices L))
        (value X (s + log (𝔭.p : ℕ))) < ε / 3 := new y lin ne (sub_eq_zero.2 eq)
    linarith

end FormsAsCovers.Cover.ClassField
#print axioms FormsAsCovers.Cover.ClassField.move277
#print axioms FormsAsCovers.Cover.ClassField.size277
#print axioms FormsAsCovers.Cover.ClassField.congruent277
end
end

/- Curves277 -/
section
noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points NumberField
open CoverField (toPow ext_legs)
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Graph (base)
open Shtuka (Kbar)
open Powers.Cover (ConstantUltralimit constantModelUltralimit stay keeps_stay)
open GaussianFoundations.Motives (Qbar)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {F : CoverField L}


variable (x : (absolute L).Z.ker)

theorem pow277 (X : (RankOneShtuka L n).Sub ι) :
    (coverField n (Kbar L)).incl (Both.sq L n ((absolute L).pair x x ((receives_bar L n).emb X))) =
      ulim graphs.𝒰 (fun i => (absolute L).act x ((Kbar L).field.toLin (value X (graphs.ξ i)))) := by
  have inc {κ : Type} [Finite κ] (Z : (Kbar L).lin.Sub κ) :
      SubField.inclusion (le_bar (Kbar L)) Z = Z :=
    (Kbar L).incl.eq_iff.mp (SubField.incl_inclusion ..)
  let T := toPow (le_bar (Kbar L)) graphs.far
  have e := ext_legs ((((absolute L).act x).upow _).comp T) (T.comp ((absolute L).pair x x))
    (fun _ _ Z => by
      simp only [T, SitedFieldEmbedding.comp_apply, Weil.pair_leg₁, CoverField.toPow_leg₁, inc,
        ← ulim_const_eq_ultrapowerDiagonal, ultrapower_ultralimit])
    (fun _ _ Z => by
      simp only [T, SitedFieldEmbedding.comp_apply, Weil.pair_leg₂, CoverField.toPow_leg₂, inc,
        ultrapower_ultralimit, Weil.act_flow]) ((receives_bar L n).emb X)
  simp only [T,SitedFieldEmbedding.comp_apply,Receives.toPow_emb,rankOne_eq,ultrapower_ultralimit] at e
  exact (Both.incl_sq _).trans e.symm

variable {j : SitedFieldEmbedding (Both L n) (ConstantUltralimit L)}

abbrev curve277 (j : SitedFieldEmbedding (Both L n) (ConstantUltralimit L))
    (X : (RankOneShtuka L n).Sub ι) (ξ : ℝ) : (ConstantUltralimit L).Sub ι :=
  j (Both.sq L n ((absolute L).pair x x ((receives_bar L n).emb (shift L n (Ideles.real _ ξ) X))))

theorem back277 (h : FlowsBack j) {X : (RankOneShtuka L n).Sub ι} (fix : radial L n X) (ξ : ℝ) :
    (constantModelUltralimit L).To (fun i => frob L (-i) (apply277 x (value X (i + ξ))))
      (curve277 x j X ξ) := by
  have m (Y : (RankOneShtuka L n).Sub ι) s : (absolute L).N.field (value Y s) :=
    (absolute L).eq.ge (closure_value Y s)
  have c (Y : (RankOneShtuka L n).Sub ι) s : intClosure L (apply277 x (value Y s)) :=
    (absolute L).eq.le ((absolute L).N.act.mem x (m Y s))
  refine (h (pow277 x (shift L n (Ideles.real _ ξ) X))).congr_dist <|
    ((tendsto_value_shift fix (Ideles.real _ ξ)).comp graphs.tendsto).congr fun i => ?_
  rw [Weil.incl_act, (Kbar L).field.incl_toLin (closure_value ..),
    (frob L _).dist_eq (c _ _) (c _ _), Ideles.pos_real]
  exact (( (absolute L).N.act x).dist_eq (m _ _) (m _ _)).symm

theorem curves277 {M : Lin} [World M] [Integers.Large M] (ψ : Ext (ConstantUltralimit L) M) (h : FlowsBack j)
    {X : (RankOneShtuka L n).Sub ι} (fix : radial L n X) :
    let _ := Arith.map (ψ.comp (stay L))
    ∃ (e : Fld (base n) →+* Qbar), Precode (matrices M) {p | SplitsIn (Fld (base n)) p}
        (fun ξ => ψ (curve277 x j X ξ)) ∧ Compare277 e (fun ξ => ψ (curve277 x j X ξ)) := by
  obtain ⟨T⟩ := move277 (x := x) (n := n)
  exact ⟨T.j, transport277 ψ T.j (fun ξ s => frob L ξ (apply277 x (value X s)))
    (curve277 x j X) (back277 x h fix) (fun _ => size277 T X) (fun _ => congruent277 T fix)⟩

end FormsAsCovers.Cover.ClassField
#print axioms FormsAsCovers.Cover.ClassField.curves277
end
end

/- Markers277 -/
section
noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points NumberField
open CoverField (toPow ext_legs)
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Graph (base)
open Shtuka (Kbar)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {F : CoverField L}


/-- Retain X and enough second-leg markers to detect the subgroup, without normality. -/
theorem markers277 {X : (RankOneShtuka L n).Sub ι} (rad : radial L n X) :
    ∃ (κ : Type) (_ : Finite κ) (Y : (RankOneShtuka L n).Sub κ), radial L n Y ∧
      ∀ y z : (absolute L).Z.ker,
        (absolute L).pair y z ((receives_bar L n).emb Y) = (receives_bar L n).emb Y →
          (absolute L).pair y z ((receives_bar L n).emb X) = (receives_bar L n).emb X ∧
            z ∈ (absolute L).overLeg (base n) := by
  classical
  let G := absolute L
  let h := receives_bar L n
  let H := G.overLeg (base n)
  have pos : H.index ≠ 0 := (G.index_overLeg (base n)).trans_ne Module.finrank_pos.ne'
  have : Finite (G.Z.ker ⧸ H) := Nat.finite_of_card_ne_zero pos
  letI := Fintype.ofFinite (G.Z.ker ⧸ H)
  have pack (s : Finset (G.Z.ker ⧸ H)) :
      ∃ (κ : Type) (_ : Finite κ) (Y : (RankOneShtuka L n).Sub κ), radial L n Y ∧
        ∀ y z : G.Z.ker, G.pair y z (h.emb Y) = h.emb Y →
          G.pair y z (h.emb X) = h.emb X ∧ ((↑z⁻¹ : G.Z.ker ⧸ H) ∈ s → z ∈ H) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨ι, inferInstance, X, rad, fun y z e => ⟨e,by simp⟩⟩
    | @insert i s _ ih =>
      obtain ⟨κ,f,Y,r,b⟩ := ih
      let w := i.out⁻¹
      have mul (z : G.Z.ker) (e : (↑z⁻¹ : G.Z.ker ⧸ H) = i) : w * z⁻¹ ∈ H :=
        QuotientGroup.eq.mp ((QuotientGroup.out_eq' i).trans e.symm)
      by_cases t : w ∈ H
      · refine ⟨κ,f,Y,r,fun y z m => ⟨(b y z m).1, fun mem => ?_⟩⟩
        rcases Finset.mem_insert.mp mem with e | a
        · simpa using H.mul_mem (H.inv_mem (mul z e)) t
        · exact (b y z m).2 a
      have miss : ¬ ∀ (ν : Type) [Finite ν] (Z : (Kbar L).lin.Sub ν),
          legField L (base n) ((Kbar L).incl Z) → G.act w Z = Z :=
        fun all => t (Weil.mem_overLeg.mpr fun _ _ _ m => all _ _ m)
      push Not at miss
      obtain ⟨ν,fν,Z,mZ,ne⟩ := miss
      refine ⟨κ ⊕ ν, inferInstance, Y.prod (Sht.leg₂ L _ ((Kbar L).incl Z)),
        Class.prod _ r (radial_leg₂ mZ), fun y z fix => ?_⟩
      rw [Lax.map_prod, h.emb_leg₂ mZ, Lax.map_prod, Weil.pair_leg₂] at fix
      have py : G.pair y z (h.emb Y) = h.emb Y := by simpa using congr(($fix).map .fst)
      have pz : G.act z Z = Z := (Kbar L).leg₂.eq_iff.mp (by simpa using congr(($fix).map .snd))
      refine ⟨(b y z py).1, fun mem => ?_⟩
      rcases Finset.mem_insert.mp mem with e | a
      · have d := Weil.mem_overLeg.mp (mul z e) mZ
        apply False.elim
        apply ne
        calc
          G.act w Z = G.act ((w * z⁻¹ * z : G.Z.ker) : G.Z) Z := by rw [inv_mul_cancel_right]
          _ = Z := by rw [Subgroup.coe_mul, Action.mul_apply, d, pz]
      · exact (b y z py).2 a
  obtain ⟨κ,f,Y,r,b⟩ := pack Finset.univ
  exact ⟨κ,f,Y,r,fun y z e => ⟨(b y z e).1,(b y z e).2 (Finset.mem_univ _)⟩⟩

end FormsAsCovers.Cover.ClassField
#print axioms FormsAsCovers.Cover.ClassField.markers277
end
end

/- Radial277 -/
section
noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points NumberField
open CoverField (toPow ext_legs)
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Graph (base)
open Shtuka (Kbar)
open Powers.Cover (ConstantUltralimit constantModelUltralimit stay keeps_stay)
open GaussianFoundations.Motives (Qbar)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {F : CoverField L}


theorem marked277 {X : (RankOneShtuka L n).Sub ι} (fix : radial L n X)
    (right : ∀ y z : (absolute L).Z.ker,
      (absolute L).pair y z ((receives_bar L n).emb X) = (receives_bar L n).emb X →
        z ∈ (absolute L).overLeg (base n)) :
    ∀ y ∈ (absolute L).overLeg (base n), ∀ z ∈ (absolute L).overLeg (base n),
      (absolute L).pair y z ((receives_bar L n).emb X) = (receives_bar L n).emb X := by
  obtain ⟨j, back⟩ := exists_flowsBack L n
  obtain ⟨M, _, ψ, keeps, _⟩ := Large.exists_large ((stay L).weak.primes (thetaCode L).primes) ((constantModelUltralimit L).hasSwaps fun _ => Integers.Large.swaps)
  let φ := ψ.comp (stay L)
  replace keeps : φ.KeepsSlopes := (keeps.comp (keeps_stay L)).slopes
  let _ := Arith.map φ
  obtain ⟨N, same⟩ := Congruence.Covers.exists_sameCover (absolute L).N φ keeps
  have gen : intClosure M ≤ constants M ⊔ (absolute L).N.field.image φ.toFieldEmbedding := ((Integers.fieldOfIntegers.2 L (thetaCode L)).2.2.2 (absolute L).N.galExt
    ((absolute L).eq ▸ (closedFlow L).isClosure) M φ keeps).1.le (closedFlow M).isClosure.1
  have all : intClosure M ≤ N.field := gen.trans (sup_le N.act.constants_le ((SubField.gc _ _ _).2 fun _ _ _ => same.mem))
  let G : Weil (Kbar M) := ⟨_, N, (exists_act_frob (L := M) N 0).1.antisymm all⟩
  let J := ψ.toFieldEmbedding.comp (j.comp (Both.sq L n))
  have mem {κ : Type} [Finite κ] (A : (Kbar L).Sq.Sub κ) : (Kbar M).field (J A) := by
    refine CoverField.mem_of_legs (G := (Kbar M).field.preimage J) (fun _ _ Y => ?_) (fun _ _ Y => ?_) A
    · change (Kbar M).field (ψ (j (Both.sq L n ((Kbar L).leg₁ Y))))
      rw [back.leg₁]
      exact (Kbar M).constants_le (ψ.neutral_iff.2 (CoverField.neutral_frozen _ Y))
    · change (Kbar M).field (ψ (j (Both.sq L n ((Kbar L).leg₂ Y))))
      rw [back.leg₂]
      exact G.eq.le (same.mem ((absolute L).mem Y))
  obtain ⟨i, e⟩ : ∃ i : SitedFieldEmbedding (Kbar L).Sq (Kbar M).lin,
      ∀ {κ : Type} [Finite κ] (Y : (Kbar L).Sq.Sub κ), (Kbar M).incl (i Y) = ψ (j (Both.sq L n Y)) :=
    ⟨J.codRestrict _ (fun _ _ => mem), fun _ => SitedFieldEmbedding.incl_codRestrict ..⟩
  have eq (z : (absolute L).Z.ker) (A : (Kbar L).Sq.Sub ι) :
      G.act z (i A) = i ((absolute L).second z A) := by
    refine ext_legs ((G.act z).comp i) (i.comp ((absolute L).second z)) (fun _ _ Y => ?_) (fun _ _ Y => ?_) A
    · simp only [SitedFieldEmbedding.comp_apply, Weil.second_leg₁]
      have c : (Kbar M).consts (i ((Kbar L).leg₁ Y)) := by
        rw [CoverField.consts_iff, e, back.leg₁, ψ.neutral_iff]
        exact CoverField.neutral_frozen _ Y
      obtain ⟨C, -, eq⟩ := c
      rw [← eq]
      exact G.act_const z C
    · simp only [SitedFieldEmbedding.comp_apply, Weil.second_leg₂]
      rw [← (Kbar M).incl.eq_iff, G.incl_act, e, e, back.leg₂, back.leg₂, Weil.incl_act]
      exact same.act z ((absolute L).mem Y)
  have equiv (z : (absolute L).Z.ker) (A : (Kbar L).Sq.Sub ι) :
      N.act z (J A) = J ((absolute L).pair 1 z A) := by
    have k := (G.incl_act (i A) z).symm.trans (congrArg (fun Y => (Kbar M).incl Y) (eq z A))
    rw [e,e] at k
    exact k
  let h := receives_bar L n
  refine recover277 (F := Fld (base n)) N all
    (fun y z (A : (Kbar L).Sq.Sub ι) => (absolute L).pair y z A)
    (fun y z y' z' A => (absolute L).pair_pair y z y' z' A)
    (fun A => (absolute L).second.one_apply A)
    ((absolute L).overLeg (base n)) (h.emb X)
    (fun _ m => h.pair_diag X m) right ((absolute L).index_overLeg _)
    (fun A => J A) (fun _ _ m => J.eq_iff.mp m) equiv ?_
  intro x
  obtain ⟨a, pre, step⟩ := curves277 x ψ back fix
  refine ⟨a,fun t => ψ (curve277 x j X t), ?_, ?_, pre, step⟩
  · simp only [curve277,Ideles.real_zero,Action.one_apply]; rfl
  · let B := J.comp (((absolute L).pair x x).comp h.emb)
    exact B.isometry.uniformContinuous.comp (uniformContinuous_shift X)

theorem second_bar277 {X : (RankOneShtuka L n).Sub ι} (rad : radial L n X) {g}
    (mem : g ∈ (absolute L).overLeg (base n)) :
    (absolute L).second g ((receives_bar L n).emb X) = (receives_bar L n).emb X := by
  obtain ⟨κ,f,Y,r,pin⟩ := markers277 rad
  have h := marked277 r (fun y z e => (pin y z e).2)
  exact (pin 1 g (h 1 (Subgroup.one_mem _) g mem)).1

theorem radial_le277 {D : SubField (RankOneShtuka L n)}
    (mem : ∀ ⦃ι : Type⦄ [Finite ι] ⦃Z : L.Sub ι⦄, legField L (base n) Z → D (Sht.leg₁ L _ Z) ∧ D (Sht.leg₂ L _ Z)) : radial L n ≤ D := fun _ _ X rad => by
  have h := receives_bar L n
  have legs {ι : Type} [Finite ι] {Z : (Kbar L).lin.Sub ι} (m : legField L (base n) ((Kbar L).incl Z)) : D.image h.emb ((Kbar L).leg₁ Z) ∧ D.image h.emb ((Kbar L).leg₂ Z) :=
    ⟨SubField.image_apply.2 ⟨_, (mem m).1, h.emb_leg₁ m⟩, SubField.image_apply.2 ⟨_, (mem m).2, h.emb_leg₂ m⟩⟩
  rw [← D.preimage_image h.emb, SubField.preimage_apply]
  refine (absolute L).mem_of_fixed (fun _ _ _ m => legs (intField_le_legField L _ m)) fun y z fix => ?_
  have a : y ∈ (absolute L).overLeg (base n) := Weil.mem_overLeg.2 fun _ _ _ m => by simpa using fix (legs m).1
  have b : z ∈ (absolute L).overLeg (base n) := Weil.mem_overLeg.2 fun _ _ _ m => by simpa using fix (legs m).2
  exact (h.pair_emb X a z).trans (second_bar277 (g := y⁻¹ * z) rad (mul_mem (inv_mem a) b))

end FormsAsCovers.Cover.ClassField
#print axioms FormsAsCovers.Cover.ClassField.radial_le277
end
end

/- Issue277 -/
section
namespace LegsToOne
open LegsProductNotes LegsRankOne FormsAsCovers.Cover.ClassField FormsAsCovers.Summit.LegFunctions Grand GaussianFoundations
  GaussianFoundations.Galois Maass Filter Topology 𝔸 Far FormsAsCovers.Powers FormsAsCovers.Powers.Joint FormsAsCovers.Powers.Points
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]

theorem legGen_iff_normOneFixed277 (X : (Sht (matrices L) n).Sub ι) : legGen L n X ↔ NormOneFixed L n X := by
  refine ⟨normOneFixed_of_legGen, fun h => ?_⟩
  have le : radial L n ≤ (genToOne L n).range := radial_le277 fun κ _ Z m => by
    have z : legField L n Z := legField_base.le m
    obtain ⟨Y, rfl⟩ := (legField L n).exists_incl z
    refine ⟨(SitedFieldEmbedding.range_apply _).2 ⟨fst₀ L n Y, ?_⟩, (SitedFieldEmbedding.range_apply _).2 ⟨snd₀ L n Y, ?_⟩⟩
    · rw [genToOne_apply, incl_fst₀, legFst_apply]; exact (toOne_legs z).1
    · rw [genToOne_apply, incl_snd₀, legSnd_apply]; exact (toOne_legs z).2
  obtain ⟨Y, e⟩ := (SitedFieldEmbedding.range_apply _).1 (le (radial_toOne h))
  rw [genToOne_apply] at e
  have k : (legGen L n).incl Y = X :=
    ((toOne L n).toPartialRankEmbedding.eq_iff (legGen_le_legFunctions ((legGen L n).incl_mem Y)) h.1).1 e
  exact k ▸ (legGen L n).incl_mem Y

open Matrix

/-- The original statement with the fixed-point condition expanded. -/
theorem issue277 (X : (Sht (matrices L) n).Sub ι) :
    legGen L n X ↔ FormsAsCovers.Blur.Dense.legFunctions (matrices L) n X ∧
      ∀ g ∈ linearGL n, (absDet g).log = 0 → Sht.act (matrices L) g X = X :=
  legGen_iff_normOneFixed277 X

end LegsToOne
#print axioms LegsToOne.issue277
#check @LegsToOne.issue277

#print axioms LegsToOne.legGen_iff_normOneFixed277
#check @LegsToOne.legGen_iff_normOneFixed277
end
