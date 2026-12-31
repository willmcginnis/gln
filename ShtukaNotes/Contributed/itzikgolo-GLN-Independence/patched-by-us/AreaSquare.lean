-- Modified by Will McGinnis on 2026-12-31: one line of the original changed (line 657 there, line 659 here); see PATCHES.md.
-- The original, unmodified, is ../native/AreaSquare.lean. Everything else in this file is the author's.
import GaussianModel.FormsAsCovers.ShtukaSquare.Density.Square
import Mathlib
/- SPDX-License-Identifier: Apache-2.0
Written with AI assistance. Standalone native proposal, not compiled locally.
This file uses GLN 9924a353 alone. Test separately from OtherSide277.lean.
Adaptations from GeometricallyIrreducible.lean:10–51 and 69–136,
MaassForms/Variety/Systems.lean:48–49 and 176–192, and GLN's Square.lean.
All other sections below assemble the local proofs without the grouped imports.
-/
set_option synthInstance.maxHeartbeats 500000
set_option linter.all false
noncomputable section
namespace Amplify277
open Filter Topology Real Set
set_option autoImplicit false
set_option maxHeartbeats 1500000
def successes (s : ℝ) : ℕ → ℝ → ℝ
  | 0, t => if t ≤ 0 then 1 else 0
  | p + 1, t => (1 - s) * successes s p t + s * successes s p (t - 1)

theorem chernoff {s u : ℝ} (m : s ∈ Icc 0 1) (l : |u| ≤ 1) {f : ℕ → ℝ → ℝ} (zero : ∀ t, f 0 t ≤ exp (-(u * t)))
    (succ : ∀ p t, f (p + 1) t = (1 - s) * f p t + s * f p (t - 1)) (p t) : f p t ≤ exp (p * (s * u + u ^ 2) - u * t) := by
  induction p generalizing t with
  | zero => simpa using zero t
  | succ p ih =>
    calc _ ≤ _ := (succ p t).trans_le (add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.2 m.2)) (mul_le_mul_of_nonneg_left (ih _) m.1))
      _ = (1 - s + s * exp u) * exp (p * (s * u + u ^ 2) - u * t) := by rw [add_mul (1 - s), mul_assoc s, ← exp_add]; ring_nf
      _ ≤ exp (s * u + u ^ 2) * exp (p * (s * u + u ^ 2) - u * t) := mul_le_mul_of_nonneg_right (by
        linarith [add_one_le_exp (s * u + u ^ 2), mul_le_mul_of_nonneg_left (le_of_abs_le (abs_exp_sub_one_sub_id_le l)) m.1, mul_le_of_le_one_left (sq_nonneg u) m.2]) (exp_nonneg _)
      _ = _ := by rw [← exp_add]; push_cast; ring_nf

/-- Abstract comparison principle. For every positive rate l, the normalized
hull error is eventually at most 1/2. It suffices to compare the binomial
tests at arbitrary thresholds, with the first term weighted by exp(p*l). -/
theorem compare {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (bound : ∀ l : ℝ, 0 < l → ∀ᶠ p : ℕ in atTop, ∀ t : ℝ,
      successes b p t ≤ exp (p * l) * successes a p t + 1 / 2) : b ≤ a := by
  by_contra! lt
  let u := (b - a) / 4
  have u0 : 0 < u := by dsimp [u]; linarith
  have u1 : |u| ≤ 1 := by rw [abs_of_pos u0]; dsimp [u]; linarith [ha.1, hb.2]
  have l : 0 < u ^ 2 / 2 := by positivity
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨p,big,h⟩ := ((tendsto_exp_atTop.comp (cast.atTop_mul_const l)).eventually_ge_atTop 4 |>.and (bound _ l)).exists
  dsimp only [Function.comp_apply] at big
  let t := (p : ℝ) * (b - 2 * u)
  have hi : successes a p t ≤ exp (-(p * u ^ 2)) := by
    refine (chernoff ha u1 (f := successes a) (fun t => ?_) (fun _ _ => rfl) p t).trans_eq ?_
    · rw [successes]; split_ifs; exacts [one_le_exp (by nlinarith), exp_nonneg _]
    · unfold t u; ring_nf
  have lo : 1 - successes b p t ≤ exp (-(p * u ^ 2)) := by
    refine (chernoff (u := -u) (f := (1 - successes b · ·)) hb (by simpa)
      (fun t => ?_) (fun _ _ => by rw [successes]; ring) p t).trans_eq ?_
    · rw [successes]; split_ifs; exacts [by simpa using exp_nonneg _, by simpa using one_le_exp (by nlinarith : 0 ≤ -(-u * t))]
    · unfold t; ring_nf
  have sq : (exp (p * (u ^ 2 / 2)))⁻¹ ^ 2 = exp (-(p * u ^ 2)) := by
    rw [← exp_neg, ← exp_nat_mul]; ring_nf
  rw [← sq] at hi lo
  have e := (h t).trans (add_le_add_left (mul_le_mul_of_nonneg_left hi (exp_nonneg _)) _)
  have ne := (exp_pos (p * (u ^ 2 / 2))).ne'
  rw [pow_two _⁻¹, mul_inv_cancel_left₀ ne] at e
  have small := inv_anti₀ four_pos big
  have small2 := pow_le_pow_left₀ (inv_pos.2 (exp_pos _)).le small 2
  linarith
#print axioms compare
end Amplify277
end
noncomputable section
namespace OneSidedProductNotes
open GaussianFoundations GaussianFoundations.Galois

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {S Ω Ω' : Lin} [Tensor S] [Tensor Ω] [Tensor Ω']
  {k : SubField S} {f g : SitedFieldEmbedding S Ω} {x y : SitedFieldEmbedding S Ω'}

/-- Definitional copy of Maass.rawHull k Λ ⊤ A, specialized to Unit. -/
def atTopHull (k : SubField S) (Λ : ℝ) (A : S.Sub Unit) : ℝ :=
  ⨅ K : {K : S.Sub Unit // k K}, exc ⊤ K.1 + Λ * exc K.1 A
open Filter Real Topology in
/-- The hull residual is at most 1/2 once the logarithmic growth
estimate is dominated by the linear term p*l. -/
theorem entropy_tail {H : ℕ → ℝ} {l e c : ℝ} (hl : 0 < l)
    (growth : ∀ᶠ p : ℕ in atTop, H p * (p * l) ≤ e * log p + c + 2) :
    ∀ᶠ p : ℕ in atTop, H p ≤ 1 / 2 := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have slow := cast.eventually (((isLittleO_log_id_atTop.const_mul_left e).add
    (Asymptotics.isLittleO_const_id_atTop (c + 2))).def (by positivity : 0 < l / 2))
  filter_upwards [cast.eventually_ge_atTop 1, slow, growth] with p hp s h
  rw [id, Real.norm_natCast] at s
  have pos : 0 < (p : ℝ) := zero_lt_one.trans_le hp
  exact le_of_mul_le_mul_right (by linarith [le_of_abs_le s]) (mul_pos pos hl)
#print axioms entropy_tail
end OneSidedProductNotes
end
noncomputable section
namespace OneSidedProductNotes.Coding
open GaussianFoundations GaussianFoundations.Galois Filter Real Set
open Amplify277 (successes)
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 400000

variable {Ω : Lin} [Tensor Ω] {S : Set Site} {N A N' A' : Ω.Sub Unit}

theorem exists_sites (N A : Ω.Sub Unit) : ∃ S : Set Site, S.Countable ∧ On S N ∧ On S A :=
  Site.exists_large ((eventually_on N).and (eventually_on A))

theorem excess_inf_sup_of_on_compl₂ (n : On S N) (a : On S A) (n' : On Sᶜ N') (a' : On Sᶜ A') : exc (N ⊓ N') (A ⊔ A') = exc N A * exc N' A' := by
  have p (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext x; simp
  have u : On Sᶜ (N' ⊔ A') := Class.sup _ n' a'
  have v : On S (N ⊔ A) := Class.sup _ n a
  have e : N ⊓ N' ⊔ (A ⊔ A') = A ⊔ (A' ⊔ (N ⊔ A) ⊓ (N' ⊔ A')) := by
    rw [(On.indep_compl n u).sup_inf (On.indep_compl a u), (On.indep_compl n n').inf_sup (On.indep_compl n a')]
    apply le_antisymm <;> simp only [sup_le_iff] <;> (repeat' constructor) <;> order
  have f : A ⊓ (A' ⊔ (N ⊔ A) ⊓ (N' ⊔ A')) = A ⊓ (N' ⊔ A') := by
    refine le_antisymm (inf_le_inf_left _ (sup_le le_sup_right inf_le_right)) (le_inf inf_le_left (le_sup_of_le_right (inf_le_inf_right _ le_sup_right)))
  have r := rk_layer_pow (On.indep_compl v u) (On.indep_compl v a') le_sup_right
  have m := rk_sup_add_inf A (A' ⊔ (N ⊔ A) ⊓ (N' ⊔ A'))
  rw [p, p] at r
  rw [f, r, (On.indep_compl a u).rk_inf] at m
  simp only [exc, e, (On.indep_compl a a').rk_sup]
  simp only [Nat.card_unique, Nat.cast_one] at m
  linarith


/-- A join of p independently permuted copies of A, accumulated one by one.
Every such B satisfies sys ⊤ B = sys ⊤ A ^ p in the upstream library. -/
def DisjointPower (A : Ω.Sub Unit) : ℕ → Ω.Sub Unit → Prop
  | 0, B => B = ⊥
  | p + 1, Z => ∃ (B : Ω.Sub Unit) (g : Equiv.Perm Site) (S : Set Site),
      DisjointPower A p B ∧ On S B ∧ On Sᶜ (perm g A) ∧ Z = B ⊔ perm g A
/-- Growth of the normalized hull on independent powers, separately for each positive slope. -/
def PowerGrowth (k : SubField Ω) (A : Ω.Sub Unit) : Prop :=
  ∀ l : ℝ, 0 < l → ∃ e c : ℝ, ∀ᶠ p : ℕ in atTop,
    ∀ B, DisjointPower A p B →
      atTopHull k (exp (p * l)) B / (exp (p * l) * exc ⊤ A ^ p) * (p * l)
        ≤ e * log p + c + 2
end OneSidedProductNotes.Coding
end
namespace OneSidedProductNotes.Coding
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Real Set
noncomputable section
variable {Ω : Lin} [Tensor Ω] {A B : Ω.Sub Unit} {p : ℕ}
theorem sys_eq_pow (h : DisjointPower A p B) : sys ⊤ B = sys ⊤ A ^ p := by
  induction p generalizing B with
  | zero =>
    change B = ⊥ at h
    subst B
    rfl
  | succ p ih =>
    obtain ⟨Q, g, S, hQ, oQ, oA, rfl⟩ := h
    rw [pow_succ, ← ih hQ, ← sys_perm g ⊤ A, sys_mul (by simp) oQ (by simp) oA]
    simp


/-- This isolates just the two project estimates on the actual Sys.hull,
entropy and powers. The nonvanishing rank is already needed upstream
to obtain the first estimate. -/
theorem powerGrowth_of_entropy [Complete Ω] {k : SubField Ω} {ent : Sys Ω → ℝ} {e c : ℝ}
    (hull_le : ∀ p : ℕ, ∀ t : ℝ, 0 < t →
       (sys ⊤ A ^ p).hull k t / t * log t ≤ ent (sys ⊤ A ^ p) + 2)
    (growth : ∀ p : ℕ, 1 ≤ (p : ℝ) → ent (sys ⊤ A ^ p) ≤ e * log p + c) :
    PowerGrowth k A := by
  intro l _
  refine ⟨e, c, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with p p1
  intro B hB
  have pow := sys_eq_pow hB
  have a := hull_le p _ (exp_pos (p * l))
  have h := a.trans (add_le_add (growth p p1) (le_refl (2 : ℝ)))
  rw [log_exp, ← pow, Sys.hull_sys, ← Sys.rank_sys (⊤ : Ω.Sub Unit) B, pow,
    Sys.rank_pow, Sys.rank_sys, div_right_comm, div_div] at h
  exact h
#print axioms sys_eq_pow
#print axioms powerGrowth_of_entropy
end
end OneSidedProductNotes.Coding
noncomputable section
namespace OneSidedProductNotes.Hull277
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false

variable {ι : Type} [Finite ι] {Λ : ℝ}

section Bounds
variable {S : Lin} [Sited S] {k : SubField S} {N A T : S.Sub ι} {b : ℝ}

theorem upper (p : 0 ≤ Λ) (h : k T) :
    rawHull k Λ N A ≤ exc N T + Λ * exc T A := by
  unfold rawHull
  refine ciInf_le (f := fun T : {T : S.Sub ι // k T} =>
    exc N T.1 + Λ * exc T.1 A) ?_ ⟨T, h⟩
  exact ⟨0, by rintro _ ⟨U, rfl⟩; exact add_nonneg (exc_nonneg ..) (mul_nonneg p (exc_nonneg ..))⟩

theorem lower (h : ∀ T : S.Sub ι, k T → b ≤ exc N T + Λ * exc T A) :
    b ≤ rawHull k Λ N A := by
  have : Nonempty {T : S.Sub ι // k T} := ⟨⟨⊤, k.top⟩⟩
  unfold rawHull
  exact le_ciInf fun T => h T.1 T.2

end Bounds
end OneSidedProductNotes.Hull277
end
noncomputable section
namespace OneSidedProductNotes.Hetero
open GaussianFoundations GaussianFoundations.Galois Filter Real Set
open Amplify277 (successes)
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000

variable {T S : Lin} [Tensor T] [Tensor S]

/-- The threshold code is functorial in two independent sources. -/
theorem exists_codes (C : T.Sub Unit) (A : S.Sub Unit) (p : ℕ) : ∃ (B : S.Sub Unit) (Z : ℝ → T.Sub Unit) (J : Set Site), J.Countable ∧ On J B ∧ (∀ t, On J (Z t)) ∧ Antitone Z ∧
    Coding.DisjointPower A p B ∧ ∀ {Ω' : Lin} [Tensor Ω'] (x : SitedFieldEmbedding T Ω') (y : SitedFieldEmbedding S Ω') {s}, exc (x C) (y A) = exc ⊤ A * s → ∀ t, exc (x (Z t)) (y B) = exc ⊤ A ^ p * successes s p t := by
  induction p with
  | zero =>
    refine ⟨⊥, fun t => if t ≤ 0 then ⊤ else ⊥, ∅, countable_empty, by simp, fun t => ?_, fun s t l => ?_, rfl, fun x y s _ t => ?_⟩ <;> simp only [successes] <;> split_ifs <;>
      first | (exfalso; linarith) | simp [exc]
  | succ p ih =>
    obtain ⟨B, Z, J, c, oB, oZ, anti, e, h⟩ := ih
    obtain ⟨U, c', oC, oA⟩ := Site.exists_large ((eventually_on C).and (eventually_on A))
    obtain ⟨g, d⟩ := Site.exists_disjoint c' c
    replace oC := On.image oC g; replace oA := On.image oA g
    have left {L : Lin} [Tensor L] {X : L.Sub Unit} (o : On J X) : On (J ∪ g '' U) X := On.mono o subset_union_left
    have right {L : Lin} [Tensor L] {X : L.Sub Unit} (o : On (g '' U) X) : On (J ∪ g '' U) X := On.mono o subset_union_right
    refine ⟨B ⊔ perm g A, fun t => Z t ⊔ Z (t - 1) ⊓ perm g C, _, c.union (c'.image g), Class.sup _ (left oB) (right oA),
      fun t => Class.sup _ (left (oZ _)) (Class.inf _ (left (oZ _)) (right oC)), fun s t l => sup_le_sup (anti l) (inf_le_inf_right _ (anti (by linarith))), ?_, fun {Ω'} _ x y s k t => ?_⟩
    · exact ⟨B, g, J, e, oB, On.compl oA d, rfl⟩
    have mul {N A' : Ω'.Sub Unit} {C} (n : On J N) (a : On J A') (o : On Jᶜ (perm g C)) : exc (N ⊓ x (perm g C)) (A' ⊔ y (perm g A)) = exc N A' * exc (x C) (y A) := by
      rw [Coding.excess_inf_sup_of_on_compl₂ n a (x.on o) (y.on (On.compl oA d))]; simp
    have u := mul (C := ⊤) (x.on (oZ t)) (y.on oB) (by simp)
    have v := mul (x.on (oZ (t - 1))) (Class.sup _ (x.on (oZ t)) (y.on oB)) (On.compl oC d)
    have split (P Q R : Ω'.Sub Unit) : exc (P ⊔ Q) R = exc P R + exc Q (P ⊔ R) := by simp only [exc, sup_left_comm Q, sup_assoc]; ring
    have w := split (x (Z t)) (x (Z (t - 1))) (y B)
    rw [← x.map_sup, sup_eq_right.2 (anti (by linarith)), h x y k, h x y k, ← sub_eq_iff_eq_add'] at w
    rw [show exc (x ⊤) (y A) = exc ⊤ A by simp [exc], show x (perm g (⊤ : T.Sub Unit)) = ⊤ by simp, inf_top_eq] at u
    rw [x.map_sup, x.map_inf, y.map_sup, split, ← sup_assoc, u, v, ← w, k, h x y k, successes]; ring
#print axioms exists_codes
end OneSidedProductNotes.Hetero
end
noncomputable section
namespace OneSidedProductNotes.Hetero
open GaussianFoundations GaussianFoundations.Galois
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 3500000

variable {K T S Ω V : Lin} [Tensor K] [Tensor T] [Tensor S] [Tensor Ω] [Tensor V]

/-- Simultaneous minimization for every test. Agreement of f and g on
the base is a separate condition, as is generation of the ambient object. -/
def Minimal (i : SitedFieldEmbedding K T) (j : SitedFieldEmbedding K S)
    (f : SitedFieldEmbedding T Ω) (g : SitedFieldEmbedding S Ω) : Prop :=
  ∀ {V : Lin} [Tensor V] (x : SitedFieldEmbedding T V) (y : SitedFieldEmbedding S V),
    x.comp i = y.comp j → ∀ {ι : Type} [Finite ι] (C : T.Sub ι) (A : S.Sub ι),
      rk (f C ⊓ g A) ≤ rk (x C ⊓ y A)
end OneSidedProductNotes.Hetero
end
noncomputable section
namespace OneSidedProductNotes.Hetero
open GaussianFoundations GaussianFoundations.Galois Maass Filter Real Set
open Hull277
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000
variable {K T S Ω V : Lin} [Tensor K] [Tensor T] [Tensor S] [Tensor Ω] [Tensor V]
    [Complete K] [Complete T]
    {i : SitedFieldEmbedding K T} {j : SitedFieldEmbedding K S}
    {f : SitedFieldEmbedding T Ω} {g : SitedFieldEmbedding S Ω}
    {x : SitedFieldEmbedding T V} {y : SitedFieldEmbedding S V}

/-- Only tests on one input at a time, with source top and slope > 1. -/
def Test (j : SitedFieldEmbedding K S)
    (f : SitedFieldEmbedding T Ω) (g : SitedFieldEmbedding S Ω) : Prop :=
  ∀ (A : S.Sub Unit) (l : ℝ), 1 < l →
    rawHull j.range l ⊤ A ≤ rawHull f.range l ⊤ (g A)

/-- Measured at the base, one unit of hull loss costs at most one
unit in the excess comparison. -/
theorem hull_defect (e : f.comp i = g.comp j) (e' : x.comp i = y.comp j)
    (C : T.Sub Unit) (A : S.Sub Unit) {l : ℝ} (p : 0 < l) :
    exc (x C) (y A) ≤ l * exc (f C) (g A) + l⁻¹ * rawHull j.range l ⊤ A +
      (rawHull j.range l ⊤ A - rawHull f.range l ⊤ (g A)) := by
  let m := rawHull j.range l ⊤ A
  let r := rawHull f.range l ⊤ (g A)
  have nn : 0 < 1 + l⁻¹ := by positivity
  suffices (exc (x C) (y A) - l * exc (f C) (g A) + r) / (1+l⁻¹) ≤ m by
    rw [div_le_iff₀ nn] at this
    change _ ≤ l * exc (f C) (g A) + l⁻¹ * m + (m - r)
    linarith
  apply Hull277.lower
  intro R hR
  obtain ⟨B, rfl⟩ := j.range_apply.mp hR
  have fe : f (i B) = g (j B) := congr($e B)
  have xe : x (i B) = y (j B) := congr($e' B)
  have h : f.range (f C ⊔ g (j B)) := by
    rw [← fe, ← f.map_sup]
    exact f.range_self _
  have a : r ≤ exc ⊤ (f C ⊔ g (j B)) + l * exc (f C ⊔ g (j B)) (g A) :=
    Hull277.upper p.le h
  have b : exc ⊤ (j B) = exc ⊤ (f C ⊔ g (j B)) + exc (f C) (g (j B)) := by
    simp [exc]
  have d : exc (f C ⊔ g (j B)) (g A) ≤ exc (f C) (g A) + exc (j B) A := by
    have hsub := Super.excess_submodular₃ (f C) (g (j B)) (g A)
    have eq : exc (g (j B)) (g A) = exc (j B) A := by simp
    linarith [exc_nonneg (f C ⊓ g (j B)) (g A)]
  have t : exc (x C) (y A) ≤ exc (f C) (g (j B)) + exc (j B) A :=
    (excess_triangle₄ _ (x (i B)) _).trans (add_le_add (by simp [← fe]) (by rw [xe]; simp))
  rw [div_le_iff₀ nn]
  linarith [mul_le_mul_of_nonneg_left d p.le,
    mul_nonneg (inv_pos.2 p).le (exc_nonneg ⊤ (j B)), inv_mul_cancel_left₀ p.ne' (exc (j B) A)]

variable [Complete S]

theorem test_unit (e : f.comp i = g.comp j) (e' : x.comp i = y.comp j)
    (test : Test j f g) (C : T.Sub Unit) (A : S.Sub Unit)
    (growth : Coding.PowerGrowth j.range A) :
    exc (x C) (y A) ≤ exc (f C) (g A) := by
  have top {W : Lin} [Tensor W] (X) (z : SitedFieldEmbedding S W) :
      exc X (z A) ≤ exc ⊤ A := (excess_mono₃ le_top le_rfl).trans (by simp [exc])
  by_cases h : 0 < exc ⊤ A
  case neg => exact (top (x C) y).trans ((not_lt.mp h).trans (exc_nonneg ..))
  have share {W : Lin} [Tensor W] (X) (z : SitedFieldEmbedding S W) :
      ∃ s ∈ Icc (0 : ℝ) 1, exc X (z A) = exc ⊤ A * s :=
    ⟨_, ⟨div_nonneg (exc_nonneg ..) h.le, (div_le_one h).2 (top X z)⟩,
      (mul_div_cancel₀ _ h.ne').symm⟩
  obtain ⟨a,ha,ea⟩ := share (f C) g
  obtain ⟨b,hb,eb⟩ := share (x C) y
  rw [ea, eb]
  refine mul_le_mul_of_nonneg_left (Amplify277.compare ha hb ?_) h.le
  intro l hl
  obtain ⟨a',b',growth'⟩ := growth l hl
  let B := fun p => (exists_codes C A p).choose
  let Z := fun p => (exists_codes C A p).choose_spec.choose
  have eventual := entropy_tail
    (H := fun p => rawHull j.range (exp (p * l)) ⊤ (B p) / (exp (p * l) * exc ⊤ A ^ p))
    (e := a') (c := b') hl (by
      filter_upwards [growth'] with p hp
      obtain ⟨_, _, _, _, _, pow, _⟩ := (exists_codes C A p).choose_spec.choose_spec
      exact hp (B p) pow)
  filter_upwards [eventual, eventually_gt_atTop (0 : ℕ)] with p few hp
  change rawHull j.range (exp (p * l)) ⊤ (B p) / (exp (p * l) * exc ⊤ A ^ p) ≤ 1 / 2 at few
  intro t
  obtain ⟨_, _, _, _, _, _, val⟩ := (exists_codes C A p).choose_spec.choose_spec
  have small : exc (f (Z p t)) (g (B p)) = exc ⊤ A ^ p * Amplify277.successes a p t := val f g ea t
  have big : exc (x (Z p t)) (y (B p)) = exc ⊤ A ^ p * Amplify277.successes b p t := val x y eb t
  have hmain := hull_defect e e' (Z p t) (B p) (exp_pos (p * l))
  rw [big, small] at hmain
  have pos := pow_pos h p
  have err : (exp (p * l))⁻¹ * rawHull j.range (exp (p * l)) ⊤ (B p) ≤ exc ⊤ A ^ p * (1 / 2) := by
    rw [← div_eq_inv_mul, div_le_iff₀ (exp_pos _)]
    rw [div_le_iff₀ (mul_pos (exp_pos _) pos)] at few
    exact few.trans_eq (by ring)
  have noLoss := test (B p) (exp (p*l)) (Real.one_lt_exp_iff.mpr (by positivity))
  refine le_of_mul_le_mul_left ?_ pos
  linarith

theorem minimal_of_test (e : f.comp i = g.comp j) (test : Test j f g)
    (packings : j.range.HasPackings) (tame : Set (S.Sub Unit)) (dense : Dense tame)
    (growth : ∀ A ∈ tame, A ≠ ⊤ → Coding.PowerGrowth j.range A) :
    Minimal i j f g := by
  intro V _ x y e' ι _ C A
  suffices exc (x C) (y A) ≤ exc (f C) (g A) by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, x.rk_eq, f.rk_eq,
      sub_le_sub_iff_left] at this
    exact this
  have unit (C : T.Sub Unit) (A : S.Sub Unit) :
      exc (x C) (y A) ≤ exc (f C) (g A) := by
    refine le_of_forall_pos_le_add fun ε p => ?_
    obtain ⟨B, good, d⟩ := dense.exists_dist_lt A (half_pos p)
    have move {W : Lin} [Tensor W] (X) (z : SitedFieldEmbedding S W) (A B : S.Sub Unit) :
        exc X (z B) ≤ exc X (z A) + dist A B :=
      (excess_triangle₄ _ (z A) _).trans (by simpa using excess_le_dist₂ A B)
    suffices exc (x C) (y B) ≤ exc (f C) (g A) + ε / 2 by
      linarith [move (x C) y B A, dist_comm A B]
    obtain rfl | ne := eq_or_ne B ⊤
    · rw [excess_eq_zero₂.2 (by simp)]
      exact add_nonneg (exc_nonneg ..) (half_pos p).le
    exact (test_unit e e' test C B (growth B good ne)).trans
        ((move (f C) g A B).trans (add_le_add le_rfl d.le))
  cases isEmpty_or_nonempty ι
  · exact (excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simp))
  obtain ⟨U, c, oC, oA⟩ := Site.exists_large ((eventually_on C).and (eventually_on A))
  obtain ⟨Φ, packs, m, o⟩ := Class.Ample.exists_packing (P := j.range.toClass)
    ⟨⟨SubField.closed _, SubField.perm_mem _⟩, packings⟩ ι c
  obtain ⟨R, rfl⟩ := j.range_apply.mp m
  have z : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  have key {W : Lin} [Tensor W] (a : SitedFieldEmbedding T W) (b : SitedFieldEmbedding S W)
      (eq : a.comp i = b.comp j) :
      exc (a (pack (i R) C)) (b (pack (j R) A)) = exc (a C) (b A) / Nat.card ι := by
    have he : a (i R) = b (j R) := congr($eq R)
    rw [Hom.map_pack, Hom.map_pack, he]
    exact (packs.hom b.toHom).excess_pack_eq_div_card ⟨U, a.on oC, b.on o⟩ ⟨U, b.on oA, b.on o⟩
  rw [← div_le_div_iff_of_pos_right z, ← key x y e', ← key f g e]
  exact unit _ _

#print axioms hull_defect
#print axioms minimal_of_test
#check minimal_of_test
end OneSidedProductNotes.Hetero
end
noncomputable section
namespace OneSidedProductNotes.Hetero
open GaussianFoundations GaussianFoundations.Galois Maass Filter Real Set
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 500000
variable {K T S Ω V : Lin} [Tensor K] [Tensor T] [Tensor S] [Tensor Ω] [Tensor V]
    [Complete K] [Complete T]
    {i : SitedFieldEmbedding K T} {j : SitedFieldEmbedding K S}
    {f : SitedFieldEmbedding T Ω} {g : SitedFieldEmbedding S Ω}

theorem upper_base (e : f.comp i = g.comp j)
    {ι : Type} [Finite ι] (N A : S.Sub ι) {l : ℝ} (hl : 0 ≤ l) :
    rawHull f.range l (g N) (g A) ≤ rawHull j.range l N A := by
  apply Hull277.lower
  intro X h
  obtain ⟨C, rfl⟩ := j.range_apply.mp h
  have eq : f (i C) = g (j C) := congr($e C)
  have hC : f.range (g (j C)) := eq ▸ f.range_self (i C)
  simpa using (Hull277.upper (N := g N) (A := g A) hl hC)
end OneSidedProductNotes.Hetero
end
noncomputable section
namespace OneSidedProductNotes.Hetero
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory Filter Set
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
section
variable {W : Lin} [Sited W] (k : SubField W) (A : W.Sub Unit)
theorem slope {t u : ℝ} (p : 0 ≤ t) :
    rawHull k t ⊤ A ≤ rawHull k u ⊤ A + |t-u| := by
  rw [← sub_le_iff_le_add]
  apply Hull277.lower
  intro R h
  have l := Hull277.upper (N := ⊤) (A := A) p h
  have b : exc R A ≤ 1 := (excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simp))
  have m := mul_le_mul_of_nonneg_right (le_abs_self (t-u)) (exc_nonneg R A)
  linarith [mul_le_of_le_one_right (abs_nonneg (t-u)) b]

def weighted (t : ℝ) := rawHull k t ⊤ A / t ^ 2
def area := ∫ t in Ioi (1 : ℝ), weighted k A t

theorem weighted_cont : ContinuousOn (weighted k A) (Ioi 1) := by
  have h : LipschitzOnWith 1 (fun t : ℝ => rawHull k t ⊤ A) (Ioi 1) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    have xp : 0 ≤ x := zero_le_one.trans (le_of_lt hx)
    have yp : 0 ≤ y := zero_le_one.trans (le_of_lt hy)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have h1 := slope k A (u := y) xp
    have h2 := slope k A (u := x) yp
    rw [abs_sub_comm y x] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact h.continuousOn.div (continuousOn_id.pow 2)
    (fun t ht => pow_ne_zero 2 (one_pos.trans (show 1 < t from ht)).ne')

theorem weighted_int : IntegrableOn (weighted k A) (Ioi 1) volume := by
  have v : Integrable (fun t : ℝ => t ^ (-2 : ℝ)) (volume.restrict (Ioi 1)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  refine Integrable.mono' v ((weighted_cont k A).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with t ht
  have p : 0 < t := one_pos.trans ht
  have lo : 0 ≤ rawHull k t ⊤ A := by
    apply Hull277.lower
    intro U _
    exact add_nonneg (exc_nonneg ..) (mul_nonneg p.le (exc_nonneg ..))
  have hi : rawHull k t ⊤ A ≤ 1 := by
    refine (Hull277.upper (N := ⊤) (A := A) p.le k.bot).trans ?_
    rw [excess_eq_zero₂.2 (show (⊥ : W.Sub Unit) ≤ A from bot_le), mul_zero, add_zero]
    exact (excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simp))
  unfold weighted
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg lo (sq_nonneg _)), Real.rpow_neg p.le,
    Real.rpow_two, ← one_div]
  exact div_le_div_of_nonneg_right hi (sq_nonneg t)
end

variable {K T S Ω : Lin} [Tensor K] [Tensor T] [Tensor S] [Tensor Ω]
    [Complete K] [Complete T]
    {i : SitedFieldEmbedding K T} {j : SitedFieldEmbedding K S}
    {f : SitedFieldEmbedding T Ω} {g : SitedFieldEmbedding S Ω}

def EqualArea (j : SitedFieldEmbedding K S)
    (f : SitedFieldEmbedding T Ω) (g : SitedFieldEmbedding S Ω) : Prop :=
  ∀ A : S.Sub Unit, area j.range A = area f.range (g A)

theorem integral_test (e : f.comp i = g.comp j) : EqualArea j f g ↔ Test j f g := by
  have below (A : S.Sub Unit) (t : ℝ) (ht : 1 < t) :
      rawHull f.range t ⊤ (g A) ≤ rawHull j.range t ⊤ A := by
    simpa using upper_base e ⊤ A (zero_le_one.trans ht.le)
  constructor
  · intro eq A t ht
    let H := weighted j.range A
    let J := weighted f.range (g A)
    have hi : Integrable H (volume.restrict (Ioi 1)) := weighted_int _ _
    have ji : Integrable J (volume.restrict (Ioi 1)) := weighted_int _ _
    have pos : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] (fun u => H u - J u) := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with u hu
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right (below A u hu) (sq_nonneg _))
    have z : (fun u => H u - J u) =ᵐ[volume.restrict (Ioi (1 : ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae pos (hi.sub ji)).mp (by
        rw [integral_sub hi ji]
        exact sub_eq_zero.mpr (eq A))
    have ae : H =ᵐ[volume.restrict (Ioi (1 : ℝ))] J := by
      filter_upwards [z] with u hu using sub_eq_zero.mp hu
    have q := Measure.eqOn_open_of_ae_eq ae isOpen_Ioi (weighted_cont _ _) (weighted_cont _ _)
    exact le_of_eq ((div_left_inj' (pow_ne_zero 2 (one_pos.trans ht).ne')).mp (q ht))
  · intro h A
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact congrArg (fun x : ℝ => x / t ^ 2) (le_antisymm (h A t ht) (below A t ht))

end OneSidedProductNotes.Hetero
end
noncomputable section
namespace OneSidedProductNotes.Hetero
open GaussianFoundations GaussianFoundations.Galois Maass Filter Real Set
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000
variable {S Ω : Lin} [Tensor S] [Tensor Ω] [Complete S]
    {k B : SubField S} {x y : SitedFieldEmbedding S Ω}

theorem grow_larger (inc : k ≤ B) {A : S.Sub Unit}
    (h : Coding.PowerGrowth k A) : Coding.PowerGrowth B A := by
  intro l p
  obtain ⟨e,c,ev⟩ := h l p
  refine ⟨e,c,?_⟩
  filter_upwards [ev] with n hn
  intro R pow
  have low : rawHull B (exp (n * l)) ⊤ R ≤ rawHull k (exp (n * l)) ⊤ R := by
    apply Hull277.lower
    intro C mem
    exact Hull277.upper (exp_pos _).le (inc mem)
  refine le_trans ?_ (hn R pow)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right low
    (mul_nonneg (exp_pos _).le (pow_nonneg (exc_nonneg ..) _))) (mul_nonneg (Nat.cast_nonneg _) p.le)

/-- Only test the one-coordinate integrated profile. -/
def AreaOver (B : SubField S) (x y : SitedFieldEmbedding S Ω) : Prop :=
  ∀ A : S.Sub Unit, area B A = area x.range (y A)

/-- The lower bound for every orbit element follows even for a
single embedding fixing the chosen field. No action axioms needed. -/
theorem orbit_of_area (inc : k ≤ B) (pack : k.HasPackings)
    (tame : Set (S.Sub Unit)) (dense : Dense tame)
    (growth : ∀ A ∈ tame, A ≠ ⊤ → Coding.PowerGrowth k A)
    (same : ∀ {ι : Type} [Finite ι] (X : S.Sub ι), B X → y X = x X)
    (areaEq : AreaOver B x y) (a : SitedFieldEmbedding S S)
    (fixed : ∀ {ι : Type} [Finite ι] (X : S.Sub ι), B X → a X = X)
    {ι : Type} [Finite ι] (C A : S.Sub ι) :
    exc C (a A) ≤ exc (x C) (y A) := by
  have e : x.comp B.incl = y.comp B.incl :=
    SitedFieldEmbedding.ext fun _ _ X => (same _ (B.incl_mem X)).symm
  have t : Test B.incl x y := (integral_test e).mp (by
    intro Y
    rw [B.range_incl]
    exact areaEq Y)
  have p : B.incl.range.HasPackings := by rw [B.range_incl]; exact pack.mono inc
  have u : ∀ A ∈ tame, A ≠ ⊤ → Coding.PowerGrowth B.incl.range A := by
    rw [B.range_incl]
    exact fun A ha h => grow_larger inc (growth A ha h)
  have m : Minimal B.incl B.incl x y := minimal_of_test e t p tame dense u
  have eq : (SitedFieldEmbedding.id S).comp B.incl = a.comp B.incl :=
    SitedFieldEmbedding.ext fun _ _ X => (fixed _ (B.incl_mem X)).symm
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, x.rk_eq, sub_le_sub_iff_left]
  exact m _ _ eq C A

variable {G : Type*} (act : G → SitedFieldEmbedding S S)

def OrbitOver (x y : SitedFieldEmbedding S Ω) : Prop :=
  ∀ {ι : Type} [Finite ι] (C A : S.Sub ι) (γ : G), exc C (act γ A) ≤ exc (x C) (y A)

/-- The last premise is supplied in GLN by IsSquare.rawHull_eq
at source top. All hypotheses used on the converse are displayed. -/
theorem square_criterion (inc : k ≤ B) (pack : k.HasPackings)
    (tame : Set (S.Sub Unit)) (dense : Dense tame)
    (growth : ∀ A ∈ tame, A ≠ ⊤ → Coding.PowerGrowth k A)
    (same : ∀ {ι : Type} [Finite ι] (X : S.Sub ι), B X → y X = x X)
    (fixed : ∀ γ : G, ∀ {ι : Type} [Finite ι] (X : S.Sub ι), B X → act γ X = X)
    (forward : OrbitOver act x y → ∀ (A : S.Sub Unit) (t : ℝ), 0 ≤ t →
      rawHull x.range t ⊤ (y A) = rawHull B t ⊤ A) :
    OrbitOver act x y ↔ AreaOver B x y := by
  constructor
  · intro orb
    have e : x.comp B.incl = y.comp B.incl :=
      SitedFieldEmbedding.ext fun _ _ X => (same _ (B.incl_mem X)).symm
    have h : EqualArea B.incl x y := (integral_test e).mpr (by
      intro A t ht
      rw [B.range_incl]
      exact (forward orb A t (zero_le_one.trans ht.le)).ge)
    intro A
    simpa only [B.range_incl] using h A
  · intro a ι _ C A γ
    exact orbit_of_area inc pack tame dense growth same a (act γ) (fixed γ) C A

#print axioms grow_larger
#print axioms orbit_of_area
#print axioms square_criterion
#check square_criterion
end OneSidedProductNotes.Hetero
end
noncomputable section
namespace OneSidedProductNotes
open FormsAsCovers.Blur.Dense Grand Grand.Count GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Real
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem entropyOnPowers277 {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω}
    {φ : Scaling k} {e : ℝ} {N : Sys Ω} (grows : φ.Grows e N) :
    ∃ a c : ℝ, ∀ p : ℕ, 1 ≤ (p : ℝ) → ent k (N ^ p) ≤ a * log p + c := by
  obtain ⟨c, h⟩ := grows
  refine ⟨e, c, ?_⟩
  intro p hp
  simpa [φ.emb_one] using h (Finset.range p) 1 p hp (by simp)
    fun _ _ => ⟨inv_le_one_of_one_le₀ hp, hp⟩


open OneSidedProductNotes.Hetero
open 𝔸 Matrix Far
open scoped NumberField
open RamanujanBound.Cusp (global)
variable {Ω : Lin} [Tensor Ω]
  (y x : SitedFieldEmbedding (Sht (matrices L) n) Ω)

/-- The library square is determined by agreement on leg functions and a
single integral for each Unit input. There is no PointData assumption. -/
theorem isSquare_iff_area :
    IsSquare y x ↔ SameFibre y x ∧ AreaOver (legFunctions (matrices L) n) x y := by
  let act := fun γ : GL (Fin (frank n)) (Fld n) => Sht.act (matrices L) (resGL n (global γ))
  have test (s : SameFibre y x) :
      OrbitOver act x y ↔ AreaOver (legFunctions (matrices L) n) x y := by
    refine square_criterion act (B := legFunctions (matrices L) n) consts_le
      (Sht.packings (matrices L) n) _ Sht.dense_tame ?_
      (fun X m => s m) (fun γ => fun X m => legFunctions_iff.1 m γ) ?_
    · intro A a ne
      obtain ⟨e,c,h⟩ := entropyOnPowers277 (Sht.IsTame.grows (L := L) (n := n) ⟨A,ne,a,rfl⟩)
      exact Coding.powerGrowth_of_entropy (ent := ent (Sht.consts (matrices L) n))
        (fun p t ht => hull_div_mul_log_le (k := Sht.consts (matrices L) n)
          ((over_top.2 ne).pow p) ht) h
    · intro o A t ht
      have z : IsSquare y x := ⟨s,fun C A γ => o C A γ⟩
      simpa using z.rawHull_eq ht (show legFunctions (matrices L) n (⊤ : (Sht (matrices L) n).Sub Unit) from Class.top _) A
  constructor
  · intro q
    exact ⟨q.same,(test q.same).mp (fun C A γ => q.le C A γ)⟩
  · rintro ⟨s,h⟩
    exact ⟨s,fun C A γ => (test s).mpr h C A γ⟩

#print axioms isSquare_iff_area
#check isSquare_iff_area
end OneSidedProductNotes
end
