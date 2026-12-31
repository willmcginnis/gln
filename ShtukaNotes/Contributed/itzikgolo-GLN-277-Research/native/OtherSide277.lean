import ShtukaNotes.OneSidedGeneric
import GaussianModel.FormsAsCovers.ShtukaSquare.Density.GeometricallyIrreducible

/-!
SPDX-License-Identifier: Apache-2.0
AI-assisted add-on for constantterm/gln #277, for independent testing.
The project imports are required. This file is separate from the local grouped checks.
GLN 9924a353 and willmcginnis/gln ShtukaNotes 2562e873.
Adapted from GLN GeometricallyIrreducible.lean, especially lines 10–51, 69–107 and 115–136,
and MaassForms/Variety/Systems.lean lines 48–49 and 176–192.
The point-data pair replaces the orbit. See the accompanying mathematical argument.
-/

set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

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

/-- One-sided finite satisfiability beats arbitrary other pairs up to a hull error. -/
theorem direct_hull
    (agree : ∀ K : S.Sub Unit, k K → f K = g K)
    (test : ∀ (Z : S.Sub Unit) {B K : S.Sub Unit} {b Λ : ℝ},
      (∀ T : S.Sub Unit, k T → exc T K ≤ b + Λ * exc T B) →
      exc (f Z) (g K) ≤ b + Λ * exc (f Z) (g B))
    (same : ∀ K : S.Sub Unit, k K → y K = x K) (C A : S.Sub Unit) {Λ : ℝ} (p : 0 < Λ) :
    exc (x C) (y A) ≤ Λ * exc (f C) (g A) + Λ⁻¹ * atTopHull k Λ A := by
  let m := atTopHull k Λ A
  have nn : 0 < 1 + Λ⁻¹ := by positivity
  suffices (exc (x C) (y A) - Λ * exc (f C) (g A) + m) / (1 + Λ⁻¹) ≤ m by
    rw [div_le_iff₀ nn] at this
    change _ ≤ _ + _ * m
    linarith
  have : Nonempty {K : S.Sub Unit // k K} := ⟨⟨⊤, k.top⟩⟩
  refine le_ciInf fun ⟨K, hk⟩ => (div_le_iff₀ nn).2 ?_
  have h : exc (f C) (g K) ≤ (exc ⊤ K + Λ * exc K A - m) + Λ * exc (f C) (g A) := by
    refine test C ?_
    intro T ht
    have u : m ≤ exc ⊤ (T ⊔ K) + Λ * exc (T ⊔ K) A := by
      refine ciInf_le (f := fun K : {K : S.Sub Unit // k K} => exc ⊤ K.1 + Λ * exc K.1 A)
        ?_ ⟨T ⊔ K, k.toClass.sup ht hk⟩
      exact ⟨0, by rintro _ ⟨V, rfl⟩; exact add_nonneg (exc_nonneg ..) (mul_nonneg p.le (exc_nonneg ..))⟩
    have e : exc ⊤ K = exc ⊤ (T ⊔ K) + exc T K := by simp [exc]
    have w : exc (T ⊔ K) A ≤ exc T A + exc K A := by
      linarith [Super.excess_submodular₃ T K A, exc_nonneg (T ⊓ K) A]
    linarith [mul_le_mul_of_nonneg_left w p.le]
  have t : exc (x C) (y A) ≤ exc C K + exc K A :=
    (excess_triangle₄ _ (x K) _).trans (add_le_add (by simp) (by simp [← same K hk]))
  rw [← agree K hk] at h
  have e : exc (f C) (f K) = exc C K := by simp
  rw [e] at h
  change exc (x C) (y A) - Λ * exc (f C) (g A) + m ≤ (exc ⊤ K + Λ * exc K A) * (1 + Λ⁻¹)
  linarith [mul_nonneg (inv_pos.2 p).le (exc_nonneg ⊤ K), inv_mul_cancel_left₀ p.ne' (exc K A)]

#print axioms direct_hull
#check direct_hull
end OneSidedProductNotes
end

noncomputable section
namespace OneSidedProductNotes
open GaussianFoundations GaussianFoundations.Galois Filter Real Set
open Amplify277 (successes)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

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

variable {S Ω Ω' : Lin} [Tensor S] [Tensor Ω] [Tensor Ω']
  {k : SubField S} {f g : SitedFieldEmbedding S Ω} {x y : SitedFieldEmbedding S Ω'}

/-- Coding identities and eventual entropy estimate at a single pair. -/
def GrowthCodes (k : SubField S) (f g : SitedFieldEmbedding S Ω) (x y : SitedFieldEmbedding S Ω')
    (C A : S.Sub Unit) : Prop :=
    ∀ a b : ℝ, exc (f C) (g A) = exc ⊤ A * a → exc (x C) (y A) = exc ⊤ A * b →
      ∀ l : ℝ, 0 < l → ∃ (B : ℕ → S.Sub Unit) (Z : ℕ → ℝ → S.Sub Unit) (e c : ℝ),
        (∀ᶠ p : ℕ in atTop,
          atTopHull k (exp (p * l)) (B p) / (exp (p * l) * exc ⊤ A ^ p) * (p * l)
            ≤ e * log p + c + 2) ∧
        (∀ p t, exc (f (Z p t)) (g (B p)) = exc ⊤ A ^ p * successes a p t) ∧
        (∀ p t, exc (x (Z p t)) (y (B p)) = exc ⊤ A ^ p * successes b p t)

theorem maximal_unit
    (agree : ∀ K : S.Sub Unit, k K → f K = g K)
    (test : ∀ (Z : S.Sub Unit) {B K : S.Sub Unit} {b Λ : ℝ},
      (∀ T : S.Sub Unit, k T → exc T K ≤ b + Λ * exc T B) →
      exc (f Z) (g K) ≤ b + Λ * exc (f Z) (g B))
    (same : ∀ K : S.Sub Unit, k K → y K = x K) (C A : S.Sub Unit)
    (codes : GrowthCodes k f g x y C A) :
    exc (x C) (y A) ≤ exc (f C) (g A) := by
  have top {T : Lin} [Tensor T] (X) (z : SitedFieldEmbedding S T) :
      exc X (z A) ≤ exc ⊤ A := (excess_mono₃ le_top le_rfl).trans (by simp [exc])
  by_cases h : 0 < exc ⊤ A
  case neg => exact (top (x C) y).trans ((not_lt.mp h).trans (exc_nonneg ..))
  have share {T : Lin} [Tensor T] (X) (z : SitedFieldEmbedding S T) :
      ∃ s ∈ Icc (0 : ℝ) 1, exc X (z A) = exc ⊤ A * s :=
    ⟨_, ⟨div_nonneg (exc_nonneg ..) h.le, (div_le_one h).2 (top X z)⟩,
      (mul_div_cancel₀ _ h.ne').symm⟩
  obtain ⟨a,ha,ea⟩ := share (f C) g
  obtain ⟨b,hb,eb⟩ := share (x C) y
  rw [ea, eb]
  refine mul_le_mul_of_nonneg_left (Amplify277.compare ha hb ?_) h.le
  intro l hl
  obtain ⟨B,Z,e,c,growth,small,big⟩ := codes a b ea eb l hl
  have eventual := entropy_tail
    (H := fun p => atTopHull k (exp (p * l)) (B p) / (exp (p * l) * exc ⊤ A ^ p))
    (e := e) (c := c) hl growth
  filter_upwards [eventual] with p few
  change atTopHull k (exp (p * l)) (B p) / (exp (p * l) * exc ⊤ A ^ p) ≤ 1 / 2 at few
  intro t
  have hmain := direct_hull agree test same (Z p t) (B p) (exp_pos (p * l))
  rw [big, small] at hmain
  have pos := pow_pos h p
  have err : (exp (p * l))⁻¹ * atTopHull k (exp (p * l)) (B p) ≤ exc ⊤ A ^ p * (1 / 2) := by
    rw [← div_eq_inv_mul, div_le_iff₀ (exp_pos _)]
    rw [div_le_iff₀ (mul_pos (exp_pos _) pos)] at few
    exact few.trans_eq (by ring)
  refine le_of_mul_le_mul_left ?_ pos
  linarith
#print axioms maximal_unit
#check maximal_unit

/-- No tameness assumption on the first entry is needed. -/
theorem maximal_all
    (agree : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : S.Sub ι⦄, k X → f X = g X)
    (test : ∀ (Z : S.Sub Unit) {B K : S.Sub Unit} {b Λ : ℝ},
      (∀ T : S.Sub Unit, k T → exc T K ≤ b + Λ * exc T B) →
      exc (f Z) (g K) ≤ b + Λ * exc (f Z) (g B))
    (same : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : S.Sub ι⦄, k X → y X = x X)
    (packings : k.HasPackings)
    (tame : Set (S.Sub Unit)) (dense : Dense tame)
    (codes : ∀ C A, A ∈ tame → A ≠ ⊤ → GrowthCodes k f g x y C A)
    {ι : Type} [Finite ι] (C A : S.Sub ι) :
    exc (x C) (y A) ≤ exc (f C) (g A) := by
  have unit (C A : S.Sub Unit) :
      exc (x C) (y A) ≤ exc (f C) (g A) := by
    refine le_of_forall_pos_le_add fun ε p => ?_
    obtain ⟨B, good, d⟩ := dense.exists_dist_lt A (half_pos p)
    have move {T : Lin} [Tensor T] (X) (z : SitedFieldEmbedding S T) (A B : S.Sub Unit) :
        exc X (z B) ≤ exc X (z A) + dist A B :=
      (excess_triangle₄ _ (z A) _).trans (by simpa using excess_le_dist₂ A B)
    suffices exc (x C) (y B) ≤ exc (f C) (g A) + ε / 2 by
      linarith [move (x C) y B A, dist_comm A B]
    obtain rfl | ne := eq_or_ne B ⊤
    · rw [excess_eq_zero₂.2 (by simp)]
      exact add_nonneg (exc_nonneg ..) (half_pos p).le
    exact (maximal_unit (k := k) (f := f) (g := g) (x := x) (y := y)
      (fun _ m => agree m) test (fun _ m => same m) C B (codes C B good ne)).trans
        ((move (f C) g A B).trans (add_le_add le_rfl d.le))
  cases isEmpty_or_nonempty ι
  · exact (excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simp))
  obtain ⟨U, c, oC, oA⟩ := Site.exists_large ((eventually_on C).and (eventually_on A))
  obtain ⟨Φ, packs, m, o⟩ := Class.Ample.exists_packing (P := k.toClass)
    ⟨⟨SubField.closed _, SubField.perm_mem _⟩, packings⟩ ι c
  have z : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  have key {T : Lin} [Tensor T] (x y : SitedFieldEmbedding S T) (e : y Φ = x Φ) :
      exc (x (pack Φ C)) (y (pack Φ A)) = exc (x C) (y A) / Nat.card ι := by
    rw [Hom.map_pack, Hom.map_pack, e]
    exact (packs.hom x.toHom).excess_pack_eq_div_card ⟨U, x.on oC, x.on o⟩ ⟨U, y.on oA, x.on o⟩
  rw [← div_le_div_iff_of_pos_right z, ← key x y (same m), ← key f g (agree m).symm]
  exact unit _ _

#print axioms maximal_all
#check maximal_all
end OneSidedProductNotes
end

noncomputable section


/-!
AI-assisted native add-on for constantterm/gln #277.
Target: willmcginnis/gln ShtukaNotes at 2562e873cf8eb413466d36b07b0b165e3524d13c.
SPDX-License-Identifier: Apache-2.0

The only point-data input needed here is the construction of the two
embeddings. No exchange of iterated limits is assumed.
-/

namespace OneSidedProductNotes
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000

variable {S K : Lin} [Tensor S] [Tensor K] {c : SitedFieldEmbedding K S}

/-- Transfer an affine bound tested on constants to the mixed pair.
No sign assumption on either coefficient is needed. -/
theorem exc_transfer (D : PointData c) (Z : S.Sub Unit) {B K' : S.Sub Unit} {b Λ : ℝ}
    (h : ∀ C : K.Sub Unit, exc (c C) K' ≤ b + Λ * exc (c C) B) :
    exc (gFst D Z) (gSnd D K') ≤ b + Λ * exc (gFst D Z) (gSnd D B) := by
  obtain ⟨Y, hY, e⟩ := exists_ultralimit_eq (D.σ Z)
  letI : HasLim Y := hY
  letI : HasLim (fun i => c (Y i)) := HasLim.fEmb (X := Y) (K' := fun _ : D.I => S) (fun _ => c)
  have first : gFst D Z = ulim D.𝒰 (fun i => c (Y i)) := by
    simp only [gFst, SitedFieldEmbedding.comp_apply, ← e, SitedFieldEmbedding.uprod_ultralimit]
  have lim (T : S.Sub Unit) :
      Tendsto (fun i => exc (c (Y i)) T) D.𝒰 (𝓝 (exc (gFst D Z) (gSnd D T))) := by
    rw [first, gSnd, ← ulim_const_eq_ultrapowerDiagonal]
    exact tendsto_exc_ultralimit D.𝒰 (fun i => c (Y i)) (fun _ => T)
  exact le_of_tendsto_of_tendsto' (lim K') (((lim B).const_mul Λ).const_add b)
    (fun i => h (Y i))

#print axioms exc_transfer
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

theorem exists_codes (C A : Ω.Sub Unit) (p : ℕ) : ∃ (B : Ω.Sub Unit) (Z : ℝ → Ω.Sub Unit) (S : Set Site), S.Countable ∧ On S B ∧ (∀ t, On S (Z t)) ∧ Antitone Z ∧
    DisjointPower A p B ∧ ∀ {Ω' : Lin} [Tensor Ω'] (x y : SitedFieldEmbedding Ω Ω') {s}, exc (x C) (y A) = exc ⊤ A * s → ∀ t, exc (x (Z t)) (y B) = exc ⊤ A ^ p * successes s p t := by
  induction p with
  | zero =>
    refine ⟨⊥, fun t => if t ≤ 0 then ⊤ else ⊥, ∅, countable_empty, by simp, fun t => ?_, fun s t l => ?_, rfl, fun x y s _ t => ?_⟩ <;> simp only [successes] <;> split_ifs <;>
      first | (exfalso; linarith) | simp [exc]
  | succ p ih =>
    obtain ⟨B, Z, S, c, oB, oZ, anti, e, h⟩ := ih
    obtain ⟨T, c', oC, oA⟩ := exists_sites C A
    obtain ⟨g, d⟩ := Site.exists_disjoint c' c
    replace oC := On.image oC g; replace oA := On.image oA g
    have left {X : Ω.Sub Unit} (o : On S X) : On (S ∪ g '' T) X := On.mono o subset_union_left
    have right {X : Ω.Sub Unit} (o : On (g '' T) X) : On (S ∪ g '' T) X := On.mono o subset_union_right
    refine ⟨B ⊔ perm g A, fun t => Z t ⊔ Z (t - 1) ⊓ perm g C, _, c.union (c'.image g), Class.sup _ (left oB) (right oA),
      fun t => Class.sup _ (left (oZ _)) (Class.inf _ (left (oZ _)) (right oC)), fun s t l => sup_le_sup (anti l) (inf_le_inf_right _ (anti (by linarith))), ?_, fun {Ω'} _ x y s k t => ?_⟩
    · exact ⟨B, g, S, e, oB, On.compl oA d, rfl⟩
    have mul {N A' : Ω'.Sub Unit} {C} (n : On S N) (a : On S A') (o : On Sᶜ (perm g C)) : exc (N ⊓ x (perm g C)) (A' ⊔ y (perm g A)) = exc N A' * exc (x C) (y A) := by
      rw [excess_inf_sup_of_on_compl₂ n a (x.on o) (y.on (On.compl oA d))]; simp
    have u := mul (C := ⊤) (x.on (oZ t)) (y.on oB) (by simp)
    have v := mul (x.on (oZ (t - 1))) (Class.sup _ (x.on (oZ t)) (y.on oB)) (On.compl oC d)
    have split (P Q R : Ω'.Sub Unit) : exc (P ⊔ Q) R = exc P R + exc Q (P ⊔ R) := by simp only [exc, sup_left_comm Q, sup_assoc]; ring
    have w := split (x (Z t)) (x (Z (t - 1))) (y B)
    rw [← x.map_sup, sup_eq_right.2 (anti (by linarith)), h x y k, h x y k, ← sub_eq_iff_eq_add'] at w
    rw [show exc (x ⊤) (y A) = exc ⊤ A by simp [exc], show x (perm g (⊤ : Ω.Sub Unit)) = ⊤ by simp, inf_top_eq] at u
    rw [x.map_sup, x.map_inf, y.map_sup, split, ← sup_assoc, u, v, ← w, k, h x y k, successes]; ring
#print axioms exists_codes

variable {K : Lin} [Tensor K] [Complete K] [Complete Ω] {j : SitedFieldEmbedding K Ω}
    {T : Lin} [Tensor T] {x y : SitedFieldEmbedding Ω T}

/-- Growth of the normalized hull on independent powers, separately for each positive slope. -/
def PowerGrowth (k : SubField Ω) (A : Ω.Sub Unit) : Prop :=
  ∀ l : ℝ, 0 < l → ∃ e c : ℝ, ∀ᶠ p : ℕ in atTop,
    ∀ B, DisjointPower A p B →
      atTopHull k (exp (p * l)) B / (exp (p * l) * exc ⊤ A ^ p) * (p * l)
        ≤ e * log p + c + 2

theorem growthCodes_of_power_growth (D : PointData j)
    (x y : SitedFieldEmbedding Ω T) (C A : Ω.Sub Unit)
    (growth : PowerGrowth j.range A) :
    GrowthCodes j.range (gFst D) (gSnd D) x y C A := by
  intro a b ha hb l hl
  obtain ⟨e, c, h⟩ := growth l hl
  let B := fun p => (exists_codes C A p).choose
  let Z := fun p => (exists_codes C A p).choose_spec.choose
  refine ⟨B, Z, e, c, ?_, ?_, ?_⟩
  · filter_upwards [h] with p hp
    obtain ⟨_, _, _, _, _, pow, _⟩ := (exists_codes C A p).choose_spec.choose_spec
    exact hp (B p) pow
  · intro p t
    obtain ⟨_, _, _, _, _, _, val⟩ := (exists_codes C A p).choose_spec.choose_spec
    exact val (gFst D) (gSnd D) ha t
  · intro p t
    obtain ⟨_, _, _, _, _, _, val⟩ := (exists_codes C A p).choose_spec.choose_spec
    exact val x y hb t

#print axioms growthCodes_of_power_growth

/-- All finite arities. The remaining analytic input is a quantitative
hull bound on a dense set of non-top second arguments. -/
theorem maximal_of_power_growth (D : PointData j)
    (same : ∀ ⦃ι : Type⦄ [Finite ι] ⦃R : Ω.Sub ι⦄, j.range R → y R = x R)
    (packings : j.range.HasPackings)
    (tame : Set (Ω.Sub Unit)) (dense : Dense tame)
    (growth : ∀ A ∈ tame, A ≠ ⊤ → PowerGrowth j.range A)
    {ι : Type} [Finite ι] (C A : Ω.Sub ι) :
    exc (x C) (y A) ≤ exc (gFst D C) (gSnd D A) := by
  have agree : ∀ ⦃ι : Type⦄ [Finite ι] ⦃R : Ω.Sub ι⦄, j.range R → gFst D R = gSnd D R := by
    intro ι _ R m
    obtain ⟨Y, rfl⟩ := j.range_apply.1 m
    exact gFst_const (D := D) Y
  have test : ∀ (Z : Ω.Sub Unit) {B R : Ω.Sub Unit} {r v : ℝ},
      (∀ U : Ω.Sub Unit, j.range U → exc U R ≤ r + v * exc U B) →
      exc (gFst D Z) (gSnd D R) ≤ r + v * exc (gFst D Z) (gSnd D B) := by
    intro Z B R r v h
    exact exc_transfer D Z fun U => h (j U) (j.range_self U)
  refine maximal_all (k := j.range) (f := gFst D) (g := gSnd D) (x := x) (y := y)
    agree test same packings tame dense ?_ C A
  exact fun P Q h ne => growthCodes_of_power_growth D x y P Q (growth Q h ne)

#print axioms maximal_of_power_growth
#check maximal_of_power_growth
end OneSidedProductNotes.Coding
end

noncomputable section
namespace OneSidedProductNotes
open GaussianFoundations GaussianFoundations.Galois
set_option backward.isDefEq.respectTransparency false
namespace Mixed277
open GaussianFoundations GaussianFoundations.Galois
set_option autoImplicit false
set_option maxHeartbeats 3000000

def Atom (S : Lin) : Type 1 := Σ' (ι : Type) (_ : Finite ι), S.Sub ι
instance {S : Lin} (g : Atom S) : Finite g.1 := g.2.1

section
variable {S T Ω V : Lin} [Sited S] [Sited T] [Sited Ω] [Sited V]
    [Complete S] [Complete T] {i : SitedFieldEmbedding S Ω} {j : SitedFieldEmbedding T Ω}
    (gen : i.range ⊔ j.range = ⊤)

include gen in
theorem ext {f f' : SitedFieldEmbedding Ω V}
    (h : f.comp i = f'.comp i) (k : f.comp j = f'.comp j) : f = f' := by
  have e : (⊤ : SubField Ω) ≤ SubField.equalizer f f' := by
    rw [← gen]
    exact sup_le (i.range_le.mpr fun _ _ X => congr($h X))
      (j.range_le.mpr fun _ _ X => congr($k X))
  exact SitedFieldEmbedding.ext fun _ _ X => e (show (⊤ : SubField Ω) X from trivial)

include gen in
/-- A complete target admits the unique simultaneous extension precisely
when all single same-arity intersection ranks are preserved. -/
theorem lift_iff [Complete V] (a : SitedFieldEmbedding S V) (b : SitedFieldEmbedding T V) :
    (∃! f : SitedFieldEmbedding Ω V, f.comp i = a ∧ f.comp j = b) ↔
      ∀ {ι : Type} [Finite ι] (X : S.Sub ι) (Y : T.Sub ι),
        rk (a X ⊓ b Y) = rk (i X ⊓ j Y) := by
  constructor
  · rintro ⟨f, ⟨rfl, rfl⟩, _⟩ ι _ X Y
    rw [SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.comp_apply,
      ← f.map_inf, f.rk_eq]
  intro h
  let A (g : Atom S) := i g.2.2
  let B (g : Atom S) := a g.2.2
  let J := j.toEmb.toPartialRankEmbedding ⊤
  let C := J.range
  let φ : PartialRankEmbedding C V := b.toEmb.compPEmb J.symm
  have jφ {ι : Type} [Finite ι] (Y : T.Sub ι) : φ (j Y) = b Y :=
    congrArg (fun U : T.Sub ι => b U) (J.symm_apply_apply (X := Y) trivial)
  have s : SameRanks φ A B := by
    rintro α _ g _ ⟨Y, _, rfl⟩
    change rk (Lin.Sub.sigma (fun z => a (g z).2.2) ⊓ φ (j Y)) =
      rk (Lin.Sub.sigma (fun z => i (g z).2.2) ⊓ j Y)
    rw [jφ]
    simpa only [Lax.map_sigma] using h (Lin.Sub.sigma fun z => (g z).2.2) Y
  let P := C.span A
  have gi {ι : Type} [f : Finite ι] (X : S.Sub ι) : P (i X) :=
    C.span_self A ⟨ι, f, X⟩
  have gj {ι : Type} [Finite ι] (Y : T.Sub ι) : C (j Y) := ⟨Y, trivial, rfl⟩
  have pp (p : Equiv.Perm Site) : P ≤ P.preimage (perm p).toHom := by
    apply ((C.closed_span A).preimage (perm p)).span_le.mpr
    constructor
    · rintro _ _ _ ⟨Y, _, rfl⟩
      change P (perm p (j Y))
      rw [← j.map_perm]
      exact C.le_span A (gj _)
    · intro g
      change P (perm p (i g.2.2))
      rw [← i.map_perm]
      exact gi _
  let F : SubField Ω := ⟨P, C.closed_span A, fun p _ m => pp p m⟩
  have allF : (⊤ : SubField Ω) ≤ F := by
    rw [← gen]
    exact sup_le (i.range_le.mpr fun _ _ X => gi X) (j.range_le.mpr fun _ _ Y => C.le_span A (gj Y))
  have allP {ι : Type} [Finite ι] (X : Ω.Sub ι) : P X :=
    allF (show (⊤ : SubField Ω) X from trivial)
  have hi {ι : Type} [f : Finite ι] (X : S.Sub ι) : s.extend (i X) = a X := s.extend_gen ⟨ι, f, X⟩
  have hj {ι : Type} [Finite ι] (Y : T.Sub ι) : s.extend (j Y) = b Y :=
    (s.extend_const (gj Y)).trans (jφ Y)
  have comm (p : Equiv.Perm Site) {ι : Type} [Finite ι] (X : Ω.Sub ι) :
      s.extend (perm p X) = perm p (s.extend X) := by
    refine PartialRankEmbedding.ext_span
      (s.extend.comp ((perm p).toPartialRankEmbedding _) fun _ _ _ m => pp p m)
      ((perm p).compPEmb s.extend) ?_ ?_ (allP X)
    · rintro _ _ _ ⟨Y, _, rfl⟩
      change s.extend (perm p (j Y)) = perm p (s.extend (j Y))
      rw [← j.map_perm, hj, hj, b.map_perm]
    · intro g
      change s.extend (perm p (i g.2.2)) = perm p (s.extend (i g.2.2))
      rw [← i.map_perm, hi, hi, a.map_perm]
  let f : SitedFieldEmbedding Ω V :=
    ⟨s.extend.compEmb (.id Ω) (fun _ _ X => allP X), fun p X => comm p X⟩
  have u : f.comp i = a := SitedFieldEmbedding.ext fun _ _ X => hi X
  have v : f.comp j = b := SitedFieldEmbedding.ext fun _ _ Y => hj Y
  exact ⟨f, ⟨u, v⟩, fun _ e => ext gen (e.1.trans u.symm) (e.2.trans v.symm)⟩
end
#print axioms lift_iff
section
variable {S Ω : Lin} [Tensor S] [Tensor Ω] {k : SubField S} {flow : ℝ → SitedFieldEmbedding S S}
    (P : OneSidedFrobeniusSpec S Ω k flow)

def M {ι : Type} [Finite ι] (X Y : S.Sub ι) : ℝ := rk (P.fst X ⊓ P.snd Y)

/-- Right invariance is automatic; it implies no left invariance by itself here. -/
theorem right (u : ℝ) {ι : Type} [Finite ι] (X Y : S.Sub ι) :
    M P X (flow u Y) = M P X Y := by
  unfold M
  calc
    _ = rk (P.φ u (P.fst X ⊓ P.snd Y)) := by rw [(P.φ u).map_inf, P.φ_fst, P.φ_snd]
    _ = _ := (P.φ u).rk_eq _

variable [Complete S] [Complete Ω] (hg : P.Generated)

include hg in
/-- All finite arities matter. There are no tests here on blocks of families. -/
theorem otherSide_iff :
    P.OtherSide ↔ ∀ (u : ℝ) {ι : Type} [Finite ι] (X Y : S.Sub ι),
      M P (flow u X) Y = M P X Y := by
  constructor
  · intro h u ι _ X Y
    obtain ⟨χ, x, y⟩ := h u
    have xx : χ (P.fst X) = P.fst (flow u X) := congr($x X)
    have yy : χ (P.snd Y) = P.snd Y := congr($y Y)
    unfold M
    rw [← xx, ← yy, ← χ.map_inf, χ.rk_eq, yy]
  · intro h u
    exact ((lift_iff (i := P.fst) (j := P.snd) hg (P.fst.comp (flow u)) P.snd).2
      (fun X Y => h u X Y)).exists

def SymmetricMixed : Prop := ∀ {ι : Type} [Finite ι] (X Y : S.Sub ι), M P X Y = M P Y X

include hg in
theorem swap_iff :
    (∃! f : SitedFieldEmbedding Ω Ω, f.comp P.fst = P.snd ∧ f.comp P.snd = P.fst) ↔
      SymmetricMixed P := by
  rw [lift_iff (i := P.fst) (j := P.snd) hg P.snd P.fst]
  constructor
  · intro h ι _ X Y
    unfold M
    rw [inf_comm (P.fst Y)]
    exact (h X Y).symm
  · intro h ι _ X Y
    rw [inf_comm]
    exact h Y X

include hg in
theorem otherSide_of_symmetry (symm : SymmetricMixed P) : P.OtherSide := by
  apply (otherSide_iff P hg).mpr
  intro u ι _ X Y
  exact (symm _ _).trans ((right P u Y X).trans (symm Y X))

end

#print axioms right
#print axioms otherSide_iff
#print axioms swap_iff
#print axioms otherSide_of_symmetry

section
variable {S Ω : Lin} [Tensor S] [Tensor Ω] {k : SubField S} {flow : ℝ → SitedFieldEmbedding S S}
  (P : OneSidedFrobeniusSpec S Ω k flow)

/-- This is precisely the inequality needed from a maximal-excess argument.
It suffices to compare the given pair with its reversal. -/
def SwapBound : Prop := ∀ {ι : Type} [Finite ι] (X Y : S.Sub ι),
  exc (P.snd X) (P.fst Y) ≤ exc (P.fst X) (P.snd Y)

theorem symmetry_iff_bound : SymmetricMixed P ↔ SwapBound P := by
  have eqv {ι : Type} [Finite ι] (X Y : S.Sub ι) :
      exc (P.snd X) (P.fst Y) ≤ exc (P.fst X) (P.snd Y) ↔ M P X Y ≤ M P Y X := by
    unfold M
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, P.snd.rk_eq,
      P.fst.rk_eq, inf_comm (P.snd X), sub_le_sub_iff_left]
  exact ⟨fun h _ _ X Y => (eqv X Y).mpr (h X Y).le,
    fun h _ _ X Y => le_antisymm ((eqv X Y).mp (h X Y)) ((eqv Y X).mp (h Y X))⟩

theorem otherSide_of_maximal [Complete S] [Complete Ω] (hg : P.Generated)
    (h : ∀ (x y : SitedFieldEmbedding S Ω),
       (∀ {ι : Type} [Finite ι] (T : S.Sub ι), k T → x T = y T) →
       ∀ {ι : Type} [Finite ι] (X Y : S.Sub ι), exc (x X) (y Y) ≤ exc (P.fst X) (P.snd Y)) :
    P.OtherSide :=
  otherSide_of_symmetry P hg ((symmetry_iff_bound P).mpr
    (fun X Y => h P.snd P.fst (fun _ m => (P.agree m).symm) X Y))

#print axioms symmetry_iff_bound
#print axioms otherSide_of_maximal
end
section
variable {S Ω : Lin} [Tensor S] [Tensor Ω] {k : SubField S} {flow : ℝ → SitedFieldEmbedding S S}
  (P : OneSidedFrobeniusSpec S Ω k flow) [Complete S] (hg : P.Generated)

include hg in
/-- These pointwise lifts automatically assemble into a commuting action. -/
theorem commuting_action (h : P.OtherSide)
    (zero : ∀ {ι : Type} [Finite ι] (X : S.Sub ι), flow 0 X = X)
    (add : ∀ (u v : ℝ) {ι : Type} [Finite ι] (X : S.Sub ι), flow u (flow v X) = flow (u + v) X) :
    ∃ χ : ℝ → SitedFieldEmbedding Ω Ω,
      (∀ u, (χ u).comp P.fst = P.fst.comp (flow u)) ∧ (∀ u, (χ u).comp P.snd = P.snd) ∧
      χ 0 = .id Ω ∧ (∀ u v, (χ u).comp (χ v) = χ (u + v)) ∧
      (∀ u v, (χ u).comp (P.φ v) = (P.φ v).comp (χ u)) := by
  choose χ a b using h
  have l (u) {ι : Type} [Finite ι] (X : S.Sub ι) : χ u (P.fst X) = P.fst (flow u X) := congr($(a u) X)
  have r (u) {ι : Type} [Finite ι] (X : S.Sub ι) : χ u (P.snd X) = P.snd X := congr($(b u) X)
  refine ⟨χ, a, b, ?_, ?_, ?_⟩
  · apply ext (i := P.fst) (j := P.snd) hg
    · exact SitedFieldEmbedding.ext fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, l, zero, SitedFieldEmbedding.id_apply]
    · exact SitedFieldEmbedding.ext fun _ _ X => r 0 X
  · intro u v
    apply ext (i := P.fst) (j := P.snd) hg
    · exact SitedFieldEmbedding.ext fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, l, add]
    · exact SitedFieldEmbedding.ext fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, r]
  · intro u v
    apply ext (i := P.fst) (j := P.snd) hg
    · exact SitedFieldEmbedding.ext fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, P.φ_fst, l]
    · exact SitedFieldEmbedding.ext fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, P.φ_snd, r]
#print axioms commuting_action
end
end Mixed277
end OneSidedProductNotes
end

noncomputable section
namespace OneSidedProductNotes
open GaussianFoundations GaussianFoundations.Galois
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {K S V : Lin} [Tensor K] [Tensor S] [Tensor V] [Complete K] [Complete S]
    {j : SitedFieldEmbedding K S} {flow : ℝ → SitedFieldEmbedding S S}

/-- The reversed pair is an admissible competitor. By maximality this
gives one inequality, and reversing the input variables gives the other. -/
theorem generic_symmetric_of_power_growth (D : PointData j)
    (packings : j.range.HasPackings)
    (tame : Set (S.Sub Unit)) (dense : Dense tame)
    (growth : ∀ A ∈ tame, A ≠ ⊤ → Coding.PowerGrowth j.range A)
    {ι : Type} [Finite ι] (X Y : S.Sub ι) :
    rk (gFst D X ⊓ gSnd D Y) = rk (gFst D Y ⊓ gSnd D X) := by
  have same : ∀ ⦃α : Type⦄ [Finite α] ⦃R : S.Sub α⦄, j.range R → gFst D R = gSnd D R := by
    intro α _ R m
    obtain ⟨U, rfl⟩ := j.range_apply.1 m
    exact gFst_const (D := D) U
  have bound (C A : S.Sub ι) : rk (gFst D C ⊓ gSnd D A) ≤ rk (gFst D A ⊓ gSnd D C) := by
    have h := Coding.maximal_of_power_growth D (x := gSnd D) (y := gFst D)
      same packings tame dense growth C A
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, (gSnd D).rk_eq,
      (gFst D).rk_eq, inf_comm (gSnd D C), sub_le_sub_iff_left] at h
    exact h
  exact le_antisymm (bound X Y) (bound Y X)

/-- A generated one-sided object embedded over the two canonical copies
of the point-data pair admits both a unique swap and the missing flow. -/
theorem otherSide_of_power_growth [Complete V] (D : PointData j)
    (P : OneSidedFrobeniusSpec S V j.range flow) (hg : P.Generated)
    (u : SitedFieldEmbedding V (GProd D))
    (fst : ∀ {ι : Type} [Finite ι] (X : S.Sub ι), u (P.fst X) = gFst D X)
    (snd : ∀ {ι : Type} [Finite ι] (X : S.Sub ι), u (P.snd X) = gSnd D X)
    (packings : j.range.HasPackings)
    (tame : Set (S.Sub Unit)) (dense : Dense tame)
    (growth : ∀ A ∈ tame, A ≠ ⊤ → Coding.PowerGrowth j.range A) :
    (∃! f : SitedFieldEmbedding V V, f.comp P.fst = P.snd ∧ f.comp P.snd = P.fst) ∧
    P.OtherSide := by
  have symm : Mixed277.SymmetricMixed P := by
    intro ι _ X Y
    have lift (A B : S.Sub ι) : Mixed277.M P A B = rk (gFst D A ⊓ gSnd D B) := by
      unfold Mixed277.M
      rw [← u.rk_eq (P.fst A ⊓ P.snd B), u.map_inf, fst, snd]
    rw [lift, lift]
    exact generic_symmetric_of_power_growth D packings tame dense growth X Y
  exact ⟨(Mixed277.swap_iff P hg).mpr symm, Mixed277.otherSide_of_symmetry P hg symm⟩

#print axioms generic_symmetric_of_power_growth
#print axioms otherSide_of_power_growth
end OneSidedProductNotes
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
namespace OneSidedProductNotes
open GaussianFoundations GaussianFoundations.Galois Maass Real
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
variable {K S V : Lin} [Tensor K] [Tensor S] [Tensor V] [Complete K] [Complete S] [Complete V]
    {j : SitedFieldEmbedding K S} {flow : ℝ → SitedFieldEmbedding S S}

theorem two_flows_of_entropy (D : PointData j)
    (P : OneSidedFrobeniusSpec S V j.range flow) (hg : P.Generated)
    (u : SitedFieldEmbedding V (GProd D))
    (fst : ∀ {ι : Type} [Finite ι] (X : S.Sub ι), u (P.fst X) = gFst D X)
    (snd : ∀ {ι : Type} [Finite ι] (X : S.Sub ι), u (P.snd X) = gSnd D X)
    (packings : j.range.HasPackings)
    (tame : Set (S.Sub Unit)) (dense : Dense tame)
    (entropy : Sys S → ℝ)
    (bound : ∀ A ∈ tame, A ≠ ⊤ → ∀ p : ℕ, ∀ t : ℝ, 0 < t →
      (sys ⊤ A ^ p).hull j.range t / t * log t ≤ entropy (sys ⊤ A ^ p) + 2)
    (growth : ∀ A ∈ tame, A ≠ ⊤ → ∃ e c : ℝ, ∀ p : ℕ, 1 ≤ (p : ℝ) →
      entropy (sys ⊤ A ^ p) ≤ e * log p + c)
    (zero : ∀ {ι : Type} [Finite ι] (X : S.Sub ι), flow 0 X = X)
    (add : ∀ (a b : ℝ) {ι : Type} [Finite ι] (X : S.Sub ι), flow a (flow b X) = flow (a+b) X) :
    (∃! f : SitedFieldEmbedding V V, f.comp P.fst = P.snd ∧ f.comp P.snd = P.fst) ∧
    P.OtherSide ∧
    ∃ χ : ℝ → SitedFieldEmbedding V V,
      (∀ a, (χ a).comp P.fst = P.fst.comp (flow a)) ∧ (∀ a, (χ a).comp P.snd = P.snd) ∧
      χ 0 = .id V ∧ (∀ a b, (χ a).comp (χ b) = χ (a+b)) ∧
      (∀ a b, (χ a).comp (P.φ b) = (P.φ b).comp (χ a)) := by
  have h : ∀ A ∈ tame, A ≠ ⊤ → Coding.PowerGrowth j.range A := by
    intro A hA ne
    obtain ⟨e, c, g⟩ := growth A hA ne
    exact Coding.powerGrowth_of_entropy (ent := entropy) (e := e) (c := c) (bound A hA ne) g
  obtain ⟨swap, other⟩ := otherSide_of_power_growth D P hg u fst snd packings tame dense h
  exact ⟨swap, other, Mixed277.commuting_action P hg other zero add⟩

#print axioms two_flows_of_entropy
#check two_flows_of_entropy
end OneSidedProductNotes
end


-- Native specialization. The hypotheses used by the grouped theorem
-- are furnished by the two imports above. This is the part to test first.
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

theorem sht_swap_and_otherSide277 (D : PointData (Sht.const (matrices L) n)) :
    (∃! f : SitedFieldEmbedding (GProd₀ D) (GProd₀ D),
      f.comp (gFst₀ D) = gSnd₀ D ∧ f.comp (gSnd₀ D) = gFst₀ D) ∧
    (genericSpec₀ (flow := Sht.flow (matrices L) n) (D := D) (sht_fix L n)).OtherSide := by
  let P := genericSpec₀ (flow := Sht.flow (matrices L) n) (D := D) (sht_fix L n)
  have gen : P.Generated := genericSpec₀_generated (flow := Sht.flow (matrices L) n) (D := D) (sht_fix L n)
  have h := two_flows_of_entropy D P gen (gGen D).incl
    (fun X => incl_gFst₀ (D := D) X) (fun X => incl_gSnd₀ (D := D) X)
    (Sht.packings (matrices L) n) _ Sht.dense_tame (ent (Sht.consts (matrices L) n))
    (fun A _ ne p t ht => hull_div_mul_log_le (k := Sht.consts (matrices L) n) ((over_top.2 ne).pow p) ht)
    (fun A a ne => entropyOnPowers277 (Sht.IsTame.grows (L := L) (n := n) ⟨A, ne, a, rfl⟩))
    (sht_zero L n) (sht_add L n)
  exact ⟨h.1, h.2.1⟩

theorem sht_otherSide :
    (spec₀ L n).OtherSide :=
  (sht_swap_and_otherSide277 (shtPoints L n)).2

#print axioms entropyOnPowers277
#print axioms sht_swap_and_otherSide277
#print axioms sht_otherSide
#check sht_otherSide
end OneSidedProductNotes
end
