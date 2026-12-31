/-
A finite sum of means has a canonical supporting flag. Its cuts
maximize every rank-penalized objective. For two independent factors
in the same rank lattice, sums of paired flags give convolution.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors
import Motives.AbelianVarieties.Shtukas.Basic.StepBarycentre

noncomputable section
namespace GaussianFoundations.Flat
open GaussianFoundations.Flag MeasureTheory ProbabilityTheory Set ShtukaTheory.StepDeficit

variable {α β Ω : Type} [Lattice α] [BoundedOrder α] [RankLattice α]
    [Lattice β] [BoundedOrder β] [RankLattice β]
    [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

def sample (y : Ω → Flag α) (i : Ω) := (Fintype.card Ω : ℝ) • y i

def sumBary (y : Ω → Flag α) := bary (uniformOn univ) (sample y)

omit [Nonempty Ω] in
theorem sample_random (y : Ω → Flag α) : Random (uniformOn univ) (sample y) := by
  refine ⟨.of_discrete, ?_⟩
  exact (SimpleFunc.ofFinite (fun i => ‖sample y i‖)).memLp_of_isFiniteMeasure 2 _

theorem sample_integral (y : Ω → Flag α) (z : Flag α) :
    (∫ i, pair (sample y i) z ∂uniformOn univ) = ∑ i, pair (y i) z := by
  have u : uniformOn (univ : Set Ω) =
      (Fintype.card Ω : ENNReal)⁻¹ • Measure.count := by
    ext s
    rw [uniformOn_univ, ENNReal.div_eq_inv_mul, Measure.smul_apply]
    rfl
  rw [u, integral_smul_measure, integral_count]
  have p : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [sample, pair_smul_left _ _ p.le, ← Finset.mul_sum, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, inv_mul_cancel_left₀ p.ne']

theorem call (B : Flag α) (w : ℝ) :
    value B (-w) (B (-w)) = ∫ x, max (x+w) 0 ∂B.law := by
  have z : (0 : Flag α).LawSupportedIn (Icc 0 0) :=
    lawSupportedIn_Icc_iff.mpr ⟨by simp [Flag.zero_apply],
      fun t h => by simp [Flag.zero_apply, h.not_ge]⟩
  have e : ∀ᵐ p ∂joint B 0, p.2 = 0 :=
    ae_snd B 0 (Filter.Eventually.mono z fun _ m => m.2.antisymm m.1)
  rw [value, Motives.RampLaws.meanOn_apply_eq_mul_rk_add_excess,
    add_sub_cancel_left, excess, ← integral_fst B 0 (fun x => max (x+w) 0)]
  exact integral_congr_ae (e.mono fun _ h => by simp [h])

variable [CompleteSpace α] [CompleteSpace β]

theorem sumBary_contacts (y : Ω → Flag α) :
    Contacts (fun z => ∑ i, pair (y i) z) (sumBary y) := by
  have r := sample_random y
  have s : Supports (fun z => ∑ i, pair (y i) z) (sumBary y) := by
    refine ⟨fun z => ?_, ?_⟩
    · rw [← sample_integral]
      exact r.le_pair_bary z
    rw [← sample_integral, pair_self]
    exact r.norm_bary_sq.symm
  exact ⟨s, s.contact Finset.univ (fun _ => 1) y (fun _ => by simp)⟩

theorem sumBary_bound (y : Ω → Flag α) (w : ℝ) (X : α) :
    (∑ i, (y i).meanOn X) + w * rk X ≤ ∫ x, max (x+w) 0 ∂(sumBary y).law := by
  rw [← call]
  refine le_trans ?_ (maximal (sumBary y) (-w) X)
  have h := (sumBary_contacts y).le (ind X)
  simpa only [value, pair_ind, neg_mul, sub_neg_eq_add] using
    add_le_add h (le_refl (w * rk X))

theorem sumBary_optimal (y : Ω → Flag α) (w : ℝ) :
    (∑ i, (y i).meanOn (sumBary y (-w))) + w * rk (sumBary y (-w)) =
      ∫ x, max (x+w) 0 ∂(sumBary y).law := by
  have h := (sumBary_contacts y).step (-w)
  simp only [pair_ind] at h
  rw [← call, value, h, neg_mul, sub_neg_eq_add]

theorem sumBary_map (y : Ω → Flag α) {f : Flag.Map α β} (e : f.IsEmb) :
    sumBary (fun i => (y i).map f) = (sumBary y).map f := by
  unfold sumBary
  rw [← (sample_random y).bary_map e]
  congr 1
  funext i
  simp only [sample, Flag.map_smul]

theorem sumBary_in (y : Ω → Flag α) {P : α → Prop} (lat : IsLat P)
    (c : IsClosed {a | P a}) (a : ∀ i, (y i).In P) : (sumBary y).In P :=
  (sample_random y).bary_in lat c (.of_forall fun i => (a i).smul lat _)

theorem sumBary_conv {P Q : α → Prop} (h : Factors P Q) (y z : Ω → Flag α)
    (a : ∀ i, (y i).In P) (b : ∀ i, (z i).In Q) :
    (sumBary fun i => y i + z i).law = (sumBary y).law ∗ (sumBary z).law := by
  have e : sumBary (fun i => y i + z i) = sumBary y + sumBary z := by
    have p : 0 ≤ (Fintype.card Ω : ℝ) := by positivity
    unfold sumBary
    rw [← h.bary_add (sample_random y) (sample_random z)
      (fun i => (a i).smul h.left _) (fun i => (b i).smul h.right _)]
    congr 1
    funext i
    simp only [sample, Flag.smul_add _ _ p]
  rw [e, law_add, h.joint_eq (sumBary_in y h.left h.closed_left a)
    (sumBary_in z h.right h.closed_right b)]
  rfl

end GaussianFoundations.Flat
