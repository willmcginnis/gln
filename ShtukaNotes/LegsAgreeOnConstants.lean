import ShtukaNotes.LegsProduct
import GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.FlowRescalesDivisor

/-!
Notes file of this folder (ShtukaNotes), added 2027-01-01. Compiled at gln 9924a353 (Lean 4.34.1); the axiom
reports list only `propext`, `Classical.choice`, `Quot.sound`. Posted in a comment on upstream issue 277.
-/

/-! What the leg flow fixes at every time is a constant. So, with `agree_iff_fixed` and `agree_const` of
`LegsProduct.lean`, the two legs agree exactly on the constants. -/

namespace LegsAgreeOnConstants
open LegsProductNotes FormsAsCovers.Blur.Dense Grand GaussianFoundations Far Filter Topology

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]

/-- A member of the closure field that the flow fixes at every time is neutral (a bundle of height zero). -/
theorem neutral_of_frob_fixed {Z : L.Sub ι} (z : intClosure L Z) (fz : ∀ u : ℝ, frob L u Z = Z) : Neutral Z := by
  have all : ∀ c : ℝ, 0 < c → Bdl Z ∧ ht Z ≤ c := by
    intro c cpos
    have cl : IsClosed {X : L.Sub ι | Bdl X ∧ ht X ≤ c} := Degrees.closed c
    refine cl.closure_subset (Metric.mem_closure_iff.2 fun ε εpos => ?_)
    obtain ⟨B, ⟨iB, bB⟩, d⟩ := FormsAsCovers.Graph.Base.exists_subbundle_dist_lt z εpos
    have h0 : 0 ≤ ht B := ht_nonneg bB
    set u : ℝ := Real.log (c / (ht B + 1)) with hu
    have eu : Real.exp u = c / (ht B + 1) := Real.exp_log (by positivity)
    obtain ⟨bb, hb⟩ := bdl_frob_and_ht_frob_eq iB bB u
    refine ⟨frob L u B, ⟨bb, ?_⟩, ?_⟩
    · rw [hb, eu, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    · have := (frob L u).toPartialRankEmbedding.dist_eq z iB
      rw [← fz u]
      exact this.trans_lt d
  have b : Bdl Z := (all 1 one_pos).1
  refine ⟨b, le_antisymm ?_ (ht_nonneg b)⟩
  exact le_of_forall_pos_le_add fun c cpos => by simpa using (all c cpos).2

/-- A member of the leg field fixed by `legFrob` at every time comes from the constants. -/
theorem fixed_is_constant (X : (LegObj L n).Sub ι) (h : ∀ u : ℝ, legFrob L n u X = X) :
    ∃ C : (Const L).Sub ι, (legField L n).incl X = (Integers.constants L).incl C := by
  have z := legField_le_closure L n ((legField L n).incl_mem X)
  have nz : Neutral ((legField L n).incl X) := neutral_of_frob_fixed z fun u => by rw [← incl_legFrob, h u]
  obtain ⟨C, e⟩ := (Integers.constants L).exists_incl (show Integers.constants L _ from nz)
  exact ⟨C, e.symm⟩

/-- The two legs agree at `X` exactly when `X` comes from the constants. -/
theorem agree_iff_constant (X : (LegObj L n).Sub ι) :
    legFst L n X = legSnd L n X ↔ ∃ C : (Const L).Sub ι, (legField L n).incl X = (Integers.constants L).incl C :=
  ⟨fun a => fixed_is_constant X ((agree_iff_fixed X).1 a), fun ⟨C, e⟩ => agree_const C X e⟩

end LegsAgreeOnConstants

#print axioms LegsAgreeOnConstants.neutral_of_frob_fixed
#print axioms LegsAgreeOnConstants.fixed_is_constant
#print axioms LegsAgreeOnConstants.agree_iff_constant
