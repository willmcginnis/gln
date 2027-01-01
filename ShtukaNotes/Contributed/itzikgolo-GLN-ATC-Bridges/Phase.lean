/- בס״ד
   Phase detection at one and two independent coordinates. Apache-2.0.
-/
import ReturnKernel
noncomputable section
open Filter Topology Real
namespace PrimeReturn
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev P := Nat.Primes

/-- Tests may vary with the prime, including the two independent winding numbers. -/
structure Test where
  s : P → ℝ
  t : P → ℝ
  j : P → ℕ
  k : P → ℕ
  r : P → ℝ
  bound : ∃ R : ℝ, ∀ᶠ p in cofinite, |s p - t p| ≤ R
  shallow : ∀ h : ℝ, 0 < h → ∀ᶠ p in cofinite,
    0 < r p ∧ r p ≤ h * exp (min (s p) (t p)) * log p

def Test.res (T : Test) (p : P) : ℝ := T.s p - T.t p

namespace Model
variable (M : Model)
def readout (T : Test) (p : P) : ℝ :=
  M.D p (T.r p) (T.s p + T.j p * log p) (T.t p + T.k p * log p)

def profile (x : ℝ) := M.d x 0

structure Separates : Prop where
  cont : Continuous M.profile
  zero : M.profile 0 = 0
  pos : ∀ x, x ≠ 0 → 0 < M.profile x

theorem tracks (T : Test) :
    Tendsto (fun p => M.readout T p - M.profile (T.res p)) cofinite (𝓝 0) := by
  obtain ⟨R, hR⟩ := T.bound
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨h,hh,good⟩ := M.recovers R ε he
  filter_upwards [hR, T.shallow h hh, good] with p hR' dep bound
  rw [Real.dist_eq, sub_zero]
  have e : M.profile (T.res p) = M.d (T.s p) (T.t p) := by
    rw [profile,Test.res,← M.shift _ _ (T.t p),sub_add_cancel,zero_add]
  rw [e]; exact bound _ _ hR' (T.j p) (T.k p) _ dep.1 dep.2

/-- Positive separation on an annulus is used only in the converse. -/
lemma separates_away (sep : M.Separates) (R ε : ℝ) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : ℝ, |x| ≤ R → ε ≤ |x| → b ≤ M.profile x := by
  let K := Set.Icc (-R) R ∩ {x : ℝ | ε ≤ |x|}
  have compact : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  by_cases h : K.Nonempty
  · obtain ⟨x,hx,minimal⟩ := compact.exists_isMinOn h sep.cont.continuousOn
    have ne : x ≠ 0 := fun e => by
      have v : ε ≤ |x| := hx.2
      rw [e,abs_zero] at v
      exact he.not_ge v
    exact ⟨_,sep.pos x ne,fun y l u => minimal (show y ∈ K from ⟨abs_le.mp l,u⟩)⟩
  · exact ⟨1,one_pos,fun x l u => False.elim (h ⟨x,abs_le.mp l,u⟩)⟩

theorem detects (sep : M.Separates) (T : Test) :
    Tendsto (M.readout T) cofinite (𝓝 0) ↔ Tendsto T.res cofinite (𝓝 0) := by
  have tr := M.tracks T
  constructor
  · intro h
    have lim : Tendsto (fun p => M.profile (T.res p)) cofinite (𝓝 0) := by
      simpa only [sub_sub_cancel,sub_zero] using h.sub tr
    obtain ⟨R,hR⟩ := T.bound
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨b,hb,low⟩ := M.separates_away sep R ε he
    filter_upwards [hR,lim.eventually_lt_const hb] with p hp hp'
    rw [Real.dist_eq,sub_zero]
    exact lt_of_not_ge fun ge => hp'.not_ge (low (T.res p) hp ge)
  · intro h
    have lim : Tendsto (fun p => M.profile (T.res p)) cofinite (𝓝 0) :=
      sep.zero ▸ (sep.cont.tendsto 0).comp h
    simpa only [sub_add_cancel,zero_add] using tr.add lim

/-- The product readout uses two marked rays; no height on the ambient product
    is assumed. This is the l¹ norm of the two signed measurements. -/
def joint (A B : Test) (p : P) := |M.readout A p| + |M.readout B p|

theorem detects_both (sep : M.Separates) (A B : Test) :
    Tendsto (M.joint A B) cofinite (𝓝 0) ↔
    Tendsto A.res cofinite (𝓝 0) ∧ Tendsto B.res cofinite (𝓝 0) := by
  rw [← M.detects sep A, ← M.detects sep B]
  constructor
  · intro h
    have pick (T : Test) (l : ∀ p, |M.readout T p| ≤ M.joint A B p) :
        Tendsto (M.readout T) cofinite (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε he => ?_
      filter_upwards [h.eventually_lt_const he] with p small
      rw [Real.dist_eq,sub_zero]; exact (l p).trans_lt small
    exact ⟨pick A (fun _ => le_add_of_nonneg_right (abs_nonneg _)),
      pick B (fun _ => le_add_of_nonneg_left (abs_nonneg _))⟩
  · rintro ⟨a,b⟩
    unfold joint
    simpa only [joint,abs_zero,add_zero] using a.abs.add b.abs

end Model
end PrimeReturn
#print axioms PrimeReturn.Model.detects_both
