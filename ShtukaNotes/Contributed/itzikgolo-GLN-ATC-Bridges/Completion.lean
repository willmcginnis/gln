/- בס״ד
   Local-to-global comparison of the two zero clauses with matched Euler data.
   Lean 4.34.1. Apache-2.0. No global Langlands or RH theorem as an input.
-/
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Filter Topology Complex
noncomputable section
namespace MatchEuler
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {ι : Type*} {D : ℂ → ι → ℂ} {E H L : ℂ → ℂ} {k : ℂ → ℤ}

/-- Index by the good places, e.g. the subtype v ∉ S. D is the inverse local factor. -/
def Euler (D : ℂ → ι → ℂ) (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → (∀ i, D s i ≠ 0) ∧ L s ≠ 0 ∧ HasProd (fun i => (D s i)⁻¹) (L s)

def Orders (L : ℂ → ℂ) (k : ℂ → ℤ) : Prop :=
  ∀ s, ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧
    ∀ᶠ z in 𝓝 s, L z = (z-s) ^ k s * g z

def IncompleteRH (D : ℂ → ι → ℂ) : Prop :=
  ∃ (L : ℂ → ℂ) (k : ℂ → ℤ), Euler D L ∧ Orders L k ∧
    (∀ s : ℂ, 0 < s.re → 0 < k s → s.re = 1/2) ∧
    (∀ s : ℂ, 0 < s.re → k s < 0 → s.re = 1 ∧ k s = -1)

def CompletedZeros (E : ℂ → ℂ) : Prop := ∀ s, E s = 0 → s.re = 1/2

/-- H includes the clearing polynomial, infinite factors, and restored bad factors.
    Only its divisor in the positive half-plane is controlled. -/
structure Matching (D : ℂ → ι → ℂ) (E H : ℂ → ℂ) : Prop where
  entire : ∀ s, AnalyticAt ℂ E s
  outside : ∀ s : ℂ, s.re ≤ 0 ∨ 1 ≤ s.re → E s ≠ 0
  mero : MeromorphicOn H Set.univ
  right : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ H s ∧ H s ≠ 0
  edge : ∀ s : ℂ, 0 < s.re → meromorphicOrderAt H s = 0 ∨
    s.re = 1 ∧ meromorphicOrderAt H s = 1
  product : ∀ s : ℂ, 1 < s.re → (∀ i, D s i ≠ 0) ∧
    ∃ x : ℂ, x ≠ 0 ∧ HasProd (fun i => (D s i)⁻¹) x ∧ E s = H s * x

lemma Orders.nf (o : Orders L k) (s : ℂ) : MeromorphicNFAt L s := by
  obtain ⟨g,a,n,e⟩ := o s
  exact .inr ⟨k s,g,a,n,e⟩

lemma Orders.order (o : Orders L k) (s : ℂ) : meromorphicOrderAt L s = (k s : WithTop ℤ) := by
  obtain ⟨g,a,n,e⟩ := o s
  exact (meromorphicOrderAt_eq_int_iff (o.nf s).meromorphicAt).mpr
    ⟨g,a,n,e.filter_mono nhdsWithin_le_nhds⟩

namespace Matching
variable (m : Matching D E H)
include m

lemma merE : MeromorphicOn E Set.univ := fun s _ => (m.entire s).meromorphicAt

/-- Construct an actual globally normalized witness, including the value at a pole. -/
theorem normalized : ∃ (L : ℂ → ℂ) (k : ℂ → ℤ), Euler D L ∧ Orders L k := by
  let f := E / H
  let Q := toMeromorphicNFOn f Set.univ
  have mer : MeromorphicOn f Set.univ := m.merE.div m.mero
  have nf : ∀ s, MeromorphicNFAt Q s :=
    fun s => meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ s)
  have eu : Euler D Q := by
    intro s hs
    obtain ⟨nz,x,n,p,e⟩ := m.product s hs
    obtain ⟨a,b⟩ := m.right s hs
    have ha : AnalyticAt ℂ f s := (m.entire s).div a b
    have val : Q s = x := by
      unfold Q
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt mer (Set.mem_univ s),
        (toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt)]
      change E s / H s = x
      rw [e,mul_div_cancel_left₀ _ b]
    rw [val]; exact ⟨nz,n,p⟩
  have mq : MeromorphicOn Q Set.univ := fun x _ => (nf x).meromorphicAt
  have ht : meromorphicOrderAt Q 2 = 0 :=
    (nf 2).meromorphicOrderAt_eq_zero_iff.mpr (eu 2 (by norm_num)).2.1
  have rep (s : ℂ) : ∃ n : ℤ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧
      ∀ᶠ z in 𝓝 s, Q z = (z-s)^n * g z := by
    rcases nf s with z|fac
    · have top : meromorphicOrderAt Q s = ⊤ :=
        meromorphicOrderAt_eq_top_iff.mpr (z.filter_mono nhdsWithin_le_nhds)
      have bad := mq.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
        (Set.mem_univ s) (Set.mem_univ 2) top
      rw [ht] at bad; simp at bad
    · exact fac
  exact ⟨Q,fun s => (rep s).choose,eu,fun s => (rep s).choose_spec⟩

/-- Uniqueness from the right half-plane. No equality of arbitrary point values
    of meromorphic functions at their poles is used. -/
theorem order_identity (eu : Euler D L) (o : Orders L k) (s : ℂ) :
    meromorphicOrderAt E s = meromorphicOrderAt H s + (k s : WithTop ℤ) := by
  have ml : MeromorphicOn L Set.univ := fun z _ => (o.nf z).meromorphicAt
  have md := m.merE.sub (m.mero.mul ml)
  have top : meromorphicOrderAt (E - H * L) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have right : ∀ᶠ z : ℂ in 𝓝[≠] (2:ℂ), 1 < z.re :=
      (Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))).filter_mono nhdsWithin_le_nhds
    filter_upwards [right] with z hz
    obtain ⟨_,x,_,p,e⟩ := m.product z hz
    exact sub_eq_zero.mpr (e.trans (congrArg (H z * ·) (p.unique (eu z hz).2.2)))
  have at_s := md.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ (2:ℂ)) (Set.mem_univ s) top
  have eq : E =ᶠ[𝓝[≠] s] H*L := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp at_s] with z hz
    exact sub_eq_zero.mp hz
  rw [meromorphicOrderAt_congr eq,meromorphicOrderAt_mul (m.mero s (Set.mem_univ s))
    (o.nf s).meromorphicAt,o.order]

theorem signs (eu : Euler D L) (o : Orders L k) (s : ℂ) (hs : 0 < s.re) :
    (E s = 0 ↔ 0 < k s) ∧ (k s < 0 → s.re = 1 ∧ k s = -1) := by
  have e := m.order_identity eu o s
  have nz := (m.entire s).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff
  rcases m.edge s hs with h|⟨edge,h⟩
  · rw [h,zero_add] at e
    have hn := (m.entire s).meromorphicOrderAt_nonneg
    rw [e] at hn
    have hn' : 0 ≤ k s := by exact_mod_cast hn
    rw [e] at nz
    have eq : k s = 0 ↔ E s ≠ 0 := by simpa using nz
    exact ⟨⟨fun z => lt_of_le_of_ne hn' (fun u => (eq.mp u.symm) z),
      fun p => by_contra fun n => p.ne' (eq.mpr n)⟩, fun n => (n.not_ge hn').elim⟩
  · have a := m.outside s (.inr edge.ge)
    rw [nz.mpr a,h] at e
    have sum : (0 : ℤ) = 1 + k s := by exact_mod_cast e
    have pole : k s = -1 := by omega
    exact ⟨iff_of_false a (by omega),fun _ => ⟨edge,pole⟩⟩

theorem iff_zero_clause : IncompleteRH D ↔ CompletedZeros E := by
  constructor
  · rintro ⟨L,k,eu,o,line,_⟩ s z
    have hs : 0 < s.re := lt_of_not_ge fun a => m.outside s (.inl a) z
    exact line s hs ((m.signs eu o s hs).1.mp z)
  · intro line
    obtain ⟨L,k,eu,o⟩ := m.normalized
    exact ⟨L,k,eu,o,fun s hs p => line s ((m.signs eu o s hs).1.mpr p),
      fun s hs => (m.signs eu o s hs).2⟩
end Matching

/-- Restoring one tempered inverse Satake factor creates no positive-half-plane zero. -/
lemma factor_ne {q : ℝ} {a s : ℂ} (hq : 1 < q) (ha : ‖a‖ ≤ 1) (hs : 0 < s.re) :
    1 - a * (q : ℂ)^(-s) ≠ 0 := by
  have hp : 0 < q := zero_lt_one.trans hq
  have low : ‖a * (q : ℂ)^(-s)‖ < 1 := by
    rw [norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha) ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp,neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hs)
  intro e
  rw [← sub_eq_zero.mp e,norm_one] at low
  exact (lt_irrefl _) low

end MatchEuler
#print axioms MatchEuler.Matching.iff_zero_clause
#print axioms MatchEuler.factor_ne
