/- בס״ד
   Inverse Satake polynomial, deletion of finitely many places and the simple edge.
   Apache-2.0. The place type and residue size are parameters.
-/
import Completion
open Filter Topology Complex
noncomputable section
namespace MatchEuler
set_option autoImplicit false
set_option maxHeartbeats 900000

def localD (q : ℕ) (α : Multiset ℂ) (s : ℂ) :=
  (α.map fun a => 1 - a * (q : ℂ) ^ (-s)).prod

theorem tempered_ne {q : ℕ} (hq : 1 < q) (α : Multiset ℂ) {s : ℂ} (hs : 0 < s.re)
    (ht : ∀ a ∈ α, ‖a‖ ≤ 1) : localD q α s ≠ 0 := by
  induction α using Multiset.induction_on with
  | empty => simp [localD]
  | cons a α ih =>
    have ne := factor_ne (q := (q : ℝ)) (by exact_mod_cast hq) (ht a (by simp)) hs
    rw [ofReal_natCast] at ne
    simp only [localD, Multiset.map_cons, Multiset.prod_cons]
    exact mul_ne_zero ne (ih (fun b m => ht b (Multiset.mem_cons_of_mem m)))

variable {V : Type*}
def away (q : V → ℕ) (S : Finset V) (α : V → Multiset ℂ)
    (s : ℂ) (v : {v // v ∉ S}) := localD (q v.val) (α v.val) s

/-- OpenAI-style clause before abstracting the good-place subtype. -/
def AtPlaces (q : V → ℕ) (S : Finset V) (α : V → Multiset ℂ) : Prop :=
  ∃ (L : ℂ → ℂ) (k : ℂ → ℤ),
    (∀ s : ℂ, 1 < s.re →
      let D := fun v => ((α v).map fun a => 1 - a * (q v : ℂ) ^ (-s)).prod
      (∀ v ∉ S, D v ≠ 0) ∧ L s ≠ 0 ∧ HasProd (fun v : {v // v ∉ S} => (D v.val)⁻¹) (L s)) ∧
    (∀ s, ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧
      ∀ᶠ z in 𝓝 s, L z = (z-s) ^ k s * g z) ∧
    (∀ s : ℂ, 0 < s.re → 0 < k s → s.re = 1/2) ∧
    (∀ s : ℂ, 0 < s.re → k s < 0 → s.re = 1 ∧ k s = -1)

theorem atPlaces_iff {q : V → ℕ} {S : Finset V} {α : V → Multiset ℂ} {E H : ℂ → ℂ}
    (m : Matching (away q S α) E H) : AtPlaces q S α ↔ CompletedZeros E := by
  rw [← m.iff_zero_clause]
  unfold AtPlaces IncompleteRH Euler Orders
  simp only [Subtype.forall, away, localD]

/-- A single shift in GLn's edge multiset gives exactly one possible simple
    zero of the completion factor on the positive half-plane. -/
theorem edge_pair {a s : ℂ} (ha : a.re = 0) (hs : 0 < s.re)
    {U : ℂ → ℂ} (an : AnalyticAt ℂ U s) (ne : U s ≠ 0) :
    let H := (fun z : ℂ => U z * (z - a)) * (fun z : ℂ => z - (1+a))
    meromorphicOrderAt H s = 0 ∨ s.re = 1 ∧ meromorphicOrderAt H s = 1 := by
  have first : s-a ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h,ha] at hs; exact lt_irrefl _ hs)
  have unit : AnalyticAt ℂ (fun z => U z * (z-a)) s := an.mul (analyticAt_id.sub analyticAt_const)
  have nz : U s * (s-a) ≠ 0 := mul_ne_zero ne first
  have second : AnalyticAt ℂ (fun z => z - (1+a)) s := analyticAt_id.sub analyticAt_const
  dsimp only
  rw [meromorphicOrderAt_mul_of_ne_zero unit nz]
  by_cases h : s = 1+a
  · right; subst s; exact ⟨by simp [ha],meromorphicOrderAt_id_sub_const⟩
  · left; exact second.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (sub_ne_zero.mpr h)

end MatchEuler
#print axioms MatchEuler.atPlaces_iff
#print axioms MatchEuler.tempered_ne
#print axioms MatchEuler.edge_pair
