import ShtukaNotes.FlowBundles

/-!
Notes file of this folder (ShtukaNotes), added 2027-01-01. Compiled at gln 9924a353 (Lean 4.34.1); the axiom
reports list only `propext`, `Classical.choice`, `Quot.sound`. Posted as upstream issue 289
(https://github.com/constantterm/gln/issues/289).
-/

/-! Exact agreement with the Frobenius pullback is rigid in the encoding of `FlowBundles.lean`.

A leg bundle whose defect at one nonzero time vanishes at every divisor outside a finite set is
Frobenius-fixed: the divisors range over all of `L.Div`, so large multiples of one prime divisor of degree
one lie outside the finite set, and the library's `distAt_liouville` forces the pullback to equal the bundle.
The same holds with one divisor `c p • div p` per prime, for all but finitely many primes, as soon as the
thicknesses `c p ≥ 0` are not summable (`sum_distAt_liouville`). -/

namespace FrobeniusAgreementRigid
open AbsoluteShtukaNotes2 Grand GaussianFoundations

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

/-- A leg bundle equal to its pullback at one nonzero time is Frobenius-fixed. -/
theorem isFixed_of_twist_eq (E : LegBundle L n) {ξ : ℝ} (hξ : ξ ≠ 0) (e : (E.twist ξ).Z = E.Z) : E.IsFixed := by
  have hh := E.ht_twist ξ
  rw [e] at hh
  have ne1 : Real.exp ξ ≠ 1 := by simpa using hξ
  have hz : ht E.Z = 0 := by
    have : (Real.exp ξ - 1) * ht E.Z = 0 := by linarith
    rcases mul_eq_zero.1 this with a | a
    · exact absurd (sub_eq_zero.1 a) ne1
    · exact a
  exact (E.isFixed_iff_neutral).2 ⟨E.bdl, hz⟩

theorem isFixed_of_defect_zero_off_finset (E : LegBundle L n) {ξ : ℝ} (hξ : ξ ≠ 0) (S : Finset L.Div)
    (h : ∀ V ∉ S, E.defect V ξ = 0) : E.IsFixed := by
  set D : L.Div := (thetaCode L).primes.div ⟨2, Nat.prime_two⟩ with hD
  have D0 : 0 ≤ D := (thetaCode L).primes.div_nonneg _
  have D1 : ddeg D = 1 := (thetaCode L).primes.divisorDegree_div _
  obtain ⟨B, hB⟩ := (S.image fun V => ddeg V).bddAbove
  have key : ∀ t : ℝ, B < t → 0 ≤ t → t * dist (E.twist ξ).Z E.Z ≤ 2 * ht (E.twist ξ).Z + 2 * ht E.Z := by
    intro t bt t0
    have dt : ddeg (t • D) = t := by rw [map_smul, D1, smul_eq_mul, mul_one]
    have nm : t • D ∉ S := fun m => by
      have := hB (Finset.mem_image_of_mem (fun V => ddeg V) m)
      simp only [dt] at this
      exact absurd bt (not_lt.2 this)
    have z := h _ nm
    have l := distAt_liouville (V := t • D) (smul_nonneg t0 D0) (E.twist ξ).bdl E.bdl
    rw [LegBundle.defect] at z
    rw [dt, z, sub_zero] at l
    exact l
  refine isFixed_of_twist_eq E hξ (dist_eq_zero.1 ?_)
  by_contra ne
  have pos : 0 < dist (E.twist ξ).Z E.Z := lt_of_le_of_ne dist_nonneg (Ne.symm ne)
  set c := 2 * ht (E.twist ξ).Z + 2 * ht E.Z
  set t := max (max B 0) (c / dist (E.twist ξ).Z E.Z) + 1
  have a : B < t := by have := le_max_left B 0; have := le_max_left (max B 0) (c / dist (E.twist ξ).Z E.Z); linarith
  have b : 0 ≤ t := by have := le_max_right B 0; have := le_max_left (max B 0) (c / dist (E.twist ξ).Z E.Z); linarith
  have k := key t a b
  have : c / dist (E.twist ξ).Z E.Z < t := by have := le_max_right (max B 0) (c / dist (E.twist ξ).Z E.Z); linarith
  rw [div_lt_iff₀ pos] at this
  linarith

/-- No non-fixed leg bundle agrees exactly with its pullback, at a nonzero time, off finitely many divisors. -/
theorem not_exists_exact_off_finset :
    ¬ ∃ (E : LegBundle L n) (ξ : ℝ) (S : Finset L.Div), ξ ≠ 0 ∧ ¬ E.IsFixed ∧ ∀ V ∉ S, E.defect V ξ = 0 :=
  fun ⟨E, _, S, hξ, nf, h⟩ => nf (isFixed_of_defect_zero_off_finset E hξ S h)

/-- One divisor per prime: if the defect vanishes at `c p • div p` for all but finitely many primes `p`, and the
thicknesses `c p ≥ 0` are not summable, the bundle is Frobenius-fixed. -/
theorem isFixed_of_defect_zero_cofinite (E : LegBundle L n) {ξ : ℝ} (hξ : ξ ≠ 0) (c : Nat.Primes → ℝ)
    (c0 : ∀ p, 0 ≤ c p) (div : ¬ Summable c)
    (h : ∀ᶠ p : Nat.Primes in Filter.cofinite, E.defect (c p • (thetaCode L).primes.div p) ξ = 0) : E.IsFixed := by
  classical
  have fin : {p : Nat.Primes | ¬ E.defect (c p • (thetaCode L).primes.div p) ξ = 0}.Finite := Filter.eventually_cofinite.1 h
  set T : Finset Nat.Primes := fin.toFinset with hT
  set K := 2 * ht (E.twist ξ).Z + 2 * ht E.Z with hK
  have key : ∀ s : Finset Nat.Primes, Disjoint s T → (∑ p ∈ s, c p) * dist (E.twist ξ).Z E.Z ≤ K := by
    intro s dis
    have l := sum_distAt_liouville (s := s) (V := fun p => c p • (thetaCode L).primes.div p)
      (fun p _ => smul_nonneg (c0 p) ((thetaCode L).primes.div_nonneg p))
      (fun p _ q _ ne => Probe.smul_inf_smul (c0 p) (c0 q) ((thetaCode L).primes.div_inf ne))
      (E.twist ξ).bdl E.bdl
    refine le_trans (le_of_eq ?_) l
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p m => ?_
    have np : p ∉ T := Finset.disjoint_left.1 dis m
    have z : distAt (c p • (thetaCode L).primes.div p) (E.twist ξ).Z E.Z = 0 := by
      have : ¬ ¬ E.defect (c p • (thetaCode L).primes.div p) ξ = 0 := fun q => np (fin.mem_toFinset.2 q)
      simpa [LegBundle.defect] using this
    rw [z, sub_zero, map_smul, (thetaCode L).primes.divisorDegree_div, smul_eq_mul, mul_one]
  refine isFixed_of_twist_eq E hξ (dist_eq_zero.1 ?_)
  by_contra ne
  have pos : 0 < dist (E.twist ξ).Z E.Z := lt_of_le_of_ne dist_nonneg (Ne.symm ne)
  refine div (summable_of_sum_le c0 (c := K / dist (E.twist ξ).Z E.Z + ∑ p ∈ T, c p) fun u => ?_)
  have split := Finset.sum_sdiff (Finset.inter_subset_left : u ∩ T ⊆ u) (f := c)
  rw [Finset.sdiff_inter_self_left] at split
  have a : ∑ p ∈ u \ T, c p ≤ K / dist (E.twist ξ).Z E.Z :=
    (le_div_iff₀ pos).2 (key _ Finset.sdiff_disjoint)
  have b : ∑ p ∈ u ∩ T, c p ≤ ∑ p ∈ T, c p :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ => c0 p
  linarith

end FrobeniusAgreementRigid

#print axioms FrobeniusAgreementRigid.isFixed_of_defect_zero_off_finset
#print axioms FrobeniusAgreementRigid.not_exists_exact_off_finset
#print axioms FrobeniusAgreementRigid.isFixed_of_defect_zero_cofinite
