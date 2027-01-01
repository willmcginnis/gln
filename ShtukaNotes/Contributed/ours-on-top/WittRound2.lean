import GaussianModel.Ramanujan.Tube.WittVectors.Perfect
import Mathlib.RingTheory.WittVector.TeichmullerSeries
import Mathlib.RingTheory.WittVector.Compare

noncomputable section
namespace WittRound2
open RamanujanBound
variable {F : Local} {R : Type} [CommRing R] (ι : F.𝔽 →+* R)

/-- Unramifiedness is an explicit extra input, not inferred from residue degree one. -/
theorem uniformizer_associated (hp : Irreducible (F.p : F.O)) :
    Associated F.ϖ (F.p : F.O) :=
  (irreducible_unif F.O).associated_of_dvd hp F.ϖ_dvd_p

theorem exists_unit (hp : Irreducible (F.p : F.O)) :
    ∃ u : F.Oˣ, F.ϖ * u = (F.p : F.O) := uniformizer_associated hp

theorem span_p (hp : Irreducible (F.p : F.O)) :
    Ideal.span {(F.p : Witt ι)} = Ideal.span {Witt.ϖ ι} := by
  obtain ⟨u, hu⟩ := exists_unit hp
  have h : (F.p : Witt ι) = Witt.ϖ ι * algebraMap F.O (Witt ι) u := by
    simpa using (congrArg (algebraMap F.O (Witt ι)) hu).symm
  rw [h, Ideal.span_singleton_mul_right_unit (u.isUnit.map _)]

theorem regular_p [IsReduced R] (hp : Irreducible (F.p : F.O)) :
    IsRegular (F.p : Witt ι) := by
  obtain ⟨u, hu⟩ := exists_unit hp
  have h : (F.p : Witt ι) = Witt.ϖ ι * algebraMap F.O (Witt ι) u := by
    simpa using (congrArg (algebraMap F.O (Witt ι)) hu).symm
  rw [h]
  exact Witt.isRegular_ϖ.mul (u.isUnit.map _).isRegular

variable [PerfectRing R F.p]

theorem complete_p (hp : Irreducible (F.p : F.O)) :
    IsAdicComplete (Ideal.span {(F.p : Witt ι)}) (Witt ι) := by
  rw [span_p ι hp]
  infer_instance

theorem ker_res (hp : Irreducible (F.p : F.O)) :
    RingHom.ker (Witt.res (ι := ι)) = Ideal.span {(F.p : Witt ι)} := by
  rw [span_p ι hp, Witt.ker_res]

def quotientPEquiv (hp : Irreducible (F.p : F.O)) :
    (Witt ι ⧸ Ideal.span {(F.p : Witt ι)}) ≃+* R :=
  (Ideal.quotEquivOfEq (ker_res ι hp).symm).trans
    (RingHom.quotientKerEquivOfSurjective Witt.res_surjective)

theorem quotientPEquiv_mk (hp : Irreducible (F.p : F.O)) (x : Witt ι) :
    quotientPEquiv ι hp (Ideal.Quotient.mk _ x) = Witt.res x := rfl

theorem p_pow_dvd_iff (hp : Irreducible (F.p : F.O)) (x : Witt ι) (n : ℕ) :
    (F.p : Witt ι)^n ∣ x ↔ x ∈ Witt.tail ι n := by
  have h := congrArg (fun I : Ideal (Witt ι) => I ^ n) (span_p ι hp)
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow] at h
  rw [← Ideal.mem_span_singleton, h, Ideal.mem_span_singleton, Witt.pow_dvd_iff]

/-- All strict-p-ring properties, with the residue map specified. No comparison is assumed. -/
theorem strict_lift (hp : Irreducible (F.p : F.O)) :
    IsRegular (F.p : Witt ι) ∧
    IsAdicComplete (Ideal.span {(F.p : Witt ι)}) (Witt ι) ∧
    Function.Surjective (Witt.res (ι := ι)) ∧
    RingHom.ker (Witt.res (ι := ι)) = Ideal.span {(F.p : Witt ι)} := by
  let : IsReduced R := Witt.isReduced_of_perfect F
  exact ⟨regular_p ι hp, complete_p ι hp, Witt.res_surjective, ker_res ι hp⟩

omit [PerfectRing R F.p] in
theorem frobenius_res (hf : F.f = 1) (x : Witt ι) :
    Witt.res (Witt.σ x) = Witt.res x ^ F.p := by
  rw [Witt.res_σ, F.q_eq, hf, pow_one]

variable [CharP R F.p]

/-- A residue-compatible homomorphism, if supplied, is automatically injective. -/
theorem lift_injective (hp : Irreducible (F.p : F.O))
    (g : WittVector F.p R →+* Witt ι)
    (hg : ∀ x, Witt.res (g x) = x.coeff 0) : Function.Injective g := by
  let : IsReduced R := Witt.isReduced_of_perfect F
  apply (injective_iff_map_eq_zero g).2
  intro x hx
  have hd : ∀ n, ∀ y, g y = 0 → (F.p : WittVector F.p R)^n ∣ y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      have hr : y.coeff 0 = 0 := by rw [← hg, hy, map_zero]
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp
        ((WittVector.mem_span_p_iff_coeff_zero_eq_zero y).mpr hr)
      have gz : g z = 0 := (regular_p ι hp).left (by
        simpa [hz] using hy)
      obtain ⟨w, hw⟩ := ih z gz
      exact ⟨w, by rw [hz, hw, pow_succ']; ring⟩
  apply WittVector.ext
  intro n
  simpa using (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero x (n + 1)).mp
    (Ideal.mem_span_singleton.mpr (hd (n + 1) x hx)) n (Nat.lt_succ_self n)

/-- Completeness upgrades surjectivity modulo p to surjectivity. -/
theorem lift_surjective (hp : Irreducible (F.p : F.O))
    (g : WittVector F.p R →+* Witt ι)
    (hg : ∀ x, Witt.res (g x) = x.coeff 0) : Function.Surjective g := by
  let I : Ideal (WittVector F.p R) := Ideal.span {(F.p : WittVector F.p R)}
  have he : I.map g = Ideal.span {(F.p : Witt ι)} := by simp [I, Ideal.map_span]
  let := complete_p ι hp
  have : IsHausdorff (I.map g) (Witt ι) := by rw [he]; infer_instance
  apply surjective_of_mk_map_comp_surjective (I := I) g
  rintro ⟨y⟩
  refine ⟨WittVector.teichmuller F.p (Witt.res y), ?_⟩
  apply Ideal.Quotient.eq.mpr
  rw [he, ← ker_res ι hp, RingHom.mem_ker, map_sub, hg]
  simp

/-- Homomorphisms into the separated lift are determined by Teichmueller representatives. -/
theorem hom_ext (hp : Irreducible (F.p : F.O))
    (g h : WittVector F.p R →+* Witt ι)
    (he : ∀ r, g (WittVector.teichmuller F.p r) = h (WittVector.teichmuller F.p r)) :
    g = h := by
  apply RingHom.ext
  intro x
  apply Witt.eq_of_tail
  intro n
  let s := ∑ i ∈ Finset.Iic n, WittVector.teichmuller F.p
    (((_root_.frobeniusEquiv R F.p).symm ^ i) (x.coeff i)) * F.p ^ i
  have hd : (F.p : WittVector F.p R) ^ (n + 1) ∣ x - s :=
    WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
  have hs : g s = h s := by simp [s, he]
  have dg : (F.p : Witt ι) ^ n ∣ g (x - s) :=
    (pow_dvd_pow _ (Nat.le_succ n)).trans (by simpa using map_dvd g hd)
  have dh : (F.p : Witt ι) ^ n ∣ h (x - s) :=
    (pow_dvd_pow _ (Nat.le_succ n)).trans (by simpa using map_dvd h hd)
  apply (p_pow_dvd_iff ι hp _ n).mp
  convert dg.sub dh using 1
  simp [hs]

/-- Conditional reduction: the missing input is existence of this homomorphism, not bijectivity
or Frobenius compatibility. This is NOT a normalization-free existence theorem. -/
theorem comparison_of_lift (hf : F.f = 1) (hp : Irreducible (F.p : F.O))
    (g : WittVector F.p R →+* Witt ι)
    (hres : ∀ x, Witt.res (g x) = x.coeff 0)
    (hteich : ∀ r, g (WittVector.teichmuller F.p r) = Witt.teich ι r) :
    ∃ e : Witt ι ≃+* WittVector F.p R,
      (∀ x, (e x).coeff 0 = Witt.res x) ∧
      (∀ x, e (Witt.σ x) = WittVector.frobenius (e x)) := by
  let e := RingEquiv.ofBijective g ⟨lift_injective ι hp g hres, lift_surjective ι hp g hres⟩
  have comm : (Witt.σ (ι := ι)).toRingHom.comp g = g.comp WittVector.frobenius := by
    apply hom_ext ι hp
    intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    have ht : WittVector.frobenius (WittVector.teichmuller F.p r) =
        WittVector.teichmuller F.p (r ^ F.p) := by
      apply WittVector.ext
      intro i
      rw [WittVector.coeff_frobenius_charP]
      by_cases hi : i = 0
      · subst hi; rfl
      · rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.pos_of_ne_zero hi),
          WittVector.teichmuller_coeff_pos _ _ _ (Nat.pos_of_ne_zero hi)]
        exact zero_pow F.p_ne_zero
    rw [hteich, Witt.σ_teich, ht, hteich, F.q_eq, hf, pow_one]
  refine ⟨e.symm, ?_, ?_⟩
  · intro x
    have h := (hres (e.symm x)).symm
    change (e.symm x).coeff 0 = Witt.res (e (e.symm x)) at h
    simpa using h
  · intro x
    apply e.injective
    have h := RingHom.congr_fun comm (e.symm x)
    change Witt.σ (e (e.symm x)) = e (WittVector.frobenius (e.symm x)) at h
    simpa using h

end WittRound2
namespace ResidueComparison
open RamanujanBound IsLocalRing
variable (F : Local)

def residueEquiv (hf : F.f = 1) : ZMod F.p ≃+* F.𝔽 := by
  letI := Fintype.ofFinite F.𝔽
  apply ZMod.ringEquiv F.𝔽
  rw [← Nat.card_eq_fintype_card]
  exact F.q_eq.trans (by rw [hf, pow_one])

theorem padic_injective : Function.Injective (algebraMap ℤ_[F.p] F.O) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn
    (PadicInt.irreducible_p (p := F.p))
  have hu : algebraMap ℤ_[F.p] F.O (u : ℤ_[F.p]) ≠ 0 := (u.isUnit.map _).ne_zero
  have hp : (F.p : F.O) ≠ 0 := Nat.cast_ne_zero.mpr F.p_ne_zero
  exact (mul_ne_zero hu (pow_ne_zero n hp)) (by simpa using hx)

theorem padic_surjective (hf : F.f = 1) (hp : Irreducible (F.p : F.O)) :
    Function.Surjective (algebraMap ℤ_[F.p] F.O) := by
  let I := maximalIdeal ℤ_[F.p]
  have he : I.map (algebraMap ℤ_[F.p] F.O) = maximalIdeal F.O := by
    simp [I, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, hp.maximalIdeal_eq]
  have : IsHausdorff (I.map (algebraMap ℤ_[F.p] F.O)) F.O := by
    rw [he]; infer_instance
  apply surjective_of_mk_map_comp_surjective (I := I)
  rintro ⟨y⟩
  let e := residueEquiv F hf
  let z := e.symm (residue F.O y)
  have hr : residue F.O (z.val : F.O) = residue F.O y := by
    calc
      _ = e (z.val : ZMod F.p) := by simp only [map_natCast]
      _ = residue F.O y := by simp [z]
  refine ⟨(z.val : ℤ_[F.p]), Ideal.Quotient.eq.mpr ?_⟩
  rw [he, ← residue_eq_zero_iff]
  simpa only [RingHom.comp_apply, map_sub, map_natCast] using sub_eq_zero.mpr hr

def padicEquiv (hf : F.f = 1) (hp : Irreducible (F.p : F.O)) : ℤ_[F.p] ≃+* F.O :=
  RingEquiv.ofBijective _ ⟨padic_injective F, padic_surjective F hf hp⟩

def residueWittEquiv (hf : F.f = 1) (hp : Irreducible (F.p : F.O)) :
    Witt (RingHom.id F.𝔽) ≃+* WittVector F.p F.𝔽 := by
  let e := residueEquiv F hf
  let w : WittVector F.p (ZMod F.p) ≃+* WittVector F.p F.𝔽 :=
    RingEquiv.ofBijective (WittVector.map e.toRingHom)
      ⟨WittVector.map_injective _ e.injective, WittVector.map_surjective _ e.surjective⟩
  let a : F.O ≃+* Witt (RingHom.id F.𝔽) := RingEquiv.ofBijective _
    ⟨Witt.algebraMap_injective, Witt.algebraMap_surjective⟩
  exact a.symm.trans ((padicEquiv F hf hp).symm.trans ((WittVector.equiv F.p).symm.trans w))

theorem residue_comparison (hf : F.f = 1) (hp : Irreducible (F.p : F.O)) :
    ∃ e : Witt (RingHom.id F.𝔽) ≃+* WittVector F.p F.𝔽,
      ∀ x, e (Witt.σ x) = WittVector.frobenius (e x) := by
  have powp (r : F.𝔽) : r ^ F.p = r := by
    have h := F.pow_q r
    rwa [F.q_eq, hf, pow_one] at h
  refine ⟨residueWittEquiv F hf hp, fun x => ?_⟩
  have hs : Witt.σ x = x := by ext i; simp
  rw [hs]
  apply WittVector.ext
  intro i
  rw [WittVector.coeff_frobenius_charP, powp]

/-- Actual normalization-free comparison for coefficients equal to the residue field up to
isomorphism. Surjectivity of ι is an explicit restriction on coefficients. -/
theorem prime_field_comparison {R : Type} [CommRing R] [Nontrivial R]
    (ι : F.𝔽 →+* R) (hι : Function.Surjective ι)
    (hf : F.f = 1) (hp : Irreducible (F.p : F.O)) :
    ∃ e : Witt ι ≃+* WittVector F.p R,
      ∀ x, e (Witt.σ x) = WittVector.frobenius (e x) := by
  haveI : CharP R F.p := charP_of_injective_ringHom ι.injective F.p
  let a : Witt (RingHom.id F.𝔽) ≃+* Witt ι :=
    RingEquiv.ofBijective (Witt.map ι (fun _ => rfl)).toRingHom
      ⟨Witt.map_injective _ ι.injective, Witt.map_surjective _ hι⟩
  let b : WittVector F.p F.𝔽 ≃+* WittVector F.p R :=
    RingEquiv.ofBijective (WittVector.map ι)
      ⟨WittVector.map_injective _ ι.injective, WittVector.map_surjective _ hι⟩
  let e := a.symm.trans ((residueWittEquiv F hf hp).trans b)
  have powq (r : R) : r ^ F.q = r := by
    obtain ⟨c, rfl⟩ := hι r
    rw [← map_pow, F.pow_q]
  have powp (r : R) : r ^ F.p = r := by
    have h := powq r
    rwa [F.q_eq, hf, pow_one] at h
  refine ⟨e, fun x => ?_⟩
  have hs : Witt.σ x = x := by ext i; rw [Witt.coeff_σ, powq]
  rw [hs]
  apply WittVector.ext
  intro i
  rw [WittVector.coeff_frobenius_charP, powp]

end ResidueComparison

#print axioms WittRound2.uniformizer_associated
#print axioms WittRound2.exists_unit
#print axioms WittRound2.span_p
#print axioms WittRound2.regular_p
#print axioms WittRound2.complete_p
#print axioms WittRound2.ker_res
#print axioms WittRound2.quotientPEquiv
#print axioms WittRound2.quotientPEquiv_mk
#print axioms WittRound2.p_pow_dvd_iff
#print axioms WittRound2.strict_lift
#print axioms WittRound2.frobenius_res

#print axioms WittRound2.lift_injective
#print axioms WittRound2.lift_surjective
#print axioms WittRound2.hom_ext
#print axioms WittRound2.comparison_of_lift

#print axioms ResidueComparison.residueEquiv
#print axioms ResidueComparison.padic_injective
#print axioms ResidueComparison.padic_surjective
#print axioms ResidueComparison.padicEquiv
#print axioms ResidueComparison.residueWittEquiv
#print axioms ResidueComparison.residue_comparison

#print axioms ResidueComparison.prime_field_comparison
