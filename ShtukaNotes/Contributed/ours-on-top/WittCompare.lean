import GaussianModel.ArthurParameters.ShtukaModuli.ShtukaFamilies
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArithmeticShtuka

noncomputable section
namespace WittCompare
open RamanujanBound MvPolynomial
variable {F : Local} {R : Type} [CommRing R] (ι : F.𝔽 →+* R)

/-- The underlying coordinate bijection; ring compatibility is proved below. -/
def coordinates : Witt ι ≃ WittVector F.p R where
  toFun x := WittVector.mk F.p x.coeff
  invFun x := ⟨x.coeff⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Normalization hypotheses: residue degree one and the chosen uniformizer exactly p.
No concrete Local with these properties is constructed in this file. -/
theorem rep_reduce (hf : F.f = 1) (hπ : F.ϖ = (F.p : F.O))
    (v : WittVector F.p (MvPolynomial R F.O)) :
    Witt.Ghost.Rep (ι := ι) ⟨fun i => Witt.Ghost.ev ι (v.coeff i)⟩
      (fun n => WittVector.ghostComponent n v) := by
  refine ⟨v.coeff, fun _ => rfl, fun n => ?_⟩
  dsimp only
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial,
    Finset.sum_range_succ]
  simp only [Witt.Ghost.ghost, Witt.Ghost.term, hf, one_mul, hπ, map_natCast]
  simp only [Nat.sub_self, pow_zero, pow_one, sub_add_cancel_left]
  exact dvd_neg.mpr (dvd_mul_right _ _)

/-- Reduction of a polynomial-coefficient Mathlib Witt vector. -/
def reduce (v : WittVector F.p (MvPolynomial R F.O)) : Witt ι :=
  ⟨fun i => Witt.Ghost.ev ι (v.coeff i)⟩

theorem reduce_add (hf : F.f = 1) (hπ : F.ϖ = (F.p : F.O))
    (x y : WittVector F.p (MvPolynomial R F.O)) :
    reduce ι (x + y) = reduce ι x + reduce ι y := by
  apply (rep_reduce ι hf hπ (x + y)).eq ((rep_reduce ι hf hπ x).add (rep_reduce ι hf hπ y))
  funext n
  exact map_add _ _ _

theorem reduce_mul (hf : F.f = 1) (hπ : F.ϖ = (F.p : F.O))
    (x y : WittVector F.p (MvPolynomial R F.O)) :
    reduce ι (x * y) = reduce ι x * reduce ι y := by
  apply (rep_reduce ι hf hπ (x * y)).eq ((rep_reduce ι hf hπ x).mul (rep_reduce ι hf hπ y))
  funext n
  exact map_mul _ _ _

def lift (x : Witt ι) : WittVector F.p (MvPolynomial R F.O) :=
  WittVector.mk F.p (fun i => X (x.coeff i))

theorem reduce_lift (x : Witt ι) : reduce ι (lift ι x) = x := by
  ext i
  exact Witt.Ghost.ev_X _

theorem coordinates_reduce (v : WittVector F.p (MvPolynomial R F.O)) :
    coordinates ι (reduce ι v) = WittVector.map (Witt.Ghost.ev ι) v := rfl

/-- Explicit ring isomorphism under normalization hypotheses, not an assumed comparison. -/
def ringEquiv (hf : F.f = 1) (hπ : F.ϖ = (F.p : F.O)) :
    Witt ι ≃+* WittVector F.p R where
  __ := coordinates ι
  map_add' x y := by
    change coordinates ι (x + y) = coordinates ι x + coordinates ι y
    rw [← reduce_lift ι x, ← reduce_lift ι y, ← reduce_add ι hf hπ]
    simp only [coordinates_reduce, map_add]
  map_mul' x y := by
    change coordinates ι (x * y) = coordinates ι x * coordinates ι y
    rw [← reduce_lift ι x, ← reduce_lift ι y, ← reduce_mul ι hf hπ]
    simp only [coordinates_reduce, map_mul]

/-- Compatibility with Mathlib's Frobenius; characteristic p follows from ι for nontrivial R,
but is kept explicit here to use the standard Mathlib theorem. -/
theorem ringEquiv_frobenius [CharP R F.p] (hf : F.f = 1) (hπ : F.ϖ = (F.p : F.O))
    (x : Witt ι) : ringEquiv ι hf hπ (Witt.σ x) =
      WittVector.frobenius (ringEquiv ι hf hπ x) := by
  apply WittVector.ext
  intro i
  change (Witt.σ x).coeff i = (WittVector.frobenius (ringEquiv ι hf hπ x)).coeff i
  rw [Witt.coeff_σ, WittVector.coeff_frobenius_charP, F.q_eq, hf, pow_one]
  rfl

/-- The complete conditional comparison statement. Neither the ring map nor its
Frobenius compatibility is a hypothesis. `hf` and `hπ` are not discharged:
Setup excludes hf, and the library's chosen uniformizer has no normalization to p. -/
theorem exists_comparison [CharP R F.p] (hf : F.f = 1)
    (hπ : F.ϖ = (F.p : F.O)) :
    ∃ e : Witt ι ≃+* WittVector F.p R,
      (∀ x i, (e x).coeff i = x.coeff i) ∧
      (∀ x, e (Witt.σ x) = WittVector.frobenius (e x)) :=
  ⟨ringEquiv ι hf hπ, fun _ _ => rfl, ringEquiv_frobenius ι hf hπ⟩

/-- A homomorphism into the actual OpenAI rational Witt ring. -/
def toLaurent (hf : F.f = 1) (hπ : F.ϖ = (F.p : F.O)) :
    Witt ι →+* OAI.NumberTheory.Langlands.Witt.Laurent F.p R :=
  (OAI.NumberTheory.Langlands.Witt.Laurent.of).comp (ringEquiv ι hf hπ).toRingHom

theorem toLaurent_frobenius [CharP R F.p] [PerfectRing R F.p]
    (hf : F.f = 1) (hπ : F.ϖ = (F.p : F.O)) (x : Witt ι) :
    toLaurent ι hf hπ (Witt.σ x) =
      OAI.NumberTheory.Langlands.Witt.Laurent.frob (toLaurent ι hf hπ x) := by
  unfold toLaurent
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, OAI.NumberTheory.Langlands.Witt.Laurent.frob_of]
  congr 1
  apply WittVector.ext
  intro i
  change (Witt.σ x).coeff i =
    (WittVector.map (OAI.NumberTheory.Langlands.AG.pfrob R F.p) (ringEquiv ι hf hπ x)).coeff i
  rw [Witt.coeff_σ, WittVector.map_coeff,
    OAI.NumberTheory.Langlands.AG.pfrob_apply, F.q_eq, hf, pow_one]
  rfl

/-- Setup's residue-degree requirement already rules out degree one,
independently of the ramification bound. -/
theorem no_setup_degree_one
    {I n : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    {C : ArthurParameters.Cartan I} {G : ArthurParameters.Chevalley C n} {𝔊 : ArthurParameters.Ground}
    {w : List C.Node} (hf : 𝔊.F₀.f = 1) :
    ¬ Nonempty (ArthurParameters.Carrier.Setup G 𝔊 w) := by
  rintro ⟨s⟩
  have h := s.four_le
  omega

end WittCompare
#print axioms WittCompare.coordinates
#print axioms WittCompare.rep_reduce
#print axioms WittCompare.reduce_add
#print axioms WittCompare.reduce_mul
#print axioms WittCompare.reduce_lift
#print axioms WittCompare.coordinates_reduce
#print axioms WittCompare.ringEquiv
#print axioms WittCompare.ringEquiv_frobenius

#print axioms WittCompare.exists_comparison
#print axioms WittCompare.toLaurent
#print axioms WittCompare.toLaurent_frobenius
#print axioms WittCompare.no_setup_degree_one
