import GaussianModel.ArthurParameters.AmbientVariety.Defs
import Motives.AbelianVarieties.Shtukas.Statement.RepresentationHasShtuka

/-!
Route C of our attempt to put the clauses of Definition 2.5 of Scholze, "Shtukas over Spec(Z): Ein
Jugendtraum", on one object built from this library: the library's local object
`ArthurParameters.Ambient.Shtuka` (a Frobenius equation with a bounded modification along the index set
`T`) set beside the lattice family of `RepresentationHasShtuka` (no legs). Every definition below is
OURS, written on top of the library; none is the library's or Scholze's. `GlobalFamily` is a container
with named compatibility hypotheses, not a theorem that the two sides fit. Nothing here is claimed to be
an absolute shtuka.

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[CommRing R]` `[Algebra F.𝔽 R]` `[Fact ℓ.Prime]` `[Field K]` `[NumberField K]`
`[AddCommGroup V]` `[Module ℚ_[ℓ] V]` `[Module ℤ_[ℓ] V]` `[IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]`.
-/

noncomputable section
namespace AbsoluteShtukaNotes2
open RamanujanBound RamanujanBound.Witt Matrix Finset ArthurParameters.Ambient

section Local

/-- OURS: the library's `Local` structure at the rational prime `p`, with ring of integers `ℤ_[p]`.
It shows `Local` is inhabited at every prime; it is the completion of `ℚ` only. -/
def padicLocal (p : ℕ) [Fact p.Prime] : Local where
  p := p
  O := ℤ_[p]
  K := ℚ_[p]
  finite := Finite.of_equiv _ (PadicInt.residueField (p := p)).symm.toEquiv

variable {F : Local} {N m : ℕ} {T : Finset (Fin N)} {R : Type} [CommRing R] [Algebra F.𝔽 R] {J : Ideal R}

/-- The modification matrix along `T` has determinant `ϖ ^ |T|`. -/
theorem det_wt : (wt (algebraMap F.𝔽 R) T).det = ϖ (algebraMap F.𝔽 R) ^ T.card := by
  rw [wt, det_diagonal]; simp [Finset.prod_ite_mem, Finset.univ_inter]

/-- With no legs (`T = ∅`) the modification matrix is the identity. -/
theorem wt_empty : wt (algebraMap F.𝔽 R) (∅ : Finset (Fin N)) = 1 := by simp [wt]

/-- Leg-free case: with `T = ∅` the library's `incl` is the plain product, so the Frobenius equation of
`Ambient.Shtuka` has no modification. -/
theorem incl_empty (A A' : GL (Fin N) (F.W R)) : incl (∅ : Finset (Fin N)) A A' = A.1 * A'.1 := by
  rw [incl, wt_empty, mul_one]

/-- Leg-free case, spelled out: for `T = ∅` the Frobenius condition of a local shtuka reads
`(G * (A * A'))^σ ≡ G * (B * B')` modulo `J`. -/
theorem frob_empty (x : Shtuka F m (∅ : Finset (Fin N)) J) :
    Tiny J ((x.G * (x.A.1 * x.A'.1)).map σ - x.G * (x.B.1 * x.B'.1)) := by
  have := x.frob; rwa [incl_empty, incl_empty] at this

/-- The size of the modification: `det (incl T A A') = det A * ϖ ^ |T| * det A'`. So for `T ≠ ∅` the
map is not invertible unless `ϖ` is: the leg is a real modification. -/
theorem det_incl (A A' : GL (Fin N) (F.W R)) :
    (incl T A A').det = A.1.det * ϖ (algebraMap F.𝔽 R) ^ T.card * A'.1.det := by
  rw [incl, det_mul, det_mul, det_wt]

variable (F m T J) in
/-- OURS: the simplest local shtuka with legs along `T`, for `|T| ≤ m`: all frames the identity. It
exists for every `T` of size at most `m`, so the library's `Ambient.Shtuka` is inhabited with a
non-trivial bounded modification. It is the trivial bundle with the standard modification; it carries no
arithmetic. -/
def standard (h : T.card ≤ m) : Shtuka F m T J where
  A := 1
  A' := 1
  B := 1
  B' := 1
  γ := 1
  G := 1
  index := 0
  frob := by
    have : ((1 : Matrix (Fin N) (Fin N) (F.W R)) * incl T (1 : GL (Fin N) (F.W R)) 1).map σ - 1 * incl T (1 : GL (Fin N) (F.W R)) 1 = 0 := by
      simp [incl, map_wt]
    rw [this]; exact fun _ _ => zero_mem _
  det := ⟨1, isUnit_one, by simp⟩
  near := by
    refine ⟨diagonal fun i => if i ∈ T then F.ϖ else 1, diagonal fun i => if i ∈ T then 1 else F.ϖ, ?_, ?_, 1, ?_⟩
    · rw [diagonal_mul_diagonal, smul_one_eq_diagonal]; congr 1; ext1 i; by_cases c : i ∈ T <;> simp [c]
    · rw [det_diagonal]
      simpa [Finset.prod_ite_mem, Finset.univ_inter] using pow_dvd_pow F.ϖ h
    · have : (1 : Matrix (Fin N) (Fin N) (F.W R)) * incl T (1 : GL (Fin N) (F.W R)) 1 * 1 -
          (diagonal fun i => if i ∈ T then F.ϖ else 1).map (algebraMap F.O (F.W R)) = 0 := by
        rw [sub_eq_zero, one_mul, mul_one, incl, Units.val_one, one_mul, mul_one, wt, Matrix.diagonal_map (map_zero _)]
        congr 1; ext1 i
        by_cases c : i ∈ T
        · simp only [c, ↓reduceIte]; rfl
        · simp only [c, ↓reduceIte, map_one]
      rw [this]; exact fun _ _ => zero_mem _

end Local

section Global
open ShtukaTheory ShtukaTheory.Statement Weights.Statement Filter

variable (W : HeightedPlaceSystem) {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
  [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V)

/-- The lattice shtuka of a Galois representation, as data (the same structure as in `Candidate.lean`,
repeated so this file stands alone). Clauses (ii) and (iii) of Definition 2.5 at every good prime, with
no legs; its content is the library's `ShtukaOf`. -/
structure LatticeShtuka (θ : ℝ) where
  tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]
  Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)
  tr_eq : ∀ x, tr x = LinearMap.trace ℚ_[ℓ] V x.1
  isShtuka : ∀ (I : Index) (s : I → ℝ), (∀ i, 0 < s i) → ShtukaOf W ρ θ tr Z I s

/-- OURS, a container for all three clauses of Definition 2.5: the leg-free lattice family, plus, at the
places of a finite set `S`, a local shtuka of the library with legs along `T u`. The three fields
`residue`, `rank` and `trace` are the compatibility we ASSUME between the two sides; the library proves
none of them, and they tie only sizes and Frobenius traces. In particular nothing identifies the local
bundle with the lattice `Z`: the lattice has `ℓ`-adic coefficients and is a family of boxes in a place
system, the local shtuka is a matrix over Witt vectors of the residue field at `u`. -/
structure GlobalFamily (θ : ℝ) (m : ℕ) where
  lattice : LatticeShtuka W ρ θ
  S : Finset (Place K)
  F : S → Local
  /-- ASSUMED: the local field at `u` has the residue field size of the place `u`. -/
  residue : ∀ u : S, (F u).q = ResidueFieldSize u.1
  N : ℕ
  /-- ASSUMED: the local shtukas have the rank of the representation. -/
  rank : N = Module.finrank ℚ_[ℓ] V
  T : S → Finset (Fin N)
  loc : ∀ u : S, Shtuka (F u) m (T u) (⊥ : Ideal (F u).𝔽)
  /-- ASSUMED: at each chosen place, the trace of every Frobenius of `ρ` is a rational integer and
  equals the trace of the local shtuka's `γ`. -/
  trace : ∀ (u : S) (σ : NumberFieldGaloisGroup K), IsFrobeniusAt u.1 σ →
    ∃ a : ℤ, LinearMap.trace ℚ_[ℓ] V (ρ σ) = a ∧ (loc u).γ.1.trace = a

variable {W ρ}

/-- The leg-free inhabitant: no chosen places. Every compatibility field holds vacuously, so this says
only that a lattice shtuka is a `GlobalFamily` with `S = ∅`. -/
def GlobalFamily.ofLattice {θ : ℝ} (X : LatticeShtuka W ρ θ) (m : ℕ) : GlobalFamily W ρ θ m where
  lattice := X
  S := ∅
  F u := absurd u.2 (Finset.notMem_empty _)
  residue u := absurd u.2 (Finset.notMem_empty _)
  N := Module.finrank ℚ_[ℓ] V
  rank := rfl
  T _ := ∅
  loc u := absurd u.2 (Finset.notMem_empty _)
  trace u := absurd u.2 (Finset.notMem_empty _)

/-- The number of legs of a `GlobalFamily`: the total size of the modifications at the chosen places. -/
def GlobalFamily.legs {θ : ℝ} {m : ℕ} (X : GlobalFamily W ρ θ m) : ℕ := ∑ u, (X.T u).card

theorem GlobalFamily.legs_ofLattice {θ : ℝ} (X : LatticeShtuka W ρ θ) (m : ℕ) : (GlobalFamily.ofLattice X m).legs = 0 := by
  simp [GlobalFamily.legs, GlobalFamily.ofLattice]

/-- Non-degeneracy of the `trace` field: in a `GlobalFamily`, a Frobenius at a chosen place has
rational-integer trace. So a representation with a Frobenius of non-integer trace at `u` admits no
`GlobalFamily` whose `S` contains `u`. -/
theorem GlobalFamily.trace_isInt {θ : ℝ} {m : ℕ} (X : GlobalFamily W ρ θ m) (u : X.S) (σ : NumberFieldGaloisGroup K)
    (h : IsFrobeniusAt u.1 σ) : ∃ a : ℤ, LinearMap.trace ℚ_[ℓ] V (ρ σ) = a :=
  let ⟨a, e, _⟩ := X.trace u σ h; ⟨a, e⟩

/-- A one-place inhabitant with legs, from explicit data: a lattice shtuka, a place `u`, a local field
with the right residue size, a set `T` of at most `m` legs, and a matrix `γ` whose trace matches every
Frobenius at `u`. The local shtuka is `standard` with its `γ` replaced. All the arithmetic is in the
hypotheses `hq` and `hγ`. -/
def GlobalFamily.ofPlace {θ : ℝ} {m : ℕ} (X : LatticeShtuka W ρ θ) (u : Place K) (F : Local) (hq : F.q = ResidueFieldSize u)
    (T : Finset (Fin (Module.finrank ℚ_[ℓ] V))) (hT : T.card ≤ m) (γ : GL (Fin (Module.finrank ℚ_[ℓ] V)) F.K)
    (hγ : ∀ σ : NumberFieldGaloisGroup K, IsFrobeniusAt u σ → ∃ a : ℤ, LinearMap.trace ℚ_[ℓ] V (ρ σ) = a ∧ γ.1.trace = a) :
    GlobalFamily W ρ θ m where
  lattice := X
  S := {u}
  F _ := F
  residue v := by rw [Finset.mem_singleton.1 v.2]; exact hq
  N := Module.finrank ℚ_[ℓ] V
  rank := rfl
  T _ := T
  loc _ := { standard F m T ⊥ hT with γ := γ }
  trace v σ h := hγ σ (by rwa [Finset.mem_singleton.1 v.2] at h)

theorem GlobalFamily.legs_ofPlace {θ : ℝ} {m : ℕ} (X : LatticeShtuka W ρ θ) (u : Place K) (F : Local) (hq : F.q = ResidueFieldSize u)
    (T : Finset (Fin (Module.finrank ℚ_[ℓ] V))) (hT : T.card ≤ m) (γ : GL (Fin (Module.finrank ℚ_[ℓ] V)) F.K)
    (hγ : ∀ σ : NumberFieldGaloisGroup K, IsFrobeniusAt u σ → ∃ a : ℤ, LinearMap.trace ℚ_[ℓ] V (ρ σ) = a ∧ γ.1.trace = a) :
    (GlobalFamily.ofPlace X u F hq T hT γ hγ).legs = T.card := by
  show ∑ _v : (({u} : Finset (Place K)) : Type), T.card = T.card
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_singleton, one_smul]

end Global
end AbsoluteShtukaNotes2

#print axioms AbsoluteShtukaNotes2.padicLocal
#print axioms AbsoluteShtukaNotes2.det_wt
#print axioms AbsoluteShtukaNotes2.incl_empty
#print axioms AbsoluteShtukaNotes2.frob_empty
#print axioms AbsoluteShtukaNotes2.det_incl
#print axioms AbsoluteShtukaNotes2.standard
#print axioms AbsoluteShtukaNotes2.GlobalFamily.ofLattice
#print axioms AbsoluteShtukaNotes2.GlobalFamily.legs_ofLattice
#print axioms AbsoluteShtukaNotes2.GlobalFamily.trace_isInt
#print axioms AbsoluteShtukaNotes2.GlobalFamily.ofPlace
#print axioms AbsoluteShtukaNotes2.GlobalFamily.legs_ofPlace
