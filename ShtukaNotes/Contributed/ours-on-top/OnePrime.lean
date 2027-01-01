import ShtukaNotes.FlowBundles
import GaussianModel.AllRanks.DegreeOnePrimes.Defs
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArithmeticShtuka

/-!
One-prime joint test (OURS; a statement of what a dictionary would need, not a construction).

Left side: this library (gln at 9924a353): leg bundles of `Grand.Sht` (our `LegBundle`, `LegBundle.twist`
is the library's flow) and the library's degree-one primes `FPrime`.
Right side: OpenAI's `OAI.NumberTheory.Langlands.ArithmeticShtukas` (openai/math at a2bbc6fd), unmodified.

What is constructed: the index data (`embOfHom`), from a library prime.
What is NOT constructed and is left as structure fields: any lattice attached to a leg bundle.
-/

noncomputable section
namespace AbsoluteShtukaNotes2.OnePrime
open Grand GaussianFoundations
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.ArithmeticShtukas
open OAI.NumberTheory.Langlands.LatticeModifications OAI.NumberTheory.Langlands.Witt OAI.NumberTheory.Langlands.AG

section Index
variable {F : Type} [Field F] (p : ℕ) [Fact p.Prime]

local notation "k" => AlgebraicClosure (ZMod p)

/-- OURS: OpenAI's `Laurent p k` (their `W(k)[1/p]`) is not the zero ring; their closure of
`ArithmeticShtuka` does not state this, and the injectivity below needs it. -/
instance laurent_nontrivial : Nontrivial (Laurent p k) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro h
  have h0 : (0 : WittVector p k) ∈ Submonoid.powers ((p : ℕ) : WittVector p k) :=
    (IsLocalization.subsingleton_iff (S := Laurent p k)).1 h
  obtain ⟨m, hm⟩ := h0
  exact WittVector.p_nonzero p k (IsReduced.eq_zero _ ⟨m, hm⟩)

/-- FILLED (index set): a homomorphism `F → ℚ_p`, which is what the library's `FPrime F` carries,
gives one of OpenAI's factors `ReturnEmb F p`, through OpenAI's `Algebra ℚ_[p] (Laurent p k)`. -/
def embOfHom (f : F →+* ℚ_[p]) : ReturnEmb F p :=
  ⟨(algebraMap ℚ_[p] (Laurent p k)).comp f, RingHom.injective _⟩

/-- OURS: a factor coming from a homomorphism to `ℚ_p` is fixed by OpenAI's Frobenius permutation of the
factors (Frobenius is the identity on the image of `ℚ_p`). -/
theorem returnPerm_embOfHom (f : F →+* ℚ_[p]) : returnPerm F p (embOfHom p f) = embOfHom p f := by
  apply Subtype.ext
  apply RingHom.ext
  intro x
  exact Laurent.map_algebraMap (p := p) _ (f x)

end Index

section Prime
variable (n : ℕ) [HasField n]

/-- FILLED: a degree-one prime of the library's number field `Fld n` is a factor on OpenAI's side. -/
def embOfPrime (𝔭 : FPrime (Fld n)) : ReturnEmb (Fld n) 𝔭.p := embOfHom (𝔭.p : ℕ) 𝔭.hom

end Prime

section Dictionary
variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n]
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
variable {E : Type} (θ : Equiv.Perm E) (r : ℕ)

/-- NOT FILLED. The data a map "leg bundle at `p` ↦ arithmetic shtuka" would need.
`lat` would attach to each leg bundle a tuple of rank-`r` Witt-vector lattices; the library's `Lin` is an
abstract additive group with a class of subgroups and has no Witt-vector or `p`-adic lattice attached to a
subobject, so we have no candidate for `lat`. `flow_log` says the library's flow at time `log p`
(`LegBundle.twist`) is OpenAI's Frobenius pullback `Shtuka.F`, up to the gauge `clutch`. -/
structure AtPrime where
  lat : LegBundle L n → Lats p r E k
  clutch : LegBundle L n → Gauge r E (Ghost p k)
  flow_log : ∀ B : LegBundle L n,
    Lats.gauge (clutch B) (Shtuka.F p k θ (lat B)) = lat (B.twist (Real.log p))

variable {L n p k θ r}

/-- Conditional, compiled: given such data, every chain of modifications from the lattice of the flowed
bundle to the lattice of the bundle is one of OpenAI's raw shtukas, with `returns` supplied by `flow_log`. -/
def AtPrime.toRaw (D : AtPrime L n p k θ r) (B : LegBundle L n) {w : List (Step r E)} (c : Chain p w k)
    (hs : c.src = D.lat (B.twist (Real.log p))) (ht : c.tgt = D.lat B) : Shtuka.Raw p k θ w where
  chain := c
  clutch := D.clutch B
  returns := by rw [ht, hs]; exact D.flow_log B

variable (L n p k θ r) in
/-- The structure admits the constant standard lattice with trivial gauge, so it does not by itself require
dependence on the bundle.
So a dictionary must also say how `lat` depends on the bundle (for example, that it separates bundles, or
that the number of modifications is the height divided by `log p`); nothing here supplies that. -/
def AtPrime.trivial : AtPrime L n p k θ r where
  lat _ := Lats.std p r E k
  clutch _ := 1
  flow_log _ := by
    rw [Lats.gauge_one]
    exact funext fun _ => Lat.map_std _

end Dictionary
end AbsoluteShtukaNotes2.OnePrime

#print axioms AbsoluteShtukaNotes2.OnePrime.laurent_nontrivial
#print axioms AbsoluteShtukaNotes2.OnePrime.returnPerm_embOfHom
#print axioms AbsoluteShtukaNotes2.OnePrime.embOfPrime
#print axioms AbsoluteShtukaNotes2.OnePrime.AtPrime.toRaw
#print axioms AbsoluteShtukaNotes2.OnePrime.AtPrime.trivial
