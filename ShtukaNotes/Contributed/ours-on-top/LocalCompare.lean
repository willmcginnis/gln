import GaussianModel.ArthurParameters.ShtukaModuli.ShtukaFamilies
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArithmeticShtuka

/-!
Local shtukas on the two sides (OURS; a comparison of shapes, not a construction of a map).

Left: this library (gln at 9924a353), `ArthurParameters.Carrier.Path`: a frame `g` in `GL n (𝔊.L R)` with
`σ g * rel = g`, where `rel = h * chain` (`h` in the Iwahori subgroup, `chain` a gallery along a word of
affine nodes of a Chevalley group).
Right: OpenAI (openai/math at a2bbc6fd), `ArithmeticShtukas.Shtuka.Raw`: a chain of lattices and a gauge
`clutch` carrying the Frobenius pullback of the last tuple of lattices to the first.

`path_rel` and `raw_matrix` say that each side is governed by the same expression `(σ g)⁻¹ * g`.
`toRaw` assumes a frame-group homomorphism `φ`, its Frobenius compatibility, and a modification chain `c` with
specified endpoints.
-/

noncomputable section
namespace AbsoluteShtukaNotes2.LocalCompare
open ArthurParameters ArthurParameters.Ground
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.ArithmeticShtukas
open OAI.NumberTheory.Langlands.LatticeModifications OAI.NumberTheory.Langlands.AG

section Library
variable {ι n R : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι}
  {G : Chevalley C n} {𝔊 : Ground} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] {w : List C.Node}
  {𝔖 : Carrier.Setup G 𝔊 w}

/-- Library side: for a `Carrier.Path`, the relative position at the end of the word is `(σ g)⁻¹ * g`. -/
theorem path_rel (x : Carrier.Path R 𝔖) :
    x.toShtuka.rel w.length = (𝔊.σ x.frame)⁻¹ * x.frame := by
  have h : 𝔊.σ x.frame * x.toShtuka.rel w.length = x.frame := x.frob
  exact (inv_mul_eq_of_eq_mul h.symm).symm

end Library

section OpenAI
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
variable {r : ℕ} {E : Type} {θ : Equiv.Perm E} {w' : List (Step r E)}

/-- OpenAI side: for a raw shtuka with identity clutch, the matrix in a frame `b` is `(F b)⁻¹ * b`. -/
theorem raw_matrix (x : Shtuka.Raw p k θ w') (h : x.clutch = 1) (b : Gauge r E (Ghost p k)) :
    x.matrix b = (Shtuka.Fg p k θ b)⁻¹ * b := by
  simp [Shtuka.Raw.matrix, Shtuka.Raw.initialFrame, h]

end OpenAI

section Bridge
variable {ι n R : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι}
  {G : Chevalley C n} {𝔊 : Ground} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] {w : List C.Node}
  {𝔖 : Carrier.Setup G 𝔊 w}
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
variable {r : ℕ} {E : Type} {θ : Equiv.Perm E} {w' : List (Step r E)}

/-- Conditional. HYPOTHESES, not constructed: `φ`, a homomorphism from the library's frames to OpenAI's
gauges that carries the library's Frobenius `σ` to OpenAI's `Fg` (`hφ`); and a chain `c` of OpenAI
modifications from the lattices of `σ g` to the lattices of `g`. Then the library path gives an OpenAI
raw shtuka with identity clutch. -/
def toRaw (φ : GL n (𝔊.L R) →* Gauge r E (Ghost p k))
    (hφ : ∀ g, φ (𝔊.σ g) = Shtuka.Fg p k θ (φ g)) (x : Carrier.Path R 𝔖) (c : Chain p w' k)
    (ht : c.tgt = Lats.gauge (φ x.frame) (Lats.std p r E k))
    (hs : c.src = Lats.gauge (φ (𝔊.σ x.frame)) (Lats.std p r E k)) : Shtuka.Raw p k θ w' :=
  Shtuka.identityReturn c (by
    have e : Shtuka.F p k θ (Lats.std p r E k) = Lats.std p r E k := funext fun _ => Lat.map_std _
    rw [hs, ht, Shtuka.F_gauge, e, hφ])

/-- Under the same hypotheses, OpenAI's matrix of that raw shtuka in the frame `φ g` is the image of the
library's relative position. -/
theorem toRaw_matrix (φ : GL n (𝔊.L R) →* Gauge r E (Ghost p k))
    (hφ : ∀ g, φ (𝔊.σ g) = Shtuka.Fg p k θ (φ g)) (x : Carrier.Path R 𝔖) (c : Chain p w' k)
    (ht : c.tgt = Lats.gauge (φ x.frame) (Lats.std p r E k))
    (hs : c.src = Lats.gauge (φ (𝔊.σ x.frame)) (Lats.std p r E k)) :
    (toRaw φ hφ x c ht hs).matrix (φ x.frame) = φ (x.toShtuka.rel w.length) := by
  rw [raw_matrix _ rfl, path_rel, map_mul, map_inv, hφ]

end Bridge
end AbsoluteShtukaNotes2.LocalCompare

#print axioms AbsoluteShtukaNotes2.LocalCompare.path_rel
#print axioms AbsoluteShtukaNotes2.LocalCompare.raw_matrix
#print axioms AbsoluteShtukaNotes2.LocalCompare.toRaw
#print axioms AbsoluteShtukaNotes2.LocalCompare.toRaw_matrix
