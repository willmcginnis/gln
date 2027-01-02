import Motives.AbelianVarieties.Shtukas.Positivity.Statement
import Motives.AbelianVarieties.Shtukas.Shtuka.Vectors
import Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
import Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces
import Motives.AbelianVarieties.MainTheorems

/-!
Notes file of this folder (ShtukaNotes), added 2027-01-02. Compiled at gln 9924a353 (Lean 4.34.1); the axiom reports
list only `propext`, `Classical.choice`, `Quot.sound`.

The last clause of the library's shtuka headline is `∀ m : Positive.Motive, m.IsPositive W`, and `Motive.IsPositive`
quantifies over the data with `Motive.Fixed m W v x q`. For every motive `m` and every `W` with `HasScaling`, the constant
vector `x = 1` with `q = N`, where `m.tr 1 = N`, satisfies `Motive.Fixed` at every spot above a prime outside `m.V.S` whose
Frobenius lies in `m.V.G`. So its field `vec` can hold for a vector that is not zero, a question Xavier Callens left open
(issue 103 of JoseBrox/Absolute-shtukas-reverse-engineering). It says nothing about which other vectors satisfy `vec`.
-/

noncomputable section
namespace ShtukaTheory.Positive
open Filter Topology

variable (m : Motive)

theorem Motive.isOpen_G : IsOpen (m.V.G : Set GalQ) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) ((m.V.cont 0).mono fun _ h => h.1)

theorem Motive.d_one : m.d 1 = 1 := by
  have h := m.d_mul (m.d 1) 1
  rw [mul_one, m.d_d] at h
  simpa using h.symm

/-- The trace of `1` is the size of the matrices. -/
theorem Motive.tr_one : ∃ N : ℕ, m.tr 1 = N := by
  obtain ⟨n, ι, h⟩ := m.character
  refine ⟨n, ?_⟩
  have e := h 1
  rw [map_one, Matrix.trace_one, Fintype.card_fin] at e
  have e' : ((m.tr 1 : ℤ_[2]) : ℚ_[2]) = ((n : ℤ_[2]) : ℚ_[2]) := by rw [PadicInt.coe_natCast]; exact e.symm
  exact Subtype.coe_injective e'

variable [StateTheory] [HeightAverageLaws] (W : HeightedPlaceSystem) [W.HasShtukas]

/-- The field `vec` of `Motive.Fixed` for the constant vector `1`. -/
theorem Motive.vec_one {I : Index} (v : Spot) :
    ∀ᶠ ω in I.nearly fun _ => W.anchored m.V.G v,
      (W.fibre I ω 0).Vec (Shtuka.Z W (fun _ => m.V) 1) (fun i => m.V.conj (W.mover v (ω i)) 1) 0 := by
  have := (m.small I).finite
  have one := Shtuka.Z_one W (I := I) (m.small I) (s := 1) fun _ => one_pos
  refine (W.nearly_anchored (H := fun _ => m.V.G) (.of_forall fun _ => m.isOpen_G) fun _ => v).mono fun ω h => ?_
  intro n t t' hn ht ht' hs
  refine ((W.generic_finer (W.fibre I ω 0)).bdd one n t t' hn ht ht' hs).of_eq (h.mono fun i e => ?_)
  simp only [m.V.conj_map_one e.2]

/-- All of `Motive.Fixed` for `x = 1` and `q = N`. -/
theorem Motive.fixed_one {I : Index} (v : Spot) (prime : v.p.Prime) (notMem : v.p ∉ m.V.S) (degOne : v.frob ∈ m.V.G) :
    ∃ N : ℕ, m.tr 1 = N ∧ m.Fixed W v (fun _ : I => 1) fun _ => N := by
  obtain ⟨N, hN⟩ := m.tr_one
  refine ⟨N, hN, prime, notMem, degOne, .of_forall fun _ => .one_right _, m.vec_one W v, ?_, fun n _ => .of_forall fun i => ?_⟩
  · exact Index.SizeLE.const _
  · rw [m.d_one, one_mul, hN, Int.cast_natCast, sub_self]
    exact zero_mem _

/-- The same with the library's own instances, for every `W` with `HasScaling`. -/
theorem Motive.fixed_one_of_scaling (m : Motive) (W : HeightedPlaceSystem) [W.HasScaling] {I : Index} (v : Spot)
    (prime : v.p.Prime) (notMem : v.p ∉ m.V.S) (degOne : v.frob ∈ m.V.G) :
    ∃ N : ℕ, m.tr 1 = N ∧ m.Fixed W v (fun _ : I => 1) fun _ => N :=
  m.fixed_one W v prime notMem degOne

end ShtukaTheory.Positive

#print axioms ShtukaTheory.Positive.Motive.vec_one
#print axioms ShtukaTheory.Positive.Motive.fixed_one
#print axioms ShtukaTheory.Positive.Motive.fixed_one_of_scaling
