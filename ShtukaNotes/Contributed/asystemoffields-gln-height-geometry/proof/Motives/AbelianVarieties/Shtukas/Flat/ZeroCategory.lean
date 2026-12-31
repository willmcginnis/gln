/-
Every embedded system admits a zero-height realization in the
category with readings. We reconstruct the place data. Merely
overwriting the old height would violate the embedding equation.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import Motives.AbelianVarieties.Shtukas.Flat.Embedding
import Motives.AbelianVarieties.Shtukas.Model.CategoryWithReadings
import GaussianModel.Foundations.Sheaves.Main
import GaussianModel.Foundations.Places.Main

noncomputable section
namespace GaussianFoundations.Flat
open ShtukaTheory ShtukaTheory.ModelOverPrimes MeasureTheory

open Classical in
def divisorOf (f : AlgebraicPrime → ℝ) : Div :=
  if h : AlgebraicPrime.Simple f then ⟨f, h⟩ else 0

theorem divisorOf_eq {f : AlgebraicPrime → ℝ} (h : AlgebraicPrime.Simple f) :
    (divisorOf f).val = f := by
  rw [divisorOf, dite_eq_left h]

def zones (L : Lin) [World L] : Zones (Geometry L) where
  div := divisorOf
  div_add := by
    intro f g h k
    apply Subtype.ext
    change (divisorOf (f + g)).val = (divisorOf f).val + (divisorOf g).val
    rw [divisorOf_eq (f := f + g) (h.add k), divisorOf_eq h, divisorOf_eq k]
  div_smul := by
    intro c f h
    apply Subtype.ext
    change (divisorOf (c • f)).val = c • (divisorOf f).val
    rw [divisorOf_eq (f := c • f) (h.const_mul _), divisorOf_eq h]
  div_inf := by
    intro f g h k
    apply Subtype.ext
    change (divisorOf (f ⊓ g)).val = (divisorOf f).val ⊓ (divisorOf g).val
    rw [divisorOf_eq (f := f ⊓ g) (h.map₂ k (· ⊓ ·) (inf_idem _)), divisorOf_eq h, divisorOf_eq k]
  divisorDegree_div := by
    intro f h
    change (∫ v, (divisorOf f).val v) = _
    rw [divisorOf_eq h]

variable {L : Lin} [World L]

def sites (L : Lin) [World L] : Sites (zones L).D :=
  (exists_sites (zones L).D (P := fun _ => True) fun _ => .of_forall fun _ => trivial).choose

variable {T : System} (J : T.In L)

/-- The underlying System is definitionally unchanged. -/
def realization : HeightedPlaceSystem := ShtukaTheory.Model.world J.flat (sites L)

def realizationIn : (realization J).In (sites L) :=
  ShtukaTheory.Model.modelInCategory J.flat (sites L)

theorem realization_system : (realization J).toSystem = T := rfl

theorem realization_sub {Ω : Type} (X : T.L Ω) :
    (realizationIn J).sub X = J.sub X := rfl

theorem realization_ht {Ω : Type} (X : (realization J).L Ω) :
    (realization J).ht X = 0 :=
  ((realizationIn J).ht_eq X).trans (height_zero _)

theorem exists_zero (J : T.In L) :
    ∃ (W : HeightedPlaceSystem) (_ : W.In (sites L)),
      W.toSystem = T ∧ ∀ {Ω : Type} (X : W.L Ω), W.ht X = 0 :=
  ⟨realization J, realizationIn J, rfl, fun X => realization_ht J X⟩

end GaussianFoundations.Flat
