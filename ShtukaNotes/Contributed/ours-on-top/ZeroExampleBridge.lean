-- Ours. A consistency check between a contributed example and this folder's theorems.
-- Imports: the contributed module `Flat.Example` (Contributed/asystemoffields-gln-height-geometry/proof/) and
-- this folder's `ZeroHeightCurve.lean`.
import Motives.AbelianVarieties.Shtukas.Flat.Example
import ZeroHeightCurve
open GaussianFoundations ShtukaTheory ShtukaTheory.ModelOverPrimes FiniteCoverTheory.Entropy
open FiniteCoverTheory.Systems.Frame (generic)

/-- The system of the contributed zero-height example has neither `HasScaling` nor `RepresentationHasShtuka`: there
are a `World`, zones, sites `S` and a `HeightedPlaceSystem` `W` with `Nonempty (W.In S)` whose height is zero on every
element, and for that `W` both `W.HasScaling` and `Statement.RepresentationHasShtuka W` fail. The two negations come
from `exists_ht_ne_zero_of_hasScaling` and `exists_ht_ne_zero_of_theoremD` in `ZeroHeightCurve.lean`; the second uses
the library's `elementFunctorNoiseTheory_holds` and a `StateTheory` instance found by instance search. -/
theorem ours_zero_lacks_both : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L)
    (Z : Zones L) (S : Sites Z.D) (W : HeightedPlaceSystem),
    Nonempty (W.In S) ∧ (∀ {Ω : Type} (X : W.L Ω), W.ht X = 0) ∧ ¬ W.HasScaling ∧
      ¬ Statement.RepresentationHasShtuka W := by
  obtain ⟨L, w, s, p, Z, S, C, G, W, I, -, h⟩ := GaussianFoundations.Flat.exists_zero_in
  refine ⟨L, w, s, p, Z, S, W, ⟨I⟩, fun X => (h X).1, fun hs => ?_, fun hD => ?_⟩
  · obtain ⟨Ω, X, hX⟩ := ZeroHeightCurve.exists_ht_ne_zero_of_hasScaling W
    exact hX (h X).1
  · have := elementFunctorNoiseTheory_holds
    obtain ⟨Ω, X, hX⟩ := ZeroHeightCurve.exists_ht_ne_zero_of_theoremD W hD
    exact hX (h X).1

#print axioms GaussianFoundations.Flat.exists_zero_in
#print axioms ours_zero_lacks_both
