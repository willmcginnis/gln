import Motives.AbelianVarieties.Model.Stages
import Motives.AbelianVarieties.Shtukas.Model.CategoryWithReadings
import Motives.AbelianVarieties.Shtukas.Scaling.GaloisOrbit
import Motives.AbelianVarieties.Shtukas.Average.Main
import Motives.AbelianVarieties.Shtukas.Galois.Main
import Motives.AbelianVarieties.Shtukas.State.Main
import Motives.AbelianVarieties.Shtukas.Noise.Main
import Motives.AbelianVarieties.Shtukas.Chart.Nakayama
import Motives.AbelianVarieties.Shtukas.Chart.ShortAverage
import Motives.AbelianVarieties.Shtukas.Shtuka.Main
import Motives.AbelianVarieties.Model.Tables
import Motives.AbelianVarieties.Model.BaseHypothesis
import Motives.AbelianVarieties.Model.GaussianModel
import GaussianModel.Foundations.Motives.ClassicalTheorems.Main

/- AI-assisted follow-up on #238. GLN 9924a353. Apache-2.0.
   This is the short native test. No prior user-supplied modules are needed.
   Please check compilation and the printed axioms of realise_in_base. -/
namespace Height238
open ShtukaTheory
open GaussianFoundations (Lin World)
open GaussianFoundations.Flag (extendedHeight)
open scoped FiniteCoverTheory.Flags
set_option autoImplicit false
variable {L : Lin} [World L] {T : ShtukaTheory.System}
    (J : T.In L)
    (A : (AlgebraicPrime → GaussianFoundations.Flag (L.Sub Unit)) →
      GaussianFoundations.Flag (L.Sub Unit))

def HasRealisation : Prop :=
  ∃ V : HeightedPlaceSystem, V.HasShtukas ∧
    ∃ e : T = V.toSystem,
      let K : V.toSystem.In L := e ▸ J
      (∀ {Ω : Type} (X : V.L Ω), V.ht X = extendedHeight (K.sub X)) ∧
      (∀ {Ω : Type} {C : AlgebraicPrime → V.Flag Ω}, AlgebraicPrime.Simple C →
        GaussianFoundations.Flag.map (V.hn C) K.sub =
          A (fun v => GaussianFoundations.Flag.map (C v) K.sub))

end Height238

namespace Height238
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open GaussianFoundations (Lin World Sheaves Places Bdl ht Neutral rk)
open scoped ENNReal FiniteCoverTheory.Flags
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Zones L}

/-- One set of sites works for all the systems over this L at once. -/
theorem common_scaling_sites (h : HasTables Z) :
    ∃ S : Sites Z.D, ∀ (W : HeightedPlaceSystem) (_ : W.In S), W.HasScaling := by
  obtain ⟨Q, q, st⟩ := h.hasStages
  obtain ⟨S, s⟩ := exists_sites Z.D (P := Q) ((ae_allPlaces Z.D (P := Q)).1 q)
  exact ⟨S, fun W I => (st S s W I).hasScaling⟩

/-- Supply the needed structure on a second system. Only the places change. -/
theorem realise_from_tables (h : HasTables Z) {T : ShtukaTheory.System}
    (J : T.In L) : HasRealisation J Z.hn := by
  obtain ⟨S, scale⟩ := common_scaling_sites h
  let V := ShtukaTheory.Model.world (Z := Z) J S
  let K : V.In S := ShtukaTheory.Model.modelInCategory (Z := Z) J S
  let _ : V.HasScaling := scale V K
  let _ : ElementFunctorNoiseTheory := elementFunctorNoiseTheory_holds
  refine ⟨V, ShtukaTheory.Shtuka.hasShtukas V, rfl, ?_⟩
  exact ⟨(fun {_} => K.ht_eq), (fun {_} {_} => K.hn_eq)⟩


theorem realise_in_base (B : AbelianMotives.Base) {T : ShtukaTheory.System}
    (J : T.In B.L) : HasRealisation J B.zones.hn :=
  realise_from_tables B.tied.hasTables J

theorem realise_generic (B : AbelianMotives.Base)
    {C : GaussianFoundations.Constants B.L} (G : FiniteCoverTheory.Entropy.Gauss C) :
    HasRealisation (insideGeneric G) B.zones.hn :=
  realise_in_base B (insideGeneric G)

#print axioms common_scaling_sites
#print axioms realise_from_tables
#print axioms realise_in_base
#print axioms realise_generic
#check realise_in_base
#check realise_generic
end Height238
