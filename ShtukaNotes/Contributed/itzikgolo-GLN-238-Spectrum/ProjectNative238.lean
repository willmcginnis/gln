import Mathlib
import GaussianModel.Foundations.LinearAlgebra.Basic
import GaussianModel.Foundations.LinearAlgebra.Lattice
import GaussianModel.Foundations.LinearAlgebra.Rank
import GaussianModel.Foundations.LinearAlgebra.Homomorphisms
import GaussianModel.Foundations.Defs.TensorSubobjectAxioms
import GaussianModel.Foundations.Slopes.Height
import Motives.AbelianVarieties.Shtukas.PrimesAndReadings.AlgebraicPrimes
import GaussianModel.Foundations.Flag.Defs
import GaussianModel.Foundations.Flag.Tails
import GaussianModel.Foundations.Flag.JointLaw
import GaussianModel.Foundations.Flag.MonotoneFunctions
import GaussianModel.Foundations.Flag.CompleteLattice
import GaussianModel.Foundations.Flag.Integrals
import GaussianModel.Foundations.Flag.Map
import GaussianModel.Foundations.Flag.Sum
import GaussianModel.Foundations.Flag.Subquotient
import GaussianModel.Foundations.Flag.Finite
import GaussianModel.Foundations.Flag.Steps
import GaussianModel.Foundations.Flag.Limit
import GaussianModel.Foundations.Flag.TriangleInequality
import GaussianModel.Foundations.Flag.EuclideanFlags
import GaussianModel.Foundations.Flag.Opposite
import GaussianModel.Foundations.Flag.Main
import GaussianModel.Foundations.Classes.GeneratedClasses
import GaussianModel.Foundations.Classes.IntegerMatrices
import GaussianModel.Foundations.Classes.DirectSums
import GaussianModel.Foundations.Classes.Metric
import GaussianModel.Foundations.Classes.PartialEmbeddings
import GaussianModel.Foundations.Sites.Supports
import GaussianModel.Foundations.Sites.Product
import GaussianModel.Foundations.Sites.Independence
import GaussianModel.Foundations.Sites.GridRule
import GaussianModel.Foundations.Sites.Packing
import GaussianModel.Foundations.Sites.SortedChain
import GaussianModel.Foundations.Sites.Binomial
import GaussianModel.Foundations.Sites.Words
import GaussianModel.Foundations.Sites.PermutationStableClasses
import GaussianModel.Foundations.Sites.Main
import GaussianModel.Foundations.Ultralimits.Basic
import GaussianModel.Foundations.Classes.LinearEmbeddings
import GaussianModel.Foundations.Ultralimits.SiteAction
import GaussianModel.Foundations.Galois.Field
import GaussianModel.Foundations.Galois.Action
import GaussianModel.Foundations.Defs.FactorExchange
import GaussianModel.Foundations.Galois.ConstantFieldAxioms
import GaussianModel.MaassForms.RichFields.Basic
import GaussianModel.MaassForms.RichFields.CompleteLattice
import GaussianModel.Foundations.Classes.LinearRelations
import GaussianModel.Foundations.Classes.GraphMaps
import GaussianModel.Foundations.Classes.Transport
import GaussianModel.Foundations.Motives.FlagAutomorphisms
import GaussianModel.Foundations.Motives.FlagGeometry.Defs
import GaussianModel.Foundations.Motives.FlagGeometry.Basic
import GaussianModel.Foundations.Motives.FlagGeometry.YoungConvexFunctions
import GaussianModel.Foundations.Motives.FlagGeometry.Moments
import GaussianModel.Foundations.Motives.FlagGeometry.Completeness
import GaussianModel.Foundations.Motives.FlagGeometry.Height
import GaussianModel.Foundations.Motives.FlagGeometry.NonpositiveCurvature
import GaussianModel.Foundations.Motives.FlagGeometry.Barycentres
import GaussianModel.Foundations.Motives.FlagGeometry.FiniteFlagDensity
import GaussianModel.FiniteCovers.Algebraicity.Flags.Defs
import GaussianModel.FiniteCovers.Algebraicity.Flags.LatticeValuations
import GaussianModel.FiniteCovers.Algebraicity.Flags.Notation
import GaussianModel.FiniteCovers.Algebraicity.Flags.Sums
import GaussianModel.FiniteCovers.Algebraicity.Flags.Basic
import GaussianModel.FiniteCovers.Algebraicity.Flags.Images
import GaussianModel.FiniteCovers.Algebraicity.Flags.DifferenceLaw
import GaussianModel.FiniteCovers.Algebraicity.Flags.Steps
import GaussianModel.FiniteCovers.Algebraicity.Flags.ChordsBarycentres
import GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors
import GaussianModel.FiniteCovers.Algebraicity.Flags.IndependentFlags
import GaussianModel.FiniteCovers.Algebraicity.Flags.Main
import Motives.AbelianVarieties.Flags.Basic
import Motives.AbelianVarieties.Flags.DecreasingFamilies
import Motives.AbelianVarieties.Flags.FlatTriangles
import Motives.AbelianVarieties.Flags.LovaszExtension
import Motives.AbelianVarieties.Flags.MetricUltralimits
import Motives.AbelianVarieties.Flags.UltralimitCone
import Motives.AbelianVarieties.Flags
import Motives.AbelianVarieties.Shtukas.PrimesAndReadings.SpacesOfReadings
import Motives.AbelianVarieties.Shtukas.PrimesAndReadings.Defs
import Motives.AbelianVarieties.Shtukas.Fibre.Index
import Motives.AbelianVarieties.Shtukas.Fibre.Defs
import Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes
import Motives.SquareRootCancellation.Statement
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Weights.Statement
import Motives.Weights.Statement
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Weights.NumberField.Places
import Motives.AbelianVarieties.Weights.NumberField.Places
import Motives.AbelianVarieties.Weights.NumberField.GaloisGroup
import Motives.AbelianVarieties.Shtukas.Galois.Frobenius
import Motives.AbelianVarieties.Shtukas.Galois.Defs
import Motives.AbelianVarieties.Shtukas.Shtuka.RepresentationVirtualLattice
import Motives.AbelianVarieties.Shtukas.Basic.Adic
import Motives.AbelianVarieties.Shtukas.Shtuka.TraceForm
import Motives.AbelianVarieties.Shtukas.Shtuka.Defs
import Motives.AbelianVarieties.Shtukas.Shtuka.Notation
import Motives.AbelianVarieties.Shtukas.Average.MarkingDefs
import Motives.AbelianVarieties.Shtukas.Chart.NakayamaDefs
import Motives.AbelianVarieties.Shtukas.State.Defs
import Motives.AbelianVarieties.Shtukas.Basic.Size
import Motives.AbelianVarieties.Shtukas.Chart.Product
import Motives.AbelianVarieties.Shtukas.State.Basic
import Motives.AbelianVarieties.Shtukas.Average.Defs
import Motives.AbelianVarieties.Shtukas.Shtuka.CovectorsDetermineBox
import Motives.AbelianVarieties.Shtukas.Basic.Measure
import Motives.AbelianVarieties.Shtukas.Scaling.Defs
import Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
import Motives.AbelianVarieties.Shtukas.Basic.AnchoredPlaces
import Motives.AbelianVarieties.Shtukas.Basic.Places
import Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
import Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces
import Motives.AbelianVarieties.Shtukas.Shtuka.SpanningSets
import Motives.AbelianVarieties.Shtukas.Noise.Defs
import Motives.AbelianVarieties.Shtukas.Basic.AdicSize
import Motives.AbelianVarieties.Shtukas.Noise.Basic
import Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps
import Motives.AbelianVarieties.Shtukas.Statement.RepresentationHasShtuka
import Motives.AbelianVarieties.Shtukas.Chart.ReadingPartitions
import Motives.AbelianVarieties.Shtukas.Chart.Events
import Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Motives.AbelianVarieties.Shtukas.Chart.BetaFlags
import Motives.AbelianVarieties.Shtukas.Shtuka.Lemmas
import Motives.AbelianVarieties.Shtukas.Shtuka.Marks
import Motives.AbelianVarieties.Shtukas.Shtuka.Frames
import Motives.AbelianVarieties.Shtukas.Shtuka.AverageOfMarks
import Motives.AbelianVarieties.Shtukas.Shtuka.FrobeniusTranslationDefs
import Motives.AbelianVarieties.Shtukas.Shtuka.ShortConditionDefs
import Motives.AbelianVarieties.Shtukas.Shtuka.CountableMorphismBound
import Motives.AbelianVarieties.Shtukas.Shtuka.Existence
import Motives.AbelianVarieties.Shtukas.LangTheorem.Defs
import Motives.AbelianVarieties.Shtukas.Statement.LangTheorem
import Motives.AbelianVarieties.Shtukas.Shtuka.Vectors
import Motives.AbelianVarieties.Shtukas.Shtuka.Corollaries
import Motives.AbelianVarieties.Shtukas.Chart.Entropy
import Motives.AbelianVarieties.Shtukas.Shtuka.ProjectionToDivisor
import Motives.AbelianVarieties.Shtukas.Shtuka.ChangeOfModulus
import Motives.AbelianVarieties.Shtukas.Galois.Order
import Motives.AbelianVarieties.Shtukas.Galois.SmallIntegerTraces
import Motives.AbelianVarieties.Shtukas.Shtuka.RepresentationHasShtuka
import Reciprocity.FontaineMazur.ClassicalTheorems.EllipticCurves
import AbelianVarieties.EllipticCurves.Defs
import AbelianVarieties.EllipticCurves.Reduction
import AbelianVarieties.EllipticCurves.LiouvilleTheorem
import AbelianVarieties.EllipticCurves.ExtensionFieldPoints
import Reciprocity.FontaineMazur.EllipticCurves.Defs
import Reciprocity.FontaineMazur.Local.Periods.TateCurve.Basis
import AbelianVarieties.EllipticCurves.VeluSum
import AbelianVarieties.EllipticCurves.InvariantDifferential
import AbelianVarieties.EllipticCurves.TorsionPoints
import AbelianVarieties.EllipticCurves.TateAlgorithmTermination
import AbelianVarieties.EllipticCurves.TateBadReductionPoints
import AbelianVarieties.EllipticCurves.DivisionField
import AbelianVarieties.EllipticCurves.GaussLemma
import AbelianVarieties.EllipticCurves.IsogenyPointCount
import Reciprocity.FontaineMazur.EllipticCurves.TateModule
import Reciprocity.FontaineMazur.EllipticCurves.FiniteField.Defs
import Reciprocity.FontaineMazur.EllipticCurves.FiniteField.DegreeMultiplicative
import Reciprocity.FontaineMazur.EllipticCurves.FiniteField.DegreeQuadraticForm
import Reciprocity.FontaineMazur.EllipticCurves.FiniteField.FrobeniusDegree
import Reciprocity.FontaineMazur.EllipticCurves.FiniteField.HasseBound
import AbelianVarieties.EllipticCurves.TateComponentLabels
import AbelianVarieties.EllipticCurves.TateMultiplicativeIndex
import AbelianVarieties.EllipticCurves.CoordinateScaling
import AbelianVarieties.EllipticCurves.TateKodairaType
import AbelianVarieties.EllipticCurves.TateAdditiveIndex
import AbelianVarieties.EllipticCurves.LocalPolynomial
import AbelianVarieties.EllipticCurves.UnramifiedBaseChange
import Reciprocity.FontaineMazur.EllipticCurves.LocalFactors
import AbelianVarieties.EllipticCurves.MaximalUnramifiedSubfield
import AbelianVarieties.EllipticCurves.RamificationGroups
import Reciprocity.FontaineMazur.EllipticCurves.ValuationRing
import AbelianVarieties.EllipticCurves.SingularCubicTorsion
import AbelianVarieties.EllipticCurves.CuspidalCubic
import AbelianVarieties.EllipticCurves.ReductionHomomorphism
import AbelianVarieties.EllipticCurves.ReductionOfIsogenies
import AbelianVarieties.EllipticCurves.HenselianValuation
import AbelianVarieties.EllipticCurves.TameConductor
import Reciprocity.FontaineMazur.EllipticCurves.GoodReduction
import Motives.AbelianVarieties.Covers.Flags.Steps
import Motives.AbelianVarieties.Shtukas.State.AsymptoticMultiplicativity
import Motives.AbelianVarieties.Shtukas.State.ApproximableFlags
import Motives.AbelianVarieties.Shtukas.Average.Flags
import Motives.AbelianVarieties.Shtukas.Average.Tame
import Motives.AbelianVarieties.Shtukas.State.TameFlags
import Motives.AbelianVarieties.Shtukas.State.Rank
import Motives.AbelianVarieties.Shtukas.State.FlagSequences
import Motives.AbelianVarieties.Shtukas.State.BetaVirtualLattice
import Motives.AbelianVarieties.Shtukas.State.LatticeTransferenceShortVectors
import Motives.AbelianVarieties.Shtukas.State.Count
import Motives.AbelianVarieties.Shtukas.State.Main
import Motives.AbelianVarieties.Shtukas.Noise.Balls
import Motives.AbelianVarieties.Shtukas.Noise.Construction
import Motives.AbelianVarieties.Shtukas.Noise.Main
import Motives.AbelianVarieties.Shtukas.Average.Height
import Motives.AbelianVarieties.Shtukas.Average.Fibres
import Motives.AbelianVarieties.Shtukas.Average.LowFlags
import Motives.AbelianVarieties.Shtukas.Average.Mean
import Motives.AbelianVarieties.Shtukas.Chart.Grading
import Motives.AbelianVarieties.Shtukas.Average.Marking
import Motives.AbelianVarieties.Shtukas.Average.Main
import Motives.AbelianVarieties.Model.Stages
import Motives.AbelianVarieties.Shtukas.Model.CategoryWithReadings
import Motives.AbelianVarieties.Shtukas.Scaling.GaloisOrbit
import Motives.AbelianVarieties.Shtukas.Galois.Main
import Motives.AbelianVarieties.Shtukas.Chart.Nakayama
import Motives.AbelianVarieties.Shtukas.Chart.ShortAverage
import Motives.AbelianVarieties.Shtukas.Shtuka.Main
import Motives.AbelianVarieties.Model.Tables
import Motives.AbelianVarieties.Model.BaseHypothesis
import Motives.AbelianVarieties.Model.GaussianModel
import GaussianModel.Foundations.Motives.ClassicalTheorems.Main
import Motives.AbelianVarieties.Shtukas.Model.Defs
/- AI-assisted work for itzikgolo on GLN #238. Revision 9924a353. See README for testing scope. -/

-- kit/Review238
section


-- Module FlagsFor238
section

set_option linter.all false
set_option maxHeartbeats 2400000

-- DerivedFlagsClosed
section




/-!
`DerivedFlags.lean` with its two flag hypotheses discharged.

The coefficient flags `W.β R n t` and the quotient flags `W.quot D` (for every additive subgroup `D` of a finite
group) have every step of height zero, because both are chart flags (`Chart.isChart_digits`, and
`IsEquipartitionReading₂.isChart` applied to the coset relation, whose classes are equal-sized). So the comparisons of
`DerivedFlags.lean` hold with no hypothesis on those flags, and for a system whose height is zero everywhere the fibre
and generic forms of `IsLattice`, `Bdd` and `Vec` agree with no flag hypothesis at all.

Still assumed: finite residue groups, here through `Module.Finite` (library instance `Res.finite`). Whether a
`HeightedPlaceSystem` satisfying `In` can have zero height everywhere is not addressed.

The first part repeats `DerivedFlags.lean` so that this file stands alone.

Notes only: not a Lake target. Written by an AI model (Claude), checked with `lake env lean` and `#print axioms`
at commit 9924a353 (Lean 4.34.1). Not by, and not endorsed by, the author of this library. Apache-2.0, as the library.
-/

open scoped FiniteCoverTheory.Flags

noncomputable section
open Filter Topology GaussianFoundations

namespace DerivedFlagNotes
open ShtukaTheory

variable (W : HeightedPlaceSystem)

/-- Every step of the flag has height zero. -/
def ZeroHeight {Ω : Type} (y : W.Flag Ω) : Prop := ∀ t, W.ht (y t) = 0

/-! ### Repeated from `ZeroHeight.lean`, so that this file stands alone -/

section Repeated


theorem dist_flag_eq {S T : System} (f : S.Hom T) {Ω : Type} [Finite Ω] [Nonempty Ω]
    (y z : S.Flag Ω) (e : ∀ s t, f.sub (y s ⊓ z t) = f.sub (y s) ⊓ f.sub (z t)) :
    dist (f.flag y) (f.flag z) = dist y z := by
  show Flag.d2 _ _ = Flag.d2 _ _
  rw [f.flag_eq_map, f.flag_eq_map]
  exact (f.grade Ω).d2_eq (by simpa using e)

theorem red_sub_inf {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) {X Y : W.L Ω}
    (hX : W.ht X = 0) (hY : W.ht Y = 0) :
    (W.red ω Δ).sub (X ⊓ Y) = (W.red ω Δ).sub X ⊓ (W.red ω Δ).sub Y := by
  have hm := W.meet_neutral ω Δ hX hY
  have hspec := (W.red ω Δ).grade Ω
  have hle := ((W.red ω Δ).subFlagMap₂ (Ω := Ω)).inf_le X Y
  simp only [System.Hom.coe_subFlagMap₂] at hle
  refine eq_of_le_of_rk_le hle ?_
  have := hspec.rk_eq (X ⊓ Y)
  simp only [System.Hom.coe_subFlagMap₂] at this
  rw [this]
  simp only [Preworld.meet] at hm
  exact hm.le

theorem dist_red_flag {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) (y z : W.Flag Ω)
    (hy : ∀ t, W.ht (y t) = 0) (hz : ∀ t, W.ht (z t) = 0) :
    dist ((W.red ω Δ).flag y) ((W.red ω Δ).flag z) = dist y z :=
  dist_flag_eq _ y z fun s t => red_sub_inf W ω Δ (hy s) (hz t)

theorem fibre_same_iff_generic (I : Index) {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    (ω : I → W.Place) (Δ : I → ℝ) (y z : ∀ i, W.Flag (Ω i))
    (hy : ∀ i t, W.ht (y i t) = 0) (hz : ∀ i t, W.ht (z i t) = 0) :
    (W.fibre I ω Δ).Same y z ↔ (W.generic I).Same y z := by
  have k1 : ∀ c i, dist (((W.fibre I ω Δ).red c i).flag (y i)) (((W.fibre I ω Δ).red c i).flag (z i))
      = dist (y i) (z i) := fun c i => dist_red_flag W (ω i) (c * Δ i) (y i) (z i) (hy i) (hz i)
  have k2 : ∀ c i, dist (((W.generic I).red c i).flag (y i)) (((W.generic I).red c i).flag (z i))
      = dist (y i) (z i) := fun c i => dist_flag_eq _ (y i) (z i) fun _ _ => rfl
  simp only [Fibre.Same]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with c hc
    filter_upwards [hc] with i hi
    exact le_of_eq_of_le (k2 c i) (le_of_eq_of_le (k1 c i).symm hi)
  · intro h ε hε
    filter_upwards [h ε hε] with c hc
    filter_upwards [hc] with i hi
    exact le_of_eq_of_le (k1 c i) (le_of_eq_of_le (k2 c i).symm hi)

theorem pair_flag_eq {S T : System} (f : S.Hom T) {Ω : Type} [Finite Ω] [Nonempty Ω]
    (y z : S.Flag Ω) (e : ∀ s t, f.sub (y s ⊓ z t) = f.sub (y s) ⊓ f.sub (z t)) :
    Flag.pair (f.flag y) (f.flag z) = Flag.pair y z := by
  rw [f.flag_eq_map, f.flag_eq_map]
  exact (f.grade Ω).pair_eq (by simpa using e)

theorem fibre_pairing_eq_generic (I : Index) {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    (ω : I → W.Place) (Δ : I → ℝ) (y z : ∀ i, W.Flag (Ω i))
    (hy : ∀ i t, W.ht (y i t) = 0) (hz : ∀ i t, W.ht (z i t) = 0) :
    (W.fibre I ω Δ).pairing y z = (W.generic I).pairing y z := by
  have k1 : ∀ c i, Flag.pair (((W.fibre I ω Δ).red c i).flag (y i)) (((W.fibre I ω Δ).red c i).flag (z i))
      = Flag.pair (y i) (z i) := fun c i =>
    pair_flag_eq _ (y i) (z i) fun s t => red_sub_inf W (ω i) (c * Δ i) (hy i s) (hz i t)
  have k2 : ∀ c i, Flag.pair (((W.generic I).red c i).flag (y i)) (((W.generic I).red c i).flag (z i))
      = Flag.pair (y i) (z i) := fun c i => pair_flag_eq _ (y i) (z i) fun _ _ => rfl
  simp only [Fibre.pairing, k1, k2]

end Repeated

variable {W}
variable {Ω Ω' : Type} [Finite Ω] [Nonempty Ω]

theorem ht_inf_zero {X Y : W.L Ω} (hX : W.ht X = 0) (hY : W.ht Y = 0) : W.ht (X ⊓ Y) = 0 := by
  have h := W.ht_submod X Y
  rw [hX, hY, add_zero] at h
  exact (add_eq_zero.1 (nonpos_iff_eq_zero.1 h)).1

theorem ht_sup_zero {X Y : W.L Ω} (hX : W.ht X = 0) (hY : W.ht Y = 0) : W.ht (X ⊔ Y) = 0 := by
  have h := W.ht_submod X Y
  rw [hX, hY, add_zero] at h
  exact (add_eq_zero.1 (nonpos_iff_eq_zero.1 h)).2

theorem ht_finset_inf_zero {ι : Type} (s : Finset ι) (Y : ι → W.L Ω) (h : ∀ i, W.ht (Y i) = 0) :
    W.ht (s.inf Y) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using W.ht_top Ω
  | insert a s _ ih => rw [Finset.inf_insert]; exact ht_inf_zero (h a) ih

theorem ht_glb_zero {ι : Type} (Y : ι → W.L Ω) (h : ∀ i, W.ht (Y i) = 0) : W.ht (Flag.glb Y) = 0 := by
  by_contra hne
  have hpos : (0 : ENNReal) < W.ht (Flag.glb Y) := pos_iff_ne_zero.2 hne
  have ev := (Flag.tendsto_finset_inf_glb Y).eventually (W.height_lowerSemicontinuous Ω _ _ hpos)
  obtain ⟨s, hs⟩ := ev.exists
  rw [ht_finset_inf_zero s Y h] at hs
  exact lt_irrefl _ hs

theorem zeroHeight_move (e : Ω ≃ Ω') {y : W.Flag Ω} (hy : ZeroHeight W y) : ZeroHeight W (W.move e y) := by
  intro t
  rw [W.toSystem.move_eq e y, Flag.map_apply, System.coe_mapM, W.ht_map]
  exact hy t

theorem zeroHeight_oplus [Finite Ω'] [Nonempty Ω'] {y : W.Flag Ω} {y' : W.Flag Ω'}
    (hy : ZeroHeight W y) (hy' : ZeroHeight W y') : ZeroHeight W (W.oplus y y') := by
  intro t
  rw [W.toSystem.oplus_eq_map y y', Flag.add_apply]
  refine ht_glb_zero _ fun a => ht_sup_zero ?_ ?_
  · rw [Flag.map_apply, System.coe_inlFlagMap₃, W.ht_inl]; exact hy _
  · rw [Flag.map_apply, System.coe_inrFlagMap₃, Spaces.inr_apply, W.ht_map, W.ht_inl]; exact hy' _

theorem zeroHeight_chart {ι : Type} [Finite ι] {q : ι → Setoid Ω} (c : ι → ℝ) (hq : IsChart q) :
    ZeroHeight W (W.chart q c) := fun t => W.ht_chart c t hq

omit [Finite Ω] [Nonempty Ω] in
theorem isChart_bot' : IsChart fun _ : Unit => (⊥ : Setoid Ω) := by
  refine ⟨fun x y h => ?_, fun a => ⟨(a ()).out, funext fun _ => Quotient.out_eq _⟩⟩
  exact Quotient.exact (congrFun h ())

theorem zeroHeight_whole (b : ℝ) : ZeroHeight W (W.whole Ω b) := zeroHeight_chart _ isChart_bot'

theorem zeroHeight_zero : ZeroHeight W (0 : W.Flag Ω) := by
  intro t
  rw [Flag.zero_apply]
  split_ifs
  · exact W.ht_top Ω
  · exact W.ht_bot Ω


/-! ### The comparisons in the statement, for zero-height inputs -/

section Comparisons
variable (W)
variable {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]
  [∀ i, Finite (X i)] [∀ i, Finite (X' i)] (ω : I → W.Place) (Δ : I → ℝ)

theorem mor_fibre_iff_generic (Y : ∀ i, W.Flag (X i)) (Y' : ∀ i, W.Flag (X' i)) (f : ∀ i, X i →+ X' i)
    (hY : ∀ i, ZeroHeight W (Y i)) (hY' : ∀ i, ZeroHeight W (Y' i)) :
    (W.fibre I ω Δ).Mor Y Y' f ↔ (W.generic I).Mor Y Y' f :=
  fibre_same_iff_generic W I ω Δ _ _
    (fun i => zeroHeight_move _ (zeroHeight_oplus (hY i) (hY' i))) (fun i => zeroHeight_oplus (hY i) (hY' i))

theorem pairing_fibre_eq_generic (Y Z : ∀ i, W.Flag (X i))
    (hY : ∀ i, ZeroHeight W (Y i)) (hZ : ∀ i, ZeroHeight W (Z i)) :
    (W.fibre I ω Δ).pairing Y Z = (W.generic I).pairing Y Z :=
  fibre_pairing_eq_generic W I ω Δ Y Z hY hZ

theorem state_fibre_iff_generic (Y : ∀ i, W.Flag (X i)) (hY : ∀ i, ZeroHeight W (Y i)) :
    (W.fibre I ω Δ).State Y ↔ (W.generic I).State Y := by
  have hw : ∀ b : ℝ, ∀ i, ZeroHeight W (W.whole (X i) b) := fun b i => zeroHeight_whole b
  have hz : ∀ i, ZeroHeight W (0 : W.Flag (X i)) := fun i => zeroHeight_zero
  have m := fun (A B : ∀ i, W.Flag (X i)) hA hB => mor_fibre_iff_generic W ω Δ A B (fun _ => .id _) hA hB
  have p := fun (A B : ∀ i, W.Flag (X i)) hA hB => pairing_fibre_eq_generic W ω Δ A B hA hB
  constructor
  · intro h
    exact ⟨h.finite, h.sample, h.tame, h.mean, (m _ _ hY hY).1 h.self, (m _ _ hz hY).1 h.zero,
      let ⟨b, hb, k⟩ := h.whole; ⟨b, hb, (m _ _ hY (hw _)).1 k⟩,
      by rw [← p _ _ hY (hw 1), ← p _ _ hY (hw (-1))]; exact h.cancel⟩
  · intro h
    exact ⟨h.finite, h.sample, h.tame, h.mean, (m _ _ hY hY).2 h.self, (m _ _ hz hY).2 h.zero,
      let ⟨b, hb, k⟩ := h.whole; ⟨b, hb, (m _ _ hY (hw _)).2 k⟩,
      by rw [p _ _ hY (hw 1), p _ _ hY (hw (-1))]; exact h.cancel⟩

theorem box_fibre_iff_generic (Y : ∀ i, W.Flag (X i)) (D : ∀ i, AddSubgroup (X i))
    (hY : ∀ i, ZeroHeight W (Y i)) (hD : ∀ i, ZeroHeight W (W.quot (D i))) :
    (W.fibre I ω Δ).Box Y D ↔ (W.generic I).Box Y D := by
  have p := fun (A B : ∀ i, W.Flag (X i)) hA hB => pairing_fibre_eq_generic W ω Δ A B hA hB
  constructor
  · intro h
    refine ⟨(state_fibre_iff_generic W ω Δ Y hY).1 h.toState, ?_⟩
    have := h.opp
    simp only [p _ _ hY hY, p _ _ hY hD, p _ _ hD hD] at this
    exact this
  · intro h
    refine ⟨(state_fibre_iff_generic W ω Δ Y hY).2 h.toState, ?_⟩
    have := h.opp
    simp only [p _ _ hY hY, p _ _ hY hD, p _ _ hD hD]
    exact this

variable {R M M' : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [∀ n, Finite (Res R M n)] [∀ n, Finite (Res R M' n)]

theorem bdd_fibre_iff_generic (Y : I → W.Boxes R M) (Y' : I → W.Boxes R M') (f : I → M →ₗ[R] M') (a : ℝ)
    (hY : ∀ i n t, ZeroHeight W (Y i n t)) (hY' : ∀ i n t, ZeroHeight W (Y' i n t)) :
    (W.fibre I ω Δ).Bdd Y Y' f a ↔ (W.generic I).Bdd Y Y' f a := by
  constructor
  · intro h n t t' hn le le' sz
    exact (mor_fibre_iff_generic W ω Δ _ _ _ (fun i => hY i _ _) (fun i => hY' i _ _)).1 (h n t t' hn le le' sz)
  · intro h n t t' hn le le' sz
    exact (mor_fibre_iff_generic W ω Δ _ _ _ (fun i => hY i _ _) (fun i => hY' i _ _)).2 (h n t t' hn le le' sz)

theorem vec_fibre_iff_generic [∀ n, Finite (Res R R n)] (Y : I → W.Boxes R M) (x : I → M) (a : ℝ)
    (hβ : ∀ n t, ZeroHeight W (W.β R n t)) (hY : ∀ i n t, ZeroHeight W (Y i n t)) :
    (W.fibre I ω Δ).Vec Y x a ↔ (W.generic I).Vec Y x a :=
  bdd_fibre_iff_generic W ω Δ _ Y _ a (fun _ n t => hβ n t) hY

theorem isLattice_fibre_iff_generic (Y : I → W.Boxes R M)
    (hY : ∀ i n t, ZeroHeight W (Y i n t))
    (hD : ∀ n t, ZeroHeight W (W.quot (Res.down R M n t).ker)) :
    (W.fibre I ω Δ).IsLattice Y ↔ (W.generic I).IsLattice Y := by
  constructor
  · intro h
    exact ⟨fun n t hn le => (box_fibre_iff_generic W ω Δ _ _ (fun i => hY i _ _) (fun i => hD _ _)).1 (h.box n t hn le),
      fun m a sz => (bdd_fibre_iff_generic W ω Δ Y Y _ a hY hY).1 (h.smul m a sz),
      fun n n' t hn le le' => (mor_fibre_iff_generic W ω Δ _ _ _ (fun i => hY i _ _) (fun i => hY i _ _)).1 (h.down n n' t hn le le')⟩
  · intro h
    exact ⟨fun n t hn le => (box_fibre_iff_generic W ω Δ _ _ (fun i => hY i _ _) (fun i => hD _ _)).2 (h.box n t hn le),
      fun m a sz => (bdd_fibre_iff_generic W ω Δ Y Y _ a hY hY).2 (h.smul m a sz),
      fun n n' t hn le le' => (mor_fibre_iff_generic W ω Δ _ _ _ (fun i => hY i _ _) (fun i => hY i _ _)).2 (h.down n n' t hn le le')⟩

/-- For a zero-height family of boxes, the `value` clause of `ShtukaOf` (lattice in every fibre) follows from the
`low` clause (lattice generically). -/
theorem value_of_low (Y : I → W.Boxes R M) (s : I → ℝ) (hY : ∀ i n t, ZeroHeight W (Y i n t))
    (hD : ∀ n t, ZeroHeight W (W.quot (Res.down R M n t).ker)) (h : W.LowLattice Y s) :
    (W.fibre I ω Δ).IsLattice Y :=
  (isLattice_fibre_iff_generic W ω Δ Y hY hD).2 h.toIsLattice

end Comparisons

/-! ### The two flag hypotheses, discharged -/

section Discharge

/-- The classes of the coset relation of an additive subgroup are equal-sized. -/
theorem equipartition_leftRel {X : Type} [AddCommGroup X] (D : AddSubgroup X) :
    IsEquipartitionReading₂ (QuotientAddGroup.leftRel D) := by
  have key : ∀ x : X, Nat.card {y // QuotientAddGroup.leftRel D x y} = Nat.card D := fun x =>
    Nat.card_congr ((Equiv.addLeft (-x)).subtypeEquiv fun y => by
      rw [QuotientAddGroup.leftRel_apply]; rfl)
  intro x x'
  rw [key, key]

variable (W : HeightedPlaceSystem)

theorem zeroHeight_quot {X : Type} [AddCommGroup X] [Finite X] (D : AddSubgroup X) :
    ZeroHeight W (W.quot D) :=
  fun t => W.ht_chart _ t (equipartition_leftRel D).isChart

theorem zeroHeight_β (R : Type) [CommRing R] [Adic R] (n t : ℕ) [Finite (Res R R n)] :
    ZeroHeight W (W.β R n t) :=
  fun s => W.ht_chart _ s (Chart.isChart_digits R n t)

variable {I : Index} (ω : I → W.Place) (Δ : I → ℝ)
variable {R M M' : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [Module.Finite R M] [Module.Finite R M']

theorem vec_fibre_iff_generic_closed (Y : I → W.Boxes R M) (x : I → M) (a : ℝ)
    (hY : ∀ i n t, ZeroHeight W (Y i n t)) :
    (W.fibre I ω Δ).Vec Y x a ↔ (W.generic I).Vec Y x a :=
  vec_fibre_iff_generic W ω Δ Y x a (fun n t => zeroHeight_β W R n t) hY

theorem isLattice_fibre_iff_generic_closed (Y : I → W.Boxes R M) (hY : ∀ i n t, ZeroHeight W (Y i n t)) :
    (W.fibre I ω Δ).IsLattice Y ↔ (W.generic I).IsLattice Y :=
  isLattice_fibre_iff_generic W ω Δ Y hY fun n t => zeroHeight_quot W _

theorem value_of_low_closed (Y : I → W.Boxes R M) (s : I → ℝ) (hY : ∀ i n t, ZeroHeight W (Y i n t))
    (h : W.LowLattice Y s) : (W.fibre I ω Δ).IsLattice Y :=
  (isLattice_fibre_iff_generic_closed W ω Δ Y hY).2 h.toIsLattice

/-- If the height is zero everywhere, the fibre and generic forms of every comparison in `ShtukaOf` agree, for all
boxes, with no hypothesis on any flag. -/
theorem comparisons_of_ht_zero (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0)
    (Y : I → W.Boxes R M) (Y' : I → W.Boxes R M') (f : I → M →ₗ[R] M') (g : I → M →ₗ[R] R) (x : I → M) (a : ℝ) :
    ((W.fibre I ω Δ).IsLattice Y ↔ (W.generic I).IsLattice Y) ∧
    ((W.fibre I ω Δ).Bdd Y Y' f a ↔ (W.generic I).Bdd Y Y' f a) ∧
    ((W.fibre I ω Δ).Vec Y x a ↔ (W.generic I).Vec Y x a) ∧
    ((W.fibre I ω Δ).Bdd Y (fun _ => W.β R) g a ↔ (W.generic I).Bdd Y (fun _ => W.β R) g a) :=
  ⟨isLattice_fibre_iff_generic_closed W ω Δ Y fun _ _ _ _ => h0 _ _,
   bdd_fibre_iff_generic W ω Δ Y Y' f a (fun _ _ _ _ => h0 _ _) (fun _ _ _ _ => h0 _ _),
   vec_fibre_iff_generic_closed W ω Δ Y x a fun _ _ _ _ => h0 _ _,
   bdd_fibre_iff_generic W ω Δ Y (fun _ => W.β R) g a (fun _ _ _ _ => h0 _ _) (fun _ _ _ _ => h0 _ _)⟩

/-- If the height is zero everywhere, the `value` clause of `ShtukaOf` follows from its `low` clause. -/
theorem value_of_low_of_ht_zero (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) (Y : I → W.Boxes R M) (s : I → ℝ)
    (h : W.LowLattice Y s) : (W.fibre I ω Δ).IsLattice Y :=
  value_of_low_closed W ω Δ Y s (fun _ _ _ _ => h0 _ _) h

end Discharge

end DerivedFlagNotes

#print axioms DerivedFlagNotes.ht_inf_zero
#print axioms DerivedFlagNotes.ht_sup_zero
#print axioms DerivedFlagNotes.ht_finset_inf_zero
#print axioms DerivedFlagNotes.ht_glb_zero
#print axioms DerivedFlagNotes.zeroHeight_move
#print axioms DerivedFlagNotes.zeroHeight_oplus
#print axioms DerivedFlagNotes.zeroHeight_chart
#print axioms DerivedFlagNotes.zeroHeight_whole
#print axioms DerivedFlagNotes.zeroHeight_zero
#print axioms DerivedFlagNotes.mor_fibre_iff_generic
#print axioms DerivedFlagNotes.pairing_fibre_eq_generic
#print axioms DerivedFlagNotes.state_fibre_iff_generic
#print axioms DerivedFlagNotes.box_fibre_iff_generic
#print axioms DerivedFlagNotes.bdd_fibre_iff_generic
#print axioms DerivedFlagNotes.vec_fibre_iff_generic
#print axioms DerivedFlagNotes.isLattice_fibre_iff_generic
#print axioms DerivedFlagNotes.value_of_low
#print axioms DerivedFlagNotes.equipartition_leftRel
#print axioms DerivedFlagNotes.zeroHeight_quot
#print axioms DerivedFlagNotes.zeroHeight_β
#print axioms DerivedFlagNotes.vec_fibre_iff_generic_closed
#print axioms DerivedFlagNotes.isLattice_fibre_iff_generic_closed
#print axioms DerivedFlagNotes.value_of_low_closed
#print axioms DerivedFlagNotes.comparisons_of_ht_zero
#print axioms DerivedFlagNotes.value_of_low_of_ht_zero

end
end


end


-- Module Recheck238
section

set_option linter.all false
set_option maxHeartbeats 2400000

-- HeightGLN
section

/-!
# Height and exact-depth separation, constantterm/gln issue 238

Target source: constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
Use the solution modules above, never the comparator's Challenge module.

The mathematical inputs are explicit. This section does not construct an elliptic curve
representation, prove an open-image theorem, or supply the good pair of anchors.
The transfer to other sites is outside this file. Later sections prove the pair criterion from CM data.
-/

open scoped FiniteCoverTheory.Flags
open Filter Topology ShtukaTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false
namespace Height238
variable [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws]

/-- It suffices to find a nonzero value on a finite nonempty domain. -/
def HasNonzero (W : HeightedPlaceSystem) : Prop :=
  ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : W.L Ω, W.ht X ≠ 0

/-- The reverse of generic fineness follows directly from the neutral-meet law. -/
theorem fibre_finer_generic {W : HeightedPlaceSystem} {I : Index}
    (h : ¬ HasNonzero W) (ω : I → W.Place) (s : I → ℝ) :
    (W.fibre I ω s).Finer (W.generic I) := by
  have h0 : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (X : W.L Ω), W.ht X = 0 := by
    intro Ω hfin hne X
    exact Classical.byContradiction fun hn => h ⟨Ω, hfin, hne, X, hn⟩
  intro c _
  exact Eventually.of_forall fun _ => Eventually.of_forall fun i Ω _ _ X Y =>
    (W.meet_neutral (ω i) (c * s i) (h0 Ω X) (h0 Ω Y)).le

section Separation

variable {W : HeightedPlaceSystem} {I : Index}
  {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Free R M]
  {Y : I → W.Boxes R M} {x y : I → M} {n : I → ℕ} {ν : ℝ}

/-- At positive normalized depth, two generic short vectors cannot first differ
at the next digit. Both the lattice and the vector predicates are those of gln. -/
theorem no_generic_pair
    (l : (W.generic I).IsLattice Y)
    (hx : (W.generic I).Vec Y x 0) (hy : (W.generic I).Vec Y y 0)
    (hs : I.PowSize R n ν) (hν : 0 < ν)
    (hlo : ∀ᶠ i in I.𝒰, x i - y i ∈ mults R M (n i))
    (hhi : ∀ᶠ i in I.𝒰, x i - y i ∉ mults R M (n i + 1)) : False := by
  have hn : I.Modulus n := Index.HasSize.modulus (R := R) hs
  have hn' : I.Modulus (fun i => n i + 1) := hn.add (.const 1)
  have hnull : I.Null R (fun i => x i - y i) :=
    (hx.sub hy).null_of_mem l hs hν hlo
  obtain ⟨i, hmem, hnot⟩ := ((hnull _ hn').and hhi).exists
  exact hnot hmem

/-- Different fibres are allowed. The comparison needs no equality of the
observations or of their exceptional sets. -/
theorem nonzero_of_fibre_pair {ω ω' : I → W.Place} {s s' : I → ℝ}
    (l : (W.generic I).IsLattice Y)
    (hx : (W.fibre I ω s).Vec Y x 0) (hy : (W.fibre I ω' s').Vec Y y 0)
    (hs : I.PowSize R n ν) (hν : 0 < ν)
    (hlo : ∀ᶠ i in I.𝒰, x i - y i ∈ mults R M (n i))
    (hhi : ∀ᶠ i in I.𝒰, x i - y i ∉ mults R M (n i + 1)) : HasNonzero W := by
  by_contra h
  have hx' : (W.generic I).Vec Y x 0 := (fibre_finer_generic h ω s).bdd hx
  have hy' : (W.generic I).Vec Y y 0 := (fibre_finer_generic h ω' s').bdd hy
  exact no_generic_pair l hx' hy' hs hν hlo hhi

end Separation

section Observations

open Weights.Statement
open ShtukaTheory.Statement (Spanned matrixOf GoodPrime FrobAt ShtukaOf)

variable {W : HeightedPlaceSystem} {I : Index}
  {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
  {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V]
  [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
  {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V}

/-- The remaining selection problem is stated at the exact quantifier strength
needed by the 'short' field. The exceptional sets may depend on the index. -/
def PairOutside (W : HeightedPlaceSystem)
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V) (p : ℕ) (n : I → ℕ) : Prop :=
  ∀ E : I → Set W.Place, (∀ i, MeasurableSet (E i)) →
    Tendsto (fun i => W.above p (E i)) I.𝒰 (𝓝 0) →
    ∃ (ω ω' : I → W.Place) (F F' : I → NumberFieldGaloisGroup K),
      (∀ᶠ i in I.𝒰, ω i ∉ E i) ∧ (∀ᶠ i in I.𝒰, ω' i ∉ E i) ∧
      FrobAt W ρ ω F ∧ FrobAt W ρ ω' F' ∧
      (∀ᶠ i in I.𝒰, matrixOf ρ (F i) - matrixOf ρ (F' i) ∈ mults ℤ_[ℓ] (Spanned ρ) (n i)) ∧
      (∀ᶠ i in I.𝒰, matrixOf ρ (F i) - matrixOf ρ (F' i) ∉ mults ℤ_[ℓ] (Spanned ρ) (n i + 1))

/-- The input uses actual Galois observations. Only 'low' and 'short' are used. -/
theorem nonzero_of_short
    [Module.Finite ℤ_[ℓ] (Spanned ρ)] [Module.Free ℤ_[ℓ] (Spanned ρ)]
    {θ ν : ℝ} {tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]}
    {Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)} {s : I → ℝ} {p : ℕ} {n : I → ℕ}
    (hz : ShtukaOf W ρ θ tr Z I s) (hp : GoodPrime ρ p)
    (hs : I.PowSize ℤ_[ℓ] n ν) (hν : 0 < ν)
    (hpair : PairOutside W ρ p (I := I) n) : HasNonzero W := by
  have hshort := hz.short (fun _ => p) 0 (.const _) (.of_forall fun _ => hp)
  obtain ⟨E, hm, he, outside⟩ := Index.exists_measurable_of_nearly hshort
  obtain ⟨ω, ω', F, F', ho, ho', hf, hf', hlo, hhi⟩ := hpair E hm he
  have hx := outside ω ho F hf
  have hy := outside ω' ho' F' hf'
  simp only [mul_zero] at hx hy
  exact nonzero_of_fibre_pair hz.low.toIsLattice hx hy hs hν hlo hhi

/-- One test representation and the good-pair assertion suffice for the
obstruction used by 'transfer'. The finite and free module instances come
from the repository's construction of a Galois order. -/
theorem obstruction_of_pairs
    [FiniteDimensional ℚ_[ℓ] V] [Nontrivial V]
    {C θ ν : ℝ} {p : ℕ} {n : I → ℕ}
    (hρ : IsNumberFieldGaloisRepresentation ρ) (ss : ρ.IsSemisimpleRepresentation)
    (hθ : 0 ≤ θ)
    (htrace : ∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ →
      SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ))
    (hp : GoodPrime ρ p) (hs : I.PowSize ℤ_[ℓ] n ν) (hν : 0 < ν)
    (hpair : ∀ W : HeightedPlaceSystem, PairOutside W ρ p (I := I) n) :
    ∀ W : HeightedPlaceSystem,
      ShtukaTheory.Statement.RepresentationHasShtuka W → HasNonzero W := by
  intro W hD
  obtain ⟨_, _, _, _, _, _, small⟩ :=
    ShtukaTheory.Shtuka.ShtukaCorollaries.exists_rep hρ ss htrace
  letI : Module.Finite ℤ_[ℓ] (Spanned ρ) := (small I).finite
  letI : Module.Free ℤ_[ℓ] (Spanned ρ) := (small I).free
  obtain ⟨tr, Z, _, hZ⟩ := hD ℓ K V ρ C θ hρ ss hθ htrace
  exact nonzero_of_short (hZ I (fun _ => 1) (fun _ => one_pos)) hp hs hν (hpair W)

end Observations

#print axioms no_generic_pair
#print axioms nonzero_of_fibre_pair
#print axioms nonzero_of_short
#print axioms obstruction_of_pairs
end Height238

end

-- Anchor238
section

/-!
# Selecting two good anchors for constantterm/gln issue 238

The observable c need not respect multiplication. We pull a set of missing
values back along two maps with the same law. The exceptional set and the
almost-everywhere condition need not be measurable.
-/

open Filter MeasureTheory Topology

namespace Anchor238

theorem good_pair {X G D : Type*} [MeasurableSpace X] [MeasurableSpace G] [Group G]
    {μ : Measure X} {ν : Measure G} [IsProbabilityMeasure μ]
    {a : X → G} (ha : MeasurePreserving a μ ν)
    (c : G → D) (hc : ∀ S : Set D, MeasurableSet (c ⁻¹' S))
    (g : G) (hg : MeasurePreserving (fun z : G => z * g) ν ν)
    {good : X → Prop} (hgood : ∀ᵐ x ∂μ, good x)
    {E : Set X} (hE : μ E + μ E < 1) :
    ∃ x y : X, good x ∧ x ∉ E ∧ good y ∧ y ∉ E ∧ c (a y) = c (a x * g) := by
  classical
  let missing : Set D := {d | ¬ ∃ y : X, good y ∧ y ∉ E ∧ c (a y) = d}
  let B : Set G := c ⁻¹' missing
  have hB : MeasurableSet B := hc missing
  have hsmall : ν B ≤ μ E := by
    rw [← ha.measure_preimage hB.nullMeasurableSet]
    apply measure_mono_ae
    filter_upwards [hgood] with x hx
    intro hmiss
    by_contra hxe
    exact hmiss ⟨x, hx, hxe, rfl⟩
  let b : X → G := fun x => a x * g
  have hb : MeasurePreserving b μ ν := hg.comp ha
  have hbound : μ (b ⁻¹' B) ≤ μ E :=
    (hb.measure_preimage hB.nullMeasurableSet).le.trans hsmall
  by_contra hn
  have hcover : μ Set.univ ≤ μ (E ∪ b ⁻¹' B) := by
    apply measure_mono_ae
    filter_upwards [hgood] with x hx
    intro _
    by_cases he : x ∈ E
    · exact Or.inl he
    · right
      show ¬ ∃ y : X, good y ∧ y ∉ E ∧ c (a y) = c (a x * g)
      rintro ⟨y, hy, hye, heq⟩
      exact hn ⟨x, y, hx, he, hy, hye, heq⟩
  have hle := hcover.trans ((measure_union_le _ _).trans (add_le_add le_rfl hbound))
  rw [measure_univ] at hle
  exact (not_lt_of_ge hle) hE

/-- Select anchor sequences when both the observation and the prescribed
translation vary with the index. The conclusion holds along any filter. -/
theorem good_pair_sequence {ι : Type*} {l : Filter ι}
    {X G : Type*} {D : ι → Type*} [Nonempty X]
    [MeasurableSpace X] [MeasurableSpace G] [Group G]
    {μ : Measure X} {ν : Measure G} [IsProbabilityMeasure μ]
    {a : X → G} (ha : MeasurePreserving a μ ν)
    (c : ∀ i, G → D i) (hc : ∀ i (S : Set (D i)), MeasurableSet (c i ⁻¹' S))
    (g : ι → G) (hg : ∀ i, MeasurePreserving (fun z : G => z * g i) ν ν)
    {good : X → Prop} (hgood : ∀ᵐ x ∂μ, good x)
    {E : ι → Set X} (hE : Tendsto (fun i => μ (E i)) l (𝓝 0)) :
    ∃ x y : ι → X, ∀ᶠ i in l, good (x i) ∧ x i ∉ E i ∧ good (y i) ∧ y i ∉ E i ∧
      c i (a (y i)) = c i (a (x i) * g i) := by
  classical
  have small : ∀ᶠ i in l, μ (E i) + μ (E i) < 1 :=
    (hE.add hE).eventually_lt_const (by simp)
  choose! x y hxy using fun i (hi : μ (E i) + μ (E i) < 1) =>
    good_pair ha (c i) (hc i) (g i) (hg i) hgood hi
  exact ⟨x, y, small.mono hxy⟩

#print axioms good_pair
#print axioms good_pair_sequence

end Anchor238

end

-- Gap238
section

/-!
A diagonal lemma for a uniform-gap strengthening of issue 238.

H s m t u is a step height at positive scale s, depth m, box index t and
real cut u. We do not assume any properties of the heights. This file
proves only the quantifier reduction. The obstruction to such a sequence
of zero windows must be supplied by the arithmetic or geometric argument.
-/

namespace GLN238
open Filter Asymptotics

variable {E : Type*} [Zero E] (H : ℝ → ℕ → ℕ → ℝ → E)

def Live (s : ℝ) (m : ℕ) : Prop :=
  ∃ t ≤ m, ∃ u : ℝ, H s m t u ≠ 0

def UniformGap : Prop :=
  ∃ C : ℕ, 1 < C ∧ ∃ N : ℕ, ∀ r ≥ N, ∀ s : ℝ, 0 < s →
    ∃ m : ℕ, r < m ∧ m ≤ C*r ∧ Live H s m

/-- Failure gives a single bad window for each successive integer factor.
Both endpoints are chosen before the modulus sequence is known. -/
theorem zero_windows (hGapFailure : ¬ UniformGap H) :
    ∃ (r : ℕ → ℕ) (s : ℕ → ℝ), ∀ i,
      i+1 ≤ r i ∧ 0 < s i ∧ ∀ m : ℕ, r i < m → m ≤ (i+2)*r i →
        ∀ t ≤ m, ∀ u : ℝ, H (s i) m t u = 0 := by
  classical
  have bad (i : ℕ) : ∃ (r : ℕ) (s : ℝ), i+1 ≤ r ∧ 0 < s ∧
      ∀ m : ℕ, r < m → m ≤ (i+2)*r → ∀ t ≤ m, ∀ u : ℝ, H s m t u = 0 := by
    by_contra no
    apply hGapFailure
    refine ⟨i+2, by omega, i+1, ?_⟩
    intro r hr s hs
    by_contra missing
    apply no
    refine ⟨r, s, hr, hs, ?_⟩
    intro m lo hi t ht u
    by_contra nonzero
    exact missing ⟨m, lo, hi, t, ht, u, nonzero⟩
  choose r s hs using bad
  exact ⟨r, s, hs⟩

/-- The ultrafilter chooses one of the two eventual alternatives. -/
theorem diagonal_gap (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hGapFailure : ¬ UniformGap H) :
    ∃ (r : ℕ → ℕ) (s : ℕ → ℝ),
      (∀ i, i+1 ≤ r i) ∧ (∀ i, 0 < s i) ∧
      Tendsto (fun i => (r i : ℝ)) U atTop ∧
      (∀ i m, r i < m → m ≤ (i+2)*r i → ∀ t ≤ m, ∀ u : ℝ, H (s i) m t u = 0) ∧
      ∀ m : ℕ → ℕ, (∃ C : ℝ, ∀ᶠ i in U, (m i : ℝ) ≤ C * r i) →
        (∀ᶠ i in U, m i ≤ r i) ∨
        (∀ᶠ i in U, r i < m i ∧ ∀ t ≤ m i, ∀ u : ℝ, H (s i) (m i) t u = 0) := by
  obtain ⟨r, s, hr⟩ := zero_windows H hGapFailure
  have hri (i : ℕ) : i ≤ r i := Nat.le_trans (Nat.le_succ _) (hr i).1
  have rt : Tendsto r U atTop :=
    tendsto_atTop_mono hri (tendsto_id.mono_left hU)
  refine ⟨r, s, fun i => (hr i).1, fun i => (hr i).2.1,
    tendsto_natCast_atTop_iff.mpr rt, fun i => (hr i).2.2, ?_⟩
  rintro m ⟨C, bound⟩
  rcases U.em (fun i => m i ≤ r i) with small | large
  · exact Or.inl small
  right
  obtain ⟨N, hN⟩ := exists_nat_ge C
  have late : ∀ᶠ i in U, N ≤ i := (eventually_ge_atTop N).filter_mono hU
  filter_upwards [late, bound, large] with i hi hb hl
  have big : r i < m i := lt_of_not_ge hl
  refine ⟨big, (hr i).2.2 _ big ?_⟩
  have ci : C ≤ ((i+2 : ℕ) : ℝ) := hN.trans (Nat.cast_le.mpr (by omega))
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  exact hb.trans (mul_le_mul_of_nonneg_right ci (Nat.cast_nonneg _))

/-- The upper bound used in diagonal_gap has exactly the usual Big-O meaning. -/
theorem modulus_iff_bigO (U : Ultrafilter ℕ) (r m : ℕ → ℕ) :
    (∃ C : ℝ, ∀ᶠ i in U, (m i : ℝ) ≤ C * r i) ↔
      (fun i => (m i : ℝ)) =O[U.toFilter] (fun i => (r i : ℝ)) := by
  simp only [isBigO_iff, Real.norm_eq_abs, Nat.abs_cast]

/-- A single fixed free ultrafilter suffices to test whether a uniform
multiplicative gap bound exists. The index and scale sequences can be
chosen together, and the modulus may depend on both. -/
theorem uniformGap_iff (U : Ultrafilter ℕ) (hU : U.toFilter ≤ atTop) :
    UniformGap H ↔
      ∀ (r : ℕ → ℕ) (s : ℕ → ℝ), (∀ i, i+1 ≤ r i) → (∀ i, 0 < s i) →
        ∃ m : ℕ → ℕ,
          ((fun i => (m i : ℝ)) =O[U.toFilter] (fun i => (r i : ℝ))) ∧
          ∀ᶠ i in U, r i < m i ∧ Live H (s i) (m i) := by
  constructor
  · rintro ⟨C, _, N, gap⟩ r s hr hs
    have ex (i : ℕ) : ∃ m : ℕ, N ≤ i →
        r i < m ∧ m ≤ C * r i ∧ Live H (s i) m := by
      by_cases h : N ≤ i
      · obtain ⟨m, hm⟩ := gap (r i) (by have := hr i; omega) (s i) (hs i)
        exact ⟨m, fun _ => hm⟩
      · exact ⟨0, fun hn => False.elim (h hn)⟩
    choose m hm using ex
    have late : ∀ᶠ i in U, N ≤ i := (eventually_ge_atTop N).filter_mono hU
    refine ⟨m, (modulus_iff_bigO U r m).mp ⟨C, ?_⟩, ?_⟩
    · exact late.mono fun i hi => by
        rw [← Nat.cast_mul]
        exact Nat.cast_le.mpr (hm i hi).2.1
    · exact late.mono fun i hi => ⟨(hm i hi).1, (hm i hi).2.2⟩
  · intro always
    by_contra h
    obtain ⟨r, s, hr, hs, _, _, dichotomy⟩ := diagonal_gap H U hU h
    obtain ⟨m, hm, live⟩ := always r s hr hs
    rcases dichotomy m ((modulus_iff_bigO U r m).mpr hm) with small | vanishes
    · obtain ⟨i, hi, hl⟩ := (small.and live).exists
      exact hl.1.not_ge hi
    · obtain ⟨i, hi, _, t, ht, u, hne⟩ := (vanishes.and live).exists
      exact hne (hi.2 t ht u)

#print axioms diagonal_gap
#print axioms uniformGap_iff
end GLN238

end

-- PairGLN
section

/-!
Selecting observations over a fixed prime by testing the *conjugated*
Frobenius modulo the next digit. This avoids cardinality estimates and
does not require any measurability of the image of a good set.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
noncomputable section
open Filter MeasureTheory ShtukaTheory Weights.Statement
open Weights.Field (toQ)
open ShtukaTheory.Statement (Spanned matrixOf GoodPrime FrobAt)
namespace Height238

theorem onto_Q (g : GalQ) : g ∈ (toQ ℚ).range := by
  apply Weights.Field.mem_range_toQ.mpr
  intro x
  have h : Weights.Field.embed ℚ x = algebraMap ℚ Qbar x :=
    DFunLike.congr_fun (Subsingleton.elim _ _) x
  rw [h]
  exact g.commutes x

section
variable {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]
  (T : GalRep R O) (hG : ∀ g, g ∈ T.G)
include hG

theorem conjugate_measurable (F : GalQ) (m : ℕ) (S : Set (Res R O m)) :
    MeasurableSet ((fun a => Res.mk R m (T.ρ (a * F * a⁻¹))) ⁻¹' S) := by
  have stable : T.Stable m ((fun b => Res.mk R m (T.ρ b)) ⁻¹' S) := by
    refine ⟨fun g _ => hG g, ?_⟩
    intro g hg k hk
    change Res.mk R m (T.ρ (g * k)) ∈ S
    have eq : Res.mk R m (T.ρ (g * k)) = Res.mk R m (T.ρ g) :=
      (Submodule.Quotient.eq _).2 (T.mul_ker_sub (hG g) hk)
    rw [eq]
    exact hg
  exact (stable.isOpen.preimage (show Continuous (fun a : GalQ => a * F * a⁻¹) by
    fun_prop)).measurableSet

theorem depth_transport {F g a y : GalQ} {m : ℕ}
    (lo : T.ρ (g * F * g⁻¹) - T.ρ F ∈ mults R O m)
    (hi : T.ρ (g * F * g⁻¹) - T.ρ F ∉ mults R O (m+1))
    (e : Res.mk R (m+1) (T.ρ y) =
      Res.mk R (m+1) (T.ρ (a * g * F * (a * g)⁻¹))) :
    T.ρ y - T.ρ (a * F * a⁻¹) ∈ mults R O m ∧
    T.ρ y - T.ρ (a * F * a⁻¹) ∉ mults R O (m+1) := by
  rw [show a * g * F * (a * g)⁻¹ = a * (g * F * g⁻¹) * a⁻¹ by group] at e
  have d : T.ρ y - T.ρ (a * (g * F * g⁻¹) * a⁻¹) ∈ mults R O (m+1) :=
    (Submodule.Quotient.eq _).1 e
  constructor
  · have z := T.sub_mem_translate (hG a) (hG a⁻¹) (hG _) (hG _) lo
    simpa only [sub_add_sub_cancel] using
      (mults R O m).add_mem (mults_antitone (Nat.le_succ m) d) z
  · intro k
    have z := (mults R O (m+1)).sub_mem k d
    rw [sub_sub_sub_cancel_left] at z
    have r := T.sub_mem_translate (hG a⁻¹) (hG a) (hG _) (hG _) z
    apply hi
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, one_mul, mul_one,
      mul_inv_cancel_right] using r
end

variable {W : HeightedPlaceSystem} {I : Index}
  {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V]
  [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
  {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup ℚ) V}

theorem pair_of_conjugates (T : GalRep ℤ_[ℓ] (Spanned ρ))
    (hG : T.G = (toQ ℚ).range) (hT : ∀ g, T.ρ (toQ ℚ g) = matrixOf ρ g)
    {p : ℕ} (hp : GoodPrime ρ p) (n : I → ℕ) (g : I → GalQ)
    (depth : let F := (AlgebraicPrime.base p).frob
             ∀ᶠ i in I.𝒰, T.ρ (g i * F * (g i)⁻¹) - T.ρ F ∈ mults ℤ_[ℓ] (Spanned ρ) (n i) ∧
               T.ρ (g i * F * (g i)⁻¹) - T.ρ F ∉ mults ℤ_[ℓ] (Spanned ρ) (n i + 1)) :
    PairOutside W ρ p (I := I) n := by
  intro E _ he
  have inG (b : GalQ) : b ∈ T.G := hG ▸ onto_Q b
  haveI := W.isProbability_above (p := p) (.inr hp.prime)
  let F := (AlgebraicPrime.base p).frob
  obtain ⟨a,b,ok⟩ := Anchor238.good_pair_sequence (W.above_anchor (.inr hp.prime))
    (fun i z => Res.mk ℤ_[ℓ] (n i+1) (T.ρ (z * F * z⁻¹)))
    (fun i => conjugate_measurable T inG F (n i+1)) g
    (fun i => measurePreserving_mul_right haar (g i)) (W.ae_above p) he
  have lift (w : I → W.Place) (hw : ∀ᶠ i in I.𝒰, W.char (w i) = p) :
      ∃ f, FrobAt W ρ w f := by
    choose f hf using fun i => (show ∃ σ, toQ ℚ σ = W.frob (w i) from onto_Q _)
    exact ⟨f, (Index.Moderate.const (I := I) (p : ℝ)).congr
      (hw.mono fun i h => by rw [h]), hw.mono fun i h => h.symm ▸ hp, .of_forall hf⟩
  obtain ⟨x,hx⟩ := lift b (ok.mono fun _ h => h.2.2.1)
  obtain ⟨y,hy⟩ := lift a (ok.mono fun _ h => h.1)
  refine ⟨b,a,x,y,ok.mono fun _ h => h.2.2.2.1, ok.mono fun _ h => h.2.1, hx, hy,
    eventually_and.mp ?_⟩
  filter_upwards [hx.frob, hy.frob, ok, depth] with i fx fy h d
  rw [← hT, ← hT, fx, fy, Preworld.frob, Preworld.frob, h.1, h.2.2.1]
  exact depth_transport T inG (a := W.anchor (a i)) d.1 d.2 h.2.2.2.2

#print axioms pair_of_conjugates
end Height238
end

end

-- UniformGLN
section

/-!
From exact depths at a fixed prime to a uniform multiplicative gap for any
fixed family Z satisfying the low and short fields of ShtukaOf for all scales.
In the small-modulus case we reduce the difference to zero. In the other case
we first transport the two maps separately. We never subtract across fibres.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section
open scoped FiniteCoverTheory.Flags
open Filter ShtukaTheory DerivedFlagNotes Weights.Statement
open Weights.Field (toQ)
open ShtukaTheory.Statement (Spanned matrixOf GoodPrime FrobAt ShtukaOf)
namespace Height238
variable {I : Index} {W : HeightedPlaceSystem}
  {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Free R M] [StateTheory] [ElementFunctorNoiseTheory]

theorem mor_generic_on_large_set {X X' : I → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]
    [∀ i, Finite (X i)] [∀ i, Finite (X' i)]
    {ω : I → W.Place} {s : I → ℝ} {U : ∀ i, W.Flag (X i)} {Y : ∀ i, W.Flag (X' i)}
    {f : ∀ i, X i →+ X' i} (hU : ∀ i, ZeroHeight W (U i))
    (hY : ∀ᶠ i in I.𝒰, ZeroHeight W (Y i)) (h : (W.fibre I ω s).Mor U Y f) :
    (W.generic I).Mor U Y f := by
  classical
  let B : ∀ i, W.Flag (X' i) := fun i => if ZeroHeight W (Y i) then Y i else 0
  have hB (i) : ZeroHeight W (B i) := by
    dsimp [B]
    split
    · assumption
    · exact zeroHeight_zero (W := W)
  have e : ∀ᶠ i in I.𝒰, Y i = B i := hY.mono fun i hi => (if_pos hi).symm
  have b := (mor_fibre_iff_generic W ω s U B f hU hB).mp
    (h.congr (.refl _) (.of_eq e))
  exact b.congr (.refl _) (.of_eq (e.mono fun i h => h.symm))

theorem exclude_window {ω ω' : I → W.Place} {s : I → ℝ} {Y : I → W.Boxes R M}
    {x y : I → M} {n : I → ℕ} {ν : ℝ}
    (l : (W.generic I).IsLattice Y)
    (hx : (W.fibre I ω s).Vec Y x 0) (hy : (W.fibre I ω' s).Vec Y y 0)
    (hs : I.PowSize R n ν) (hν : 0 < ν)
    (hlo : ∀ᶠ i in I.𝒰, x i - y i ∈ mults R M (n i))
    (hhi : ∀ᶠ i in I.𝒰, x i - y i ∉ mults R M (n i + 1))
    (hw : ∀ m : I → ℕ, I.Modulus m → (∀ᶠ i in I.𝒰, m i ≤ n i) ∨
      (∀ᶠ i in I.𝒰, ∀ t ≤ m i, ZeroHeight W (Y i (m i) t))) : False := by
  have small : (W.generic I).Vec Y (fun i => x i - y i) 0 := by
    intro m t u hm ht hu htu
    rcases hw m hm with h | h
    · refine Fibre.Mor.zero.of_eq ?_
      filter_upwards [h, hlo] with i hi di
      apply Eq.symm
      apply Res.map_eq_zero.mpr
      intro c
      exact (mults R M (m i)).smul_mem c (mults_antitone hi di)
    · have he : ∀ᶠ i in I.𝒰, ZeroHeight W (Y i (m i) (u i)) := h.mono fun i h => h _ (hu i)
      have a := mor_generic_on_large_set (fun i => zeroHeight_β W R (m i) (t i)) he
        (hx m t u hm ht hu htu)
      have b := mor_generic_on_large_set (fun i => zeroHeight_β W R (m i) (t i)) he
        (hy m t u hm ht hu htu)
      refine (a.sub b).of_eq (.of_forall fun i => ?_)
      rw [← Res.map_sub]
      congr 1
      ext
      simp [smul_sub]
  have hnull := small.null_of_mem l hs hν hlo
  have hn : I.Modulus n := Index.HasSize.modulus (R := R) hs
  have hn' : I.Modulus (fun i => n i + 1) := hn.add (.const 1)
  obtain ⟨i,ok,no⟩ := ((hnull _ hn').and hhi).exists
  exact no ok

variable {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V]
  [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
  {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup ℚ) V}

theorem uniform_of_depth
    [Module.Finite ℤ_[ℓ] (Spanned ρ)] [Module.Free ℤ_[ℓ] (Spanned ρ)]
    (T : GalRep ℤ_[ℓ] (Spanned ρ)) (hG : T.G = (toQ ℚ).range)
    (hT : ∀ g, T.ρ (toQ ℚ g) = matrixOf ρ g)
    {p : ℕ} (hp : GoodPrime ρ p)
    (depth : let F := (AlgebraicPrime.base p).frob
             ∀ d : ℕ, 1 ≤ d → ∃ g : GalQ,
               T.ρ (g * F * g⁻¹) - T.ρ F ∈ mults ℤ_[ℓ] (Spanned ρ) d ∧
               T.ρ (g * F * g⁻¹) - T.ρ F ∉ mults ℤ_[ℓ] (Spanned ρ) (d + 1))
    {θ : ℝ} {tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]}
    {Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)}
    (hz : ∀ (J : Index) (s : J → ℝ), (∀ i, 0 < s i) → ShtukaOf W ρ θ tr Z J s) :
    GLN238.UniformGap (fun s m t u => W.ht (Z s m t u)) := by
  by_contra fail
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : U.toFilter ≤ atTop := Ultrafilter.of_le _
  obtain ⟨r,s,hr,hpos,rt,_,dich⟩ := GLN238.diagonal_gap _ U hu fail
  have hr1 (i : ℕ) : 1 ≤ r i := (Nat.succ_le_succ (Nat.zero_le i)).trans (hr i)
  let J : Index := ⟨ℕ, U, fun i => (r i : ℝ), fun i => by exact_mod_cast hr1 i, rt⟩
  have sz : J.PowSize ℤ_[ℓ] r (Real.log (Adic.L ℤ_[ℓ])) := by
    refine ⟨.of_forall fun _ => pow_pos (Adic.pos_real _) _, tendsto_const_nhds.congr ?_⟩
    intro i
    change _ = Real.log ((Adic.L ℤ_[ℓ] : ℝ) ^ r i) / (r i : ℝ)
    rw [Real.log_pow, mul_div_cancel_left₀ _ (show (r i : ℝ) ≠ 0 by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mp (hr1 i)))]
  choose g hg using fun i => depth (r i) (hr1 i)
  have pair := pair_of_conjugates (W := W) (I := J) T hG hT hp r g (.of_forall hg)
  have h := hz J s hpos
  have sh := h.short (fun _ => p) 0 (.const _) (.of_forall fun _ => hp)
  obtain ⟨E,he,ht,outside⟩ := Index.exists_measurable_of_nearly sh
  obtain ⟨a,b,x,y,ha,hb,hx,hy,hlo,hhi⟩ := pair E he ht
  have ax := outside a ha x hx
  have by' := outside b hb y hy
  simp only [mul_zero] at ax by'
  refine exclude_window h.low.toIsLattice ax by' sz (Real.log_pos (Adic.one_lt_real _)) hlo hhi ?_
  intro m hm
  exact (dich m hm).imp_right fun H => H.mono fun _ h => h.2

#print axioms mor_generic_on_large_set
#print axioms exclude_window
#print axioms uniform_of_depth

end Height238
end

end

-- Depth238
section

/-!
A denominator-cleared calculation in the Gaussian integers for GLN issue 238.
Take q = (-3 + 4*s*i) / 5, where s is 1 or -1. For N = 4*3^n the
numerator of q^N - 1 is (-3 + 4*s*i)^N - 5^N. Its two coordinates are
multiples of 3^(n+1), and the imaginary one is not a multiple of 3^(n+2).
The denominator 5^N is prime to 3. No facts about shtukas are assumed.
-/

namespace GLN238

structure Gaussian where
  re : Int
  im : Int

def mul (z w : Gaussian) : Gaussian :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def power (z : Gaussian) : Nat → Gaussian
  | 0 => ⟨1, 0⟩
  | n + 1 => mul (power z n) z

private theorem assoc (x y z : Gaussian) : mul (mul x y) z = mul x (mul y z) := by
  simp only [mul, Gaussian.mk.injEq]
  constructor <;> grind

private theorem add_exp (z : Gaussian) (m n : Nat) :
    power z (m+n) = mul (power z m) (power z n) := by
  induction n with
  | zero => simp [power, mul]
  | succ n ih => rw [Nat.add_succ, power, ih, assoc, power]

private theorem triple_exp (z : Gaussian) (n : Nat) :
    power z (n * 3) = mul (mul (power z n) (power z n)) (power z n) := by
  rw [show n * 3 = n + n + n by omega, add_exp, add_exp]

/-- The scale is 3*t. The imaginary quotient is a unit modulo 3. -/
private def Good (t d : Int) (z : Gaussian) : Prop :=
  ∃ w a b : Int, d = 1 + 3*w ∧ z.re = d + 3*t*a ∧ z.im = 3*t*b ∧ ¬ (3 : Int) ∣ b

private theorem cube_step (t d : Int) (z : Gaussian) (h : Good t d z) :
    Good (t*3) (d^3) (mul (mul z z) z) := by
  obtain ⟨w, a, b, hd, hx, hy, hb⟩ := h
  let k := w + t*a
  let c := (2*k + 3*k^2)*b - t^2*b^3
  refine ⟨w*(d^2 + d + 1), d^2*a + 3*t*d*a^2 + 3*t^2*a^3 - 3*t*z.re*b^2,
    b + 3*c, ?_, ?_, ?_, ?_⟩
  · rw [hd]
    grind
  · simp only [mul, hx, hy]
    grind
  · have hk : z.re = 1 + 3*k := by unfold k; grind
    unfold c
    simp only [mul, hk, hy]
    grind
  · omega

private theorem invariant (s : Int) (hs : s = 1 ∨ s = -1) (n : Nat) :
    Good (3^n) (5^(4*3^n : Nat)) (power ⟨-3,4*s⟩ (4*3^n)) := by
  induction n with
  | zero =>
    rcases hs with rfl | rfl
    · exact ⟨208, -384, 112, by decide, by decide, by decide, by decide⟩
    · exact ⟨208, -384, -112, by decide, by decide, by decide, by decide⟩
  | succ n ih =>
    rw [Int.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, Int.pow_mul, triple_exp]
    exact cube_step _ _ _ ih

theorem exact_depth (s : Int) (hs : s = 1 ∨ s = -1) (n : Nat) :
    let N := 4*3^n
    let z := power ⟨-3,4*s⟩ N
    ¬ (3 : Int) ∣ 5^N ∧
    (3 : Int)^(n+1) ∣ (z.re - 5^N) ∧
    (3 : Int)^(n+1) ∣ z.im ∧
    ¬ (3 : Int)^(n+2) ∣ z.im := by
  dsimp only
  obtain ⟨w,a,b,hd,hx,hy,hb⟩ := invariant s hs n
  have eq : (3 : Int)^(n+1) = 3*3^n := by rw [Int.pow_succ, Int.mul_comm]
  refine ⟨by omega, ⟨a, ?_⟩, ⟨b, ?_⟩, ?_⟩
  · rw [eq, hx]
    omega
  · rw [eq, hy]
  · rintro ⟨j, hj⟩
    rw [Int.pow_succ _ (n+1), eq, hy, Int.mul_assoc (3*3^n)] at hj
    have hn : (3 : Int)*3^n ≠ 0 := by rw [← eq]; exact Int.pow_ne_zero (by decide)
    exact hb ⟨j, Int.eq_of_mul_eq_mul_left hn hj⟩

#print axioms exact_depth
end GLN238

end

-- CM238
section

/-!
Conditional noncommutative orbit calculation for issue 238.
The hypotheses are algebraic. No existence of Galois observations,
height bound or selection outside exceptional sets is assumed or proved.
-/

namespace GLN238
variable {O : Type*} [Ring O]

def value (J : O) (z : Gaussian) : O := z.re + (z.im : O)*J

private theorem ev_mul (J : O) (hJ : J*J = -1) (z w : Gaussian) :
    value J (mul z w) = value J z * value J w := by
  have h (a b : ℤ) : (a : O)*J*b = (a : O)*b*J := by
    rw [mul_assoc, (Int.commute_cast J b).eq, mul_assoc]
  have h' (a b : ℤ) : (a : O)*J*((b : O)*J) = -((a : O)*b) := by
    rw [← mul_assoc, h, mul_assoc, hJ, mul_neg_one]
  simp only [value, mul, Int.cast_sub, Int.cast_mul, Int.cast_add,
    add_mul, mul_add, h', h, ← mul_assoc (z.re : O) (w.im : O) J]
  abel

theorem orbit_identity (J F : O) (A : O ≃+* O) (z : Gaussian)
    (hJ : J*J = -1) (hfix : A J = J) (hF : 5 * A F = value J z * F)
    (N : ℕ) :
    5^N * (A^[N] F - F) =
      ((power z N).re - (5 : O)^N + ((power z N).im : O)*J) * F := by
  have aux (k : ℕ) : 5^k * A^[k] F = value J (power z k) * F := by
    induction k with
    | zero => simp [power, value]
    | succ k ih =>
      have e := congrArg A ih
      have fix (y : Gaussian) : A (value J y) = value J y := by
        simp [value, hfix]
      have five : A 5 = 5 := by
        simpa using (map_intCast A 5)
      rw [map_mul, map_pow, five, map_mul, fix] at e
      have comm : Commute (5 : O) (value J (power z k)) := by
        simpa using (Int.cast_commute (5 : ℤ) (value J (power z k)))
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc, e,
          ← mul_assoc, comm.eq, mul_assoc, hF, ← mul_assoc, power, ev_mul J hJ]
  rw [mul_sub, aux, ← sub_mul]
  unfold value
  congr 1
  abel

private theorem norm_bezout (a b : ℤ) (hb : ¬ (3 : ℤ) ∣ b) :
    ∃ u v : ℤ, 3*u + (a*a + b*b)*v = 1 := by
  have h : (a*a + b*b) % 3 ≠ 0 := by
    rw [Int.add_emod, Int.mul_emod, Int.mul_emod b]
    rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with ha|ha|ha <;>
      rcases (show b % 3 = 1 ∨ b % 3 = 2 by omega) with h'|h' <;>
      rw [ha, h'] <;> decide
  by_cases k : (a*a + b*b) % 3 = 1
  · exact ⟨-((a*a+b*b)/3), 1, by omega⟩
  · exact ⟨(a*a+b*b)/3 + 1, -1, by omega⟩

/-- An imaginary coefficient prime to 3 cannot be cancelled by a real one.
The conjugate norm is a unit modulo 3, even when the ambient ring has zero divisors. -/
private theorem indivisible (J : O) (hJ : J*J = -1) (h3 : ¬ IsUnit (3 : O))
    (a b : ℤ) (hb : ¬ (3 : ℤ) ∣ b) : ¬ (3 : O) ∣ value J ⟨a,b⟩ := by
  rintro ⟨x, hx⟩
  have hmul : value J ⟨a,b⟩ * value J ⟨a,-b⟩ = ((a*a+b*b : ℤ) : O) := by
    rw [← ev_mul J hJ]
    simp [value, mul, Int.mul_comm b a]
  obtain ⟨u,v,hu⟩ := norm_bezout a b hb
  let y : O := u + x * value J ⟨a,-b⟩ * v
  have h : (3 : O)*y = 1 := by
    unfold y
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← hx, hmul]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using
      congrArg (fun t : ℤ => (t : O)) hu
  have cm : Commute (3 : O) y := by simpa using (Int.cast_commute (3 : ℤ) y)
  exact h3 ⟨⟨3, y, h, cm.eq.symm.trans h⟩, rfl⟩

private theorem remove_units (d u x v y : O) (hu : IsUnit u) (hv : IsUnit v)
    (comm : ∀ a : O, Commute d a) (e : u*x = y*v) : d ∣ x ↔ d ∣ y := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨u*a*↑hv.unit⁻¹, ?_⟩
    rw [← mul_assoc, ← mul_assoc, (comm u).eq, mul_assoc u d a, ← ha, e,
      mul_assoc, hv.mul_val_inv, mul_one]
  · rintro ⟨b, hb⟩
    refine ⟨↑hu.unit⁻¹*(b*v), ?_⟩
    rw [← mul_assoc, (comm _).eq, mul_assoc, ← mul_assoc d b, ← hb, ← e,
      ← mul_assoc, hu.val_inv_mul, one_mul]

theorem orbit_exact_depth (J F : O) (A : O ≃+* O)
    (hJ : J*J = -1) (hfix : A J = J) (hF : IsUnit F)
    (hreg : IsLeftRegular (3 : O)) (h3 : ¬ IsUnit (3 : O)) (h5 : IsUnit (5 : O))
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hmove : 5 * A F = (-3 + 4 * (s : O) * J) * F) (n : ℕ) :
    let N := 4 * 3^n
    (3 : O)^(n+1) ∣ A^[N] F - F ∧ ¬ (3 : O)^(n+2) ∣ A^[N] F - F := by
  let N := 4 * 3^n
  let z : Gaussian := ⟨-3,4*s⟩
  have move : 5 * A F = value J z * F := by simpa [value, z] using hmove
  have link := orbit_identity J F A z hJ hfix move N
  obtain ⟨_, ⟨a, ha⟩, ⟨b, hb⟩, top⟩ := exact_depth s hs n
  have nb : ¬ (3 : ℤ) ∣ b := by
    rintro ⟨c, hc⟩
    apply top
    exact ⟨c, by rw [hb, hc, pow_succ _ (n+1), mul_assoc]⟩
  have realPart : ((power z N).re : O) - (5 : O)^N = (3 : O)^(n+1)*a := by
    simpa [z, N] using congrArg (fun t : ℤ => (t : O)) ha
  have imagPart : ((power z N).im : O) = (3 : O)^(n+1)*b := by
    simpa [z, N] using congrArg (fun t : ℤ => (t : O)) hb
  rw [realPart, imagPart, mul_assoc _ (b : O) J, ← mul_add] at link
  have comm (k : ℕ) (x : O) : Commute ((3 : O)^k) x := by
    simpa using (Int.cast_commute ((3 : ℤ)^k) x)
  have transfer (k : ℕ) := remove_units _ _ _ _ _ (h5.pow N) hF (comm k) link
  refine ⟨(transfer (n+1)).mpr ⟨value J ⟨a,b⟩, rfl⟩, ?_⟩
  intro larger
  obtain ⟨c, hc⟩ := (transfer (n+2)).mp larger
  rw [pow_succ _ (n+1), mul_assoc] at hc
  exact indivisible J hJ h3 a b nb ⟨c, (hreg.pow (n+1)) hc⟩

#print axioms orbit_exact_depth
end GLN238

end

-- CMGLN
section

/-! The conditional CM orbit argument in the GLN order, over the 3-adics. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
noncomputable section
open ShtukaTheory Weights.Statement
open Weights.Field (toQ)
open ShtukaTheory.Statement (Spanned matrixOf GoodPrime ShtukaOf)
namespace Height238
section Order
variable {O : Type} [Ring O] [Algebra ℤ_[3] O] [Nontrivial O] [Module.Free ℤ_[3] O]

theorem three_iff {x : O} {k : ℕ} : x ∈ mults ℤ_[3] O k ↔ (3:O)^k ∣ x := by
  change (∃ y : O, ((3:ℕ) : ℤ_[3])^k • y = x) ↔ _
  simp only [Algebra.smul_def, map_pow, map_natCast]
  norm_num [dvd_def, eq_comm]

theorem regular3 : IsLeftRegular (3 : O) := by
  intro a b e
  apply Adic.pow_smul_injective (R := ℤ_[3]) (M := O) 1
  change ((3:ℕ) : ℤ_[3])^1 • a = ((3:ℕ) : ℤ_[3])^1 • b
  rw [pow_one, Algebra.smul_def, Algebra.smul_def, map_natCast]
  norm_num
  exact e

theorem nonunit3 : ¬ IsUnit (3 : O) := by
  intro u
  apply one_ne_zero (α := O)
  apply eq_zero_of_mem_mults (R := ℤ_[3])
  intro n
  exact three_iff.mpr (u.pow n).dvd

theorem unit5 : IsUnit (5 : O) := by
  have h : IsUnit ((5 : ℕ) : ℤ_[3]) := Adic.isUnit_natCast.mpr (by decide)
  have u := h.map (algebraMap ℤ_[3] O)
  rw [map_natCast] at u
  norm_num at u
  exact u

theorem exact_orbit (T : GalRep ℤ_[3] O) (F G : GalQ) (hf : F ∈ T.G) (hg : G ∈ T.G)
    (J : O) (hJ : J*J = -1) (hfix : Commute (T.ρ G) J)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (move : 5 * T.conj G (T.ρ F) = (-3 + 4 * (s:O) * J) * T.ρ F) :
    ∀ d : ℕ, 1 ≤ d → ∃ g : GalQ,
      T.ρ (g * F * g⁻¹) - T.ρ F ∈ mults ℤ_[3] O d ∧
      T.ρ (g * F * g⁻¹) - T.ρ F ∉ mults ℤ_[3] O (d+1) := by
  let A := (T.conjEquiv hg).toRingEquiv
  have it (k : ℕ) : A^[k] (T.ρ F) = T.ρ (G^k * F * (G^k)⁻¹) := by
    rw [T.map_conj (pow_mem hg k) hf]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', T.conj_mul hg (pow_mem hg k)]
      rfl
  rintro (_ | n) hd
  · omega
  have h := GLN238.orbit_exact_depth J (T.ρ F) A hJ ((T.conj_eq_self hg).mpr hfix)
    (T.isUnit hf) regular3 nonunit3 unit5 s hs move n
  dsimp only at h
  rw [it] at h
  exact ⟨G ^ (4*3^n), three_iff.mpr h.1, fun e => h.2 (three_iff.mp e)⟩
end Order

variable {W : HeightedPlaceSystem} [StateTheory] [ElementFunctorNoiseTheory]
  {V : Type} [AddCommGroup V] [Module ℚ_[3] V] [Module ℤ_[3] V]
  [IsScalarTower ℤ_[3] ℚ_[3] V]
  {ρ : Representation ℚ_[3] (NumberFieldGaloisGroup ℚ) V}

/-- All required representation inputs appear explicitly here. -/
theorem uniform_of_CM [Module.Finite ℤ_[3] (Spanned ρ)] [Module.Free ℤ_[3] (Spanned ρ)]
    [Nontrivial (Spanned ρ)]
    (T : GalRep ℤ_[3] (Spanned ρ)) (hG : T.G = (toQ ℚ).range)
    (hT : ∀ g, T.ρ (toQ ℚ g) = matrixOf ρ g)
    {p : ℕ} (hp : GoodPrime ρ p)
    (G : GalQ) (J : Spanned ρ) (hJ : J*J = -1) (hfix : Commute (T.ρ G) J)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (move : let F := (AlgebraicPrime.base p).frob
            5 * T.conj G (T.ρ F) = (-3 + 4 * (s : Spanned ρ) * J) * T.ρ F)
    {θ : ℝ} {tr : Spanned ρ →ₗ[ℤ_[3]] ℤ_[3]}
    {Z : ℝ → W.Boxes ℤ_[3] (Spanned ρ)}
    (hz : ∀ (I : Index) (u : I → ℝ), (∀ i, 0 < u i) → ShtukaOf W ρ θ tr Z I u) :
    GLN238.UniformGap (fun a m t u => W.ht (Z a m t u)) := by
  have mem (g : GalQ) : g ∈ T.G := by rw [hG]; exact onto_Q _
  exact uniform_of_depth T hG hT hp
    (exact_orbit T _ G (mem _) (mem G) J hJ hfix s hs move) hz

#print axioms exact_orbit
#print axioms uniform_of_CM
end Height238
end

end

-- Move238
section

/-!
The sign in the coefficient of J is reversed by the move.
Only a right inverse is needed here. To use conjugation as an automorphism,
one still needs a two-sided inverse.
-/

namespace GLN238

theorem cm_move {O : Type*} [Ring O] (F G J Gi : O)
    (hJ : J * J = -1) (hF : F * J = -(J * F)) (hGi : G * Gi = 1)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hG : G = -1 + 2 * (s : O) * J) :
    Commute G J ∧ ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
      5 * (G * F * Gi) = (-3 + 4 * (t : O) * J) * F := by
  have jj : J * (J * F) = -F := by rw [← mul_assoc, hJ, neg_one_mul]
  have h2 : (2 : O) = 1 + 1 := by simpa using (Nat.cast_succ (R := O) 1)
  have h3 : (3 : O) = 2 + 1 := by simpa using (Nat.cast_succ (R := O) 2)
  have h4 : (4 : O) = 3 + 1 := by simpa using (Nat.cast_succ (R := O) 3)
  have h5 : (5 : O) = 4 + 1 := by simpa using (Nat.cast_succ (R := O) 4)
  have commute : Commute G J := by
    change G * J = J * G
    rcases hs with rfl | rfl <;> rw [hG] <;> simp only [Int.cast_neg, Int.cast_one, h2] <;>
      noncomm_ring
  have sandwich : G * F * G = 5 * F := by
    rcases hs with rfl | rfl <;> rw [hG] <;> simp only [Int.cast_neg, Int.cast_one, h5, h4, h3, h2] <;>
      noncomm_ring [hF, jj]
  have square : G * G = -3 + 4 * ((-s : ℤ) : O) * J := by
    rcases hs with rfl | rfl <;> rw [hG] <;> simp only [Int.cast_neg, Int.cast_one, h4, h3, h2] <;>
      noncomm_ring [hJ]
  refine ⟨commute, -s, by omega, ?_⟩
  calc
    5 * (G * F * Gi) = G * (5 * F) * Gi := by rw [h5,h4,h3,h2]; noncomm_ring
    _ = G * (G * F * G) * Gi := by rw [sandwich]
    _ = (G * G) * F := by simp only [mul_assoc, hGi, mul_one]
    _ = _ := by rw [square]

#print axioms cm_move
end GLN238

end

-- Result238
section

/-!
Main conditional theorem for #238. A single CM test representation over ℚ
with the stated inputs suffices for all W satisfying Theorem D. No assertion
here constructs such a representation or treats a bare embedding.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
noncomputable section
open scoped FiniteCoverTheory.Flags
open Filter ShtukaTheory Weights.Statement
open Weights.Field (toQ)
open ShtukaTheory.Statement (Spanned matrixOf GoodPrime ShtukaOf RepresentationHasShtuka)
namespace Height238

def testIndex : Index where
  carrier := ℕ
  𝒰 := Ultrafilter.of atTop
  U i := (i : ℝ) + 1
  one_le i := by simp
  tendsto := (tendsto_atTop_mono (fun i : ℕ => le_add_of_nonneg_right (a := (i : ℝ)) zero_le_one)
    tendsto_natCast_atTop_atTop).mono_left (Ultrafilter.of_le _)

variable [StateTheory] [ElementFunctorNoiseTheory]
  {W : HeightedPlaceSystem} {V : Type} [AddCommGroup V] [Module ℚ_[3] V] [Module ℤ_[3] V]
  [IsScalarTower ℤ_[3] ℚ_[3] V] [FiniteDimensional ℚ_[3] V] [Nontrivial V]
  {ρ : Representation ℚ_[3] (NumberFieldGaloisGroup ℚ) V}
  {C θ : ℝ} {p : ℕ}

theorem cm_test
    (hρ : IsNumberFieldGaloisRepresentation ρ) (ss : ρ.IsSemisimpleRepresentation)
    (hθ : 0 ≤ θ)
    (htrace : ∀ᶠ u : Place ℚ in cofinite, ∀ σ, IsFrobeniusAt u σ →
      SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ))
    (hp : GoodPrime ρ p)
    (F G : NumberFieldGaloisGroup ℚ) (hf : toQ ℚ F = (AlgebraicPrime.base p).frob)
    (J : Spanned ρ) (hJ : J * J = -1)
    (hF : matrixOf ρ F * J = -(J * matrixOf ρ F))
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hG : matrixOf ρ G = -1 + 2*(s : Spanned ρ)*J)
    (hD : RepresentationHasShtuka W) :
    HasNonzero W ∧
      ∀ (tr : Spanned ρ →ₗ[ℤ_[3]] ℤ_[3]) (Z : ℝ → W.Boxes ℤ_[3] (Spanned ρ)),
        (∀ (I : Index) (u : I → ℝ), (∀ i, 0 < u i) → ShtukaOf W ρ θ tr Z I u) →
        GLN238.UniformGap (fun a m t u => W.ht (Z a m t u)) := by
  obtain ⟨T,_,range,_,matrix,_,small⟩ :=
    ShtukaTheory.Shtuka.ShtukaCorollaries.exists_rep hρ ss htrace
  letI : Module.Finite ℤ_[3] (Spanned ρ) := (small testIndex).finite
  letI : Module.Free ℤ_[3] (Spanned ρ) := (small testIndex).free
  letI : Nontrivial (Spanned ρ) := (small testIndex).nontrivial
  have hgf : T.ρ (AlgebraicPrime.base p).frob * J = -(J * T.ρ (AlgebraicPrime.base p).frob) := by
    rw [← hf, matrix]
    exact hF
  have hg : toQ ℚ G ∈ T.G := by rw [range]; exact onto_Q _
  have hgg : T.ρ (toQ ℚ G) = -1 + 2*(s : Spanned ρ)*J := (matrix G).trans hG
  obtain ⟨fixJ,t,ht,move⟩ := GLN238.cm_move _ _ J _ hJ hgf (T.mul_inv hg) s hs hgg
  have gaps (tr : Spanned ρ →ₗ[ℤ_[3]] ℤ_[3]) (Z : ℝ → W.Boxes ℤ_[3] (Spanned ρ))
      (hz : ∀ (I : Index) (u : I → ℝ), (∀ i, 0 < u i) → ShtukaOf W ρ θ tr Z I u) :
      GLN238.UniformGap (fun a m t u => W.ht (Z a m t u)) :=
    uniform_of_CM T range matrix hp (toQ ℚ G) J hJ fixJ t ht move hz
  refine ⟨?_,gaps⟩
  obtain ⟨tr,Z,_,hz⟩ := hD 3 ℚ V ρ C θ hρ ss hθ htrace
  obtain ⟨B,_,N,h⟩ := gaps tr Z hz
  obtain ⟨m,_,_,u,_,v,ne⟩ := h N le_rfl 1 one_pos
  exact ⟨Res ℤ_[3] (Spanned ρ) m, inferInstance, inferInstance, Z 1 m u v, ne⟩

#print axioms cm_test
#check @cm_test
end Height238
end

end

-- Centralizer238
section

/-!
A two-dimensional centralizer calculation for issue 238. In a field in
which -1 has no square root, a nonzero vector and its image under J
span the plane. This permits a factorization argument in the centralizer
despite the zero divisors in the full endomorphism ring.
-/

namespace GLN238

private theorem cm_factor {O : Type*} [Ring O] (G J : O)
    (hcomm : Commute G J) (hJ : J * J = -1) (hG : G * G + 2 * G + 5 = 0) :
    (G + 1 + 2*J) * (G + 1 - 2*J) = 0 := by
  have h2 : (2 : O) = 1 + 1 := by simpa using (Nat.cast_succ (R := O) 1)
  have h3 : (3 : O) = 2 + 1 := by simpa using (Nat.cast_succ (R := O) 2)
  have h4 : (4 : O) = 3 + 1 := by simpa using (Nat.cast_succ (R := O) 3)
  have h5 : (5 : O) = 4 + 1 := by simpa using (Nat.cast_succ (R := O) 4)
  calc
    _ = G * G + 2 * G + 5 := by
      rw [h5,h4,h3,h2]
      noncomm_ring [hcomm.eq, hJ]
    _ = 0 := hG

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Any nonzero vector is cyclic for J in this dimension. -/
theorem cm_cyclic (hn : ∀ x : k, x^2 ≠ -1) (dim : Module.finrank k V = 2)
    (J : Module.End k V) (hJ : J * J = -1) (v : V) (hv : v ≠ 0) :
    Submodule.span k (Set.range (fun i : Fin 2 => if i = 0 then J v else v)) = ⊤ := by
  let b (i : Fin 2) := if i = 0 then J v else v
  have li : LinearIndependent k b := by
    rw [linearIndependent_fin2]
    simp only [b, one_ne_zero, ↓reduceIte, hv, ne_eq, not_false_eq_true, true_and]
    intro a ha
    apply hn a
    apply smul_left_injective k hv
    calc
      a^2 • v = a • (a • v) := by rw [pow_two, mul_smul]
      _ = J (a • v) := by rw [map_smul, ha]
      _ = (-1 : k) • v := by
        rw [ha, ← Module.End.mul_apply, hJ]
        simp
  exact li.span_eq_top_of_card_eq_finrank (by simp [dim])

theorem cm_centralizer (hn : ∀ x : k, x^2 ≠ -1) (dim : Module.finrank k V = 2)
    (G J : Module.End k V) (hcomm : Commute G J) (hJ : J * J = -1)
    (hG : G * G + 2 * G + 5 = 0) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ G = -1 + 2 * (s : Module.End k V) * J := by
  let P := G + 1 + 2*J
  let Q := G + 1 - 2*J
  have pq : P * Q = 0 := cm_factor G J hcomm hJ hG
  by_cases hq : Q = 0
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [Int.cast_one, mul_one]
    change G + 1 - 2*J = 0 at hq
    exact (eq_sub_of_add_eq (sub_eq_zero.mp hq)).trans (by abel)
  have witness : ∃ w : V, Q w ≠ 0 := by
    by_contra! h
    exact hq (LinearMap.ext fun w => h w)
  obtain ⟨w, hw⟩ := witness
  have killed : P (Q w) = 0 := by
    rw [← Module.End.mul_apply, pq, LinearMap.zero_apply]
  have pc : P * J = J * P := by
    unfold P
    rw [show (2 : Module.End k V) = 1 + 1 by
      simpa using (Nat.cast_succ (R := Module.End k V) 1)]
    noncomm_ring [hcomm.eq]
  have killed' : P (J (Q w)) = 0 := by
    rw [← Module.End.mul_apply, pc, Module.End.mul_apply, killed, map_zero]
  have hp : P = 0 := by
    apply LinearMap.ext_on_range (cm_cyclic hn dim J hJ (Q w) hw)
    intro i
    split <;> assumption
  refine ⟨-1, Or.inr rfl, ?_⟩
  rw [Int.cast_neg, Int.cast_one, mul_neg_one, neg_mul]
  change G + 1 + 2*J = 0 at hp
  have e : G + 1 = -(2*J) := eq_neg_of_add_eq_zero_left hp
  exact (eq_sub_of_add_eq e).trans (by abel)

#print axioms cm_centralizer
end GLN238

end

-- Padic238
section

namespace GLN238
theorem no_root (x : ℚ_[3]) : x * x ≠ -1 := by
  intro h
  have m : ‖x‖ * ‖x‖ = 1 := by rw [← norm_mul, h, norm_neg, norm_one]
  have hx : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
  let y : ℤ_[3] := ⟨x, hx⟩
  have u : y * y = -1 := by
    apply Subtype.ext
    exact h
  have v := congrArg (PadicInt.toZMod (p := 3)) u
  rw [map_mul, map_neg, map_one] at v
  exact (show ∀ z : ZMod 3, z * z ≠ -1 by decide) _ v

theorem no_frob_root (x : ℚ_[3]) : x*x + 2*x + 5 ≠ 0 := by
  intro e
  apply no_root ((x+1)/2)
  linear_combination e / 4

#print axioms no_root
#print axioms no_frob_root
end GLN238

end

-- Semi238
section

namespace GLN238
variable {Γ V : Type*} [Monoid Γ] [AddCommGroup V] [Module ℚ_[3] V]

theorem semisimple_3 (ρ : Representation ℚ_[3] Γ V) (g : Γ)
    (dim : Module.finrank ℚ_[3] V = 2)
    (J : Module.End ℚ_[3] V) (hJ : J*J = -1) (s : ℤ) (hs : s=1 ∨ s= -1)
    (hg : ρ g = -1 + 2 * (s : Module.End ℚ_[3] V) * J) :
    ρ.IsSemisimpleRepresentation := by
  have hn (x : ℚ_[3]) : x^2 ≠ -1 := by rw [pow_two]; exact no_root x
  constructor
  intro S
  by_cases h : S.toSubmodule = ⊥
  · have e : S = ⊥ := Subrepresentation.toSubmodule_injective h
    exact ⟨⊤, e.symm ▸ isCompl_bot_top⟩
  obtain ⟨v, hv, nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have gv := S.apply_mem_toSubmodule g hv
  have j2 : (2 : ℚ_[3]) • J v ∈ S.toSubmodule := by
    have hv' := S.toSubmodule.add_mem gv hv
    have two : (2 : Module.End ℚ_[3] V) = 1 + 1 := by
      simpa using (Nat.cast_succ (R := Module.End ℚ_[3] V) 1)
    rw [hg, two] at hv'
    rcases hs with rfl | rfl
    · simpa [two_smul, Module.End.mul_apply, add_assoc, add_comm, add_left_comm] using hv'
    · simpa [two_smul, Module.End.mul_apply, add_assoc, add_comm, add_left_comm] using
        S.toSubmodule.neg_mem hv'
  have j : J v ∈ S.toSubmodule := by
    simpa only [inv_smul_smul₀ (show (2 : ℚ_[3]) ≠ 0 by norm_num)] using
      S.toSubmodule.smul_mem (2 : ℚ_[3])⁻¹ j2
  have full : S.toSubmodule = ⊤ := by
    apply top_unique
    rw [← cm_cyclic hn dim J hJ v nv]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (if i = 0 then J v else v) ∈ S.toSubmodule
    split <;> assumption
  have e : S = ⊤ := Subrepresentation.toSubmodule_injective full
  exact ⟨⊥, e.symm ▸ isCompl_top_bot⟩
#print axioms semisimple_3
end GLN238

end

-- Witness238
section

/-!
Final form. Only the auxiliary curve representation and its familiar arithmetic
properties must be supplied. Semisimplicity, membership of J in the order, the
choice of conjugates at all depths and selection outside exceptional sets are
derived. No assumption about a height, a pair of observations or the size of
a gap is included in the premises.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
open scoped FiniteCoverTheory.Flags
open Filter ShtukaTheory Weights.Statement
open Weights.Field (toQ)
open ShtukaTheory.Statement (Spanned matrixOf GoodPrime ShtukaOf RepresentationHasShtuka)
namespace Height238
variable [StateTheory] [ElementFunctorNoiseTheory]
  {W : HeightedPlaceSystem} {V : Type} [AddCommGroup V] [Module ℚ_[3] V] [Module ℤ_[3] V]
  [IsScalarTower ℤ_[3] ℚ_[3] V] [FiniteDimensional ℚ_[3] V] [Nontrivial V]
  {ρ : Representation ℚ_[3] (NumberFieldGaloisGroup ℚ) V}
  {C θ : ℝ} {p : ℕ}

theorem test_representation
    (hρ : IsNumberFieldGaloisRepresentation ρ)
    (hθ : 0 ≤ θ)
    (htrace : ∀ᶠ u : Place ℚ in cofinite, ∀ σ, IsFrobeniusAt u σ →
      SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ))
    (hp : GoodPrime ρ p)
    (F G : NumberFieldGaloisGroup ℚ) (hf : toQ ℚ F = (AlgebraicPrime.base p).frob)
    (dim : Module.finrank ℚ_[3] V = 2) (J : Module.End ℚ_[3] V) (hJ : J * J = -1)
    (hF : ρ F * J = -(J * ρ F)) (hcomm : Commute (ρ G) J)
    (poly : ρ G * ρ G + 2*ρ G + 5 = 0)
    (hD : RepresentationHasShtuka W) :
    HasNonzero W ∧
      ∀ (tr : Spanned ρ →ₗ[ℤ_[3]] ℤ_[3]) (Z : ℝ → W.Boxes ℤ_[3] (Spanned ρ)),
        (∀ (I : Index) (u : I → ℝ), (∀ i, 0 < u i) → ShtukaOf W ρ θ tr Z I u) →
        GLN238.UniformGap (fun a m t u => W.ht (Z a m t u)) := by
  have hn (x : ℚ_[3]) : x^2 ≠ -1 := by rw [pow_two]; exact GLN238.no_root x
  obtain ⟨s,hs,hg⟩ := GLN238.cm_centralizer hn dim (ρ G) J hcomm hJ poly
  have ss := GLN238.semisimple_3 ρ G dim J hJ s hs hg
  have twice : (2 : ℤ_[3]) • J ∈ Spanned ρ := by
    have k : ρ G + 1 ∈ Spanned ρ := (Spanned ρ).add_mem (matrixOf ρ G).2 (Spanned ρ).one_mem
    rw [hg] at k
    have h2 : (2 : Module.End ℚ_[3] V) = 1 + 1 := by
      simpa using (Nat.cast_succ (R := Module.End ℚ_[3] V) 1)
    rw [two_smul]
    rcases hs with rfl | rfl
    · simpa [h2, add_mul, add_assoc, add_comm, add_left_comm] using k
    · simpa [h2, add_mul, add_assoc, add_comm, add_left_comm] using (Spanned ρ).neg_mem k
  have hu : IsUnit (2 : ℤ_[3]) := by
    simpa using (Adic.isUnit_natCast (R := ℤ_[3]) (m := 2)).mpr (by decide)
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  have mem := (Spanned ρ).smul_mem twice v
  rw [smul_smul, hv, one_smul] at mem
  let j : Spanned ρ := ⟨J,mem⟩
  refine cm_test hρ ss hθ htrace hp F G hf j (Subtype.ext hJ) (Subtype.ext hF) s hs ?_ hD
  apply Subtype.ext
  change ρ G = (Spanned ρ).val (-1 + 2*(s : Spanned ρ)*j)
  simp only [map_add,map_mul,map_neg,map_one,map_ofNat,map_intCast]
  exact hg

#print axioms test_representation
#check @test_representation
end Height238
end

end

section

/-!
The finite point counts for E : y^2 = x^3 - x at 5 and 7.
Each x,y runs over the canonical residues 0,...,p-1. Using x^3+p-x
avoids truncated subtraction. The extra point at infinity is counted once.
-/
namespace GLN238
def affinePoints (p : Nat) : List (Nat × Nat) :=
  (List.range p).flatMap fun x =>
    ((List.range p).filter fun y => (y*y)%p == (x^3+p-x)%p).map fun y => (x,y)

theorem points5 :
    affinePoints 5 = [(0,0),(1,0),(2,1),(2,4),(3,2),(3,3),(4,0)] := by decide

theorem points7 :
    affinePoints 7 = [(0,0),(1,0),(4,2),(4,5),(5,1),(5,6),(6,0)] := by decide

def a (p : Nat) : Int := (p : Int) + 1 - ((affinePoints p).length + 1 : Int)

theorem counts : a 5 = -2 ∧ a 7 = 0 := by decide

theorem nonsquare_mod_three (x : Nat) : (x*x)%3 ≠ 2 := by
  rw [Nat.mul_mod]
  have h := Nat.mod_lt x (show 0 < 3 by decide)
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hx with hx|hx|hx <;> rw [hx] <;> decide

#print axioms counts
#print axioms nonsquare_mod_three
end GLN238

end

end


-- Module HeightPositive
section


/-!
# From nonvanishing to a finite positive geometric height

Use the topology on a single finite domain, keeping the domain fixed.
There is no assertion that the particular nonzero step of the original
box has finite height.
-/
noncomputable section
set_option autoImplicit false
open scoped FiniteCoverTheory.Flags ENNReal Topology
open ShtukaTheory
open GaussianFoundations (Lin World Bdl ht Neutral)
open GaussianFoundations.Flag (extendedHeight eheight_ne_top eheight_eq_zero
  eht_eq_ofReal_of_finiteHeight)
namespace Height238

variable {W : HeightedPlaceSystem}

theorem positive_near {Ω : Type} [Finite Ω] [Nonempty Ω]
    (x : W.L Ω) {a : ℝ≥0∞} (ha : a < W.ht x) {U : Set (W.L Ω)} (hu : U ∈ 𝓝 x) :
    ∃ y ∈ U, a < W.ht y ∧ W.ht y ≠ ∞ := by
  have hv : {y : W.L Ω | a < W.ht y} ∈ 𝓝 x := W.height_lowerSemicontinuous Ω x a ha
  obtain ⟨y, hf, hy, hp⟩ := (W.ht_dense Ω).inter_nhds_nonempty (Filter.inter_mem hu hv)
  exact ⟨y, hy, hp, hf⟩

theorem finite_positive (h : HasNonzero W) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ x : W.L Ω, 0 < W.ht x ∧ W.ht x ≠ ∞ := by
  obtain ⟨Ω, f, n, x, hx⟩ := h
  obtain ⟨y, -, hy⟩ := positive_near (W := W) x
    (show 0 < W.ht x from pos_iff_ne_zero.mpr hx) Filter.univ_mem
  exact ⟨Ω, f, n, y, hy⟩

theorem positive_image {L : Lin} [World L]
    (sub : ∀ {Ω : Type}, W.L Ω → L.Sub Unit)
    (he : ∀ {Ω : Type} (x : W.L Ω), W.ht x = extendedHeight (sub x))
    (h : HasNonzero W) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∃ x : W.L Ω, Bdl (sub x) ∧ 0 < ht (sub x) ∧ ¬ Neutral (sub x) := by
  obtain ⟨Ω, f, n, x, hp, hf⟩ := finite_positive h
  rw [he] at hp hf
  have b := eheight_ne_top.mp hf
  refine ⟨Ω, f, n, x, b, ?_, fun hn => hp.ne' (eheight_eq_zero.mpr hn)⟩
  rw [eht_eq_ofReal_of_finiteHeight b] at hp
  exact ENNReal.ofReal_pos.mp hp

theorem transfer {V : HeightedPlaceSystem}
    (embed : ∀ {Ω : Type}, W.L Ω → V.L Ω)
    (he : ∀ {Ω : Type} (x : W.L Ω), V.ht (embed x) = W.ht x)
    (h : HasNonzero W) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∃ x : V.L Ω, 0 < V.ht x ∧ V.ht x ≠ ∞ := by
  obtain ⟨Ω, f, n, x, hp, hf⟩ := finite_positive h
  exact ⟨Ω, f, n, embed x, by rw [he]; exact hp, by rw [he]; exact hf⟩

#print axioms positive_near
#print axioms finite_positive
#print axioms positive_image
#print axioms transfer
end Height238
end

end


-- Module Arithmetic238
section


/-!
# The sole curve-specific input

The arithmetic assertion below concerns a two-dimensional representation over ℚ₃.
It mentions no height, no frame or shtuka, no gap bound and no selected Frobenius lifts.
The character polynomial is the one for arithmetic Frobenius on the covariant Tate
module of y² = x³ − x. Existence of that representation is not proved here.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Filter ShtukaTheory Weights.Statement Polynomial
open Weights.Field (toQ)
open ShtukaTheory.Statement (GoodPrime)

namespace Height238

abbrev Plane := Fin 2 → ℚ_[3]
abbrev TestRep := Representation ℚ_[3] (NumberFieldGaloisGroup ℚ) Plane

def curvePoly (p : ℕ) : Polynomial ℚ_[3] :=
  X ^ 2 - C (GLN238.a p : ℚ_[3]) * X + C (p : ℚ_[3])

structure CurveData (ρ : TestRep) : Prop where
  continuous : Weights.Statement.IsContinuous ρ
  unramified (u : Place ℚ) : 3 < ResidueFieldSize u →
    ∀ σ, IsInertiaAt u σ → ρ σ = 1
  polynomial (u : Place ℚ) : 3 < ResidueFieldSize u →
    ∀ σ, IsFrobeniusAt u σ → (ρ σ).charpoly = curvePoly (ResidueFieldSize u)

def ArithmeticInput : Prop := ∃ ρ : TestRep, CurveData ρ

theorem affine_bound (p : ℕ) : (GLN238.affinePoints p).length ≤ p ^ 2 := by
  let row (x : ℕ) := ((List.range p).filter fun y => (y*y)%p == (x^3+p-x)%p).map fun y => (x,y)
  have bound (xs : List ℕ) : (xs.flatMap row).length ≤ xs.length * p := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h : (row x).length ≤ p := by
        unfold row
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans_eq List.length_range
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega
  simpa only [GLN238.affinePoints, row, List.length_range, pow_two] using bound (List.range p)

theorem trace_bound (p : ℕ) (hp : 3 < p) :
    |((GLN238.a p : ℤ) : ℝ)| ≤ (p : ℝ)^2 := by
  have h₀ := affine_bound p
  have h₁ : p ≤ p^2 := by nlinarith
  have h₂ : -(↑(p^2) : ℤ) ≤ GLN238.a p ∧ GLN238.a p ≤ (↑(p^2) : ℤ) := by
    unfold GLN238.a
    omega
  rw [abs_le]
  exact_mod_cast h₂

theorem trace_of_curvePoly {A : Module.End ℚ_[3] Plane} {p : ℕ}
    (e : A.charpoly = curvePoly p) :
    LinearMap.trace ℚ_[3] Plane A = (GLN238.a p : ℚ_[3]) := by
  let b := Pi.basisFun ℚ_[3] (Fin 2)
  rw [LinearMap.trace_eq_matrix_trace _ b, Matrix.trace_eq_neg_charpoly_coeff,
    LinearMap.charpoly_toMatrix, e]
  simp [curvePoly, coeff_X_pow]

variable {ρ : TestRep}

theorem CurveData.galois (d : CurveData ρ) : IsNumberFieldGaloisRepresentation ρ := by
  refine ⟨d.continuous, ?_⟩
  exact (Weights.Field.tendsto_placeNorm₂.eventually_gt_atTop 3).mono d.unramified

theorem CurveData.small (d : CurveData ρ) :
    ∀ᶠ u : Place ℚ in cofinite, ∀ σ, IsFrobeniusAt u σ →
        SmallTrace (ρ σ) (1 * (ResidueFieldSize u : ℝ) ^ (2 : ℝ)) := by
  filter_upwards [Weights.Field.tendsto_placeNorm₂ (K := ℚ) |>.eventually_gt_atTop 3] with u hu
  intro σ hs
  refine ⟨GLN238.a (ResidueFieldSize u), trace_of_curvePoly (d.polynomial u hu σ hs), ?_⟩
  simpa only [one_mul, Real.rpow_two] using trace_bound _ hu

theorem CurveData.good11 (d : CurveData ρ) : GoodPrime ρ 11 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [Rat.numberField_discr]
    decide
  · intro u σ h hi
    have he := (Weights.Field.natCast_mem_iff (p := 11) (by decide) u).mp h
    exact d.unramified u ((show 3 < Weights.Field.below u by rw [he]; decide).trans_le
      (Weights.Field.below_le u)) σ hi

theorem CurveData.base_lift (d : CurveData ρ) (p : ℕ) (hp : p.Prime) (h : 3 < p) :
    ∃ F : NumberFieldGaloisGroup ℚ, toQ ℚ F = (AlgebraicPrime.base p).frob ∧
        (ρ F).charpoly = curvePoly p := by
  obtain ⟨F, hf⟩ := onto_Q (AlgebraicPrime.base p).frob
  have ep : (AlgebraicPrime.base p).p = p := AlgebraicPrime.base_p (.inr hp)
  have fr : (AlgebraicPrime.base p).IsFrob (toQ ℚ F) := by
    rw [hf]
    exact AlgebraicPrime.isFrob_frob (ep.symm ▸ hp : (AlgebraicPrime.base p).p.Prime)
  obtain ⟨u, hu, hfr⟩ := Galois.place_of_isFrob fr
  have eqp := hu.trans ep
  exact ⟨F, hf, by rw [← eqp]; exact d.polynomial u (eqp.symm ▸ h) F hfr⟩

#print axioms affine_bound
#print axioms CurveData.base_lift
#print axioms CurveData.small
end Height238
end

end


-- Module Orbit
section


/-!
# An orbit test for the height question in constantterm/gln #238

This file factors the argument through a finite-congruence obstruction.
Conjugation by an element trivial modulo the square of the adic parameter
acts trivially on each pair of consecutive graded pieces together. Its
iterations produce conjugates at every sufficiently large exact depth.
Over ℚ, a good Frobenius with infinite orbit automatically admits such a
moving element. Neither a choice of CM endomorphism nor an open-image
hypothesis is used.

The representation and the indicated GLN laws remain explicit hypotheses.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
open scoped FiniteCoverTheory.Flags
open Filter ShtukaTheory Weights.Statement
open Weights.Field (toQ)
open ShtukaTheory.Statement (Spanned matrixOf GoodPrime ShtukaOf RepresentationHasShtuka)

namespace Height238

section AdicOrbit
variable {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]
  (T : GalRep R O) {g F : GalQ}

/-- The full integral order, rather than a chosen ambient lattice, is used here. -/
theorem kernel_moves_by_mults (hg : g ∈ T.ker 2) (x : O) :
    T.conj g x - x ∈ mults R O 2 := by
  have h := (T.mem_ker.mp hg).2
  have hi := (T.mem_ker.mp (inv_mem hg)).2
  rw [T.conj_apply, show T.ρ g * x * T.ρ g⁻¹ - x =
      (T.ρ g - 1) * x * T.ρ g⁻¹ + x * (T.ρ g⁻¹ - 1) by noncomm_ring]
  exact add_mem (Shtuka.mem_mults_mul (Shtuka.mem_mults_mul h x) _)
    (Shtuka.mul_mem_mults _ hi)

theorem kernel_moves_by_extra_two (hg : g ∈ T.ker 2) {d : ℕ} {x : O}
    (hx : x ∈ mults R O d) :
    T.conj g x - x ∈ mults R O (d+2) := by
  obtain ⟨y,rfl⟩ := (mem_mults R O).mp hx
  obtain ⟨z,hz⟩ := (mem_mults R O).mp (kernel_moves_by_mults T hg y)
  refine (mem_mults R O).mpr ⟨z, ?_⟩
  rw [pow_add, mul_smul, hz, smul_sub, map_smul]

/-- The changes in all successive iterates coincide modulo the next two
levels, because every power of g still acts trivially modulo L². -/
theorem telescope_conj (hg : g ∈ T.ker 2) {d : ℕ} {x : O}
    (hx : T.conj g x - x ∈ mults R O d) (n : ℕ) :
    T.conj (g^n) x - x - n • (T.conj g x - x) ∈ mults R O (d+2) := by
  induction n with
  | zero =>
    rw [pow_zero, T.conj_one, LinearMap.id_apply, sub_self, zero_smul, sub_self]
    exact zero_mem _
  | succ n ih =>
    have step := kernel_moves_by_extra_two T (pow_mem hg n) hx
    have e : T.conj (g^(n+1)) x - x - (n+1) • (T.conj g x - x) =
        (T.conj (g^n) x - x - n • (T.conj g x - x)) +
        (T.conj (g^n) (T.conj g x - x) - (T.conj g x - x)) := by
      rw [pow_succ, T.conj_mul (pow_mem (T.ker_le _ hg) n) (T.ker_le _ hg),
        LinearMap.comp_apply, map_sub, succ_nsmul]
      abel
    rw [e]
    exact add_mem ih step

/-- This lifting step works also at 2. No division by 2 is involved. -/
theorem exact_depth_succ [Module.IsTorsionFree R O] (hg : g ∈ T.ker 2)
    {d : ℕ} {x : O} (lo : T.conj g x - x ∈ mults R O d)
    (hi : T.conj g x - x ∉ mults R O (d+1)) :
    T.conj (g ^ Adic.L R) x - x ∈ mults R O (d+1) ∧
    T.conj (g ^ Adic.L R) x - x ∉ mults R O (d+2) := by
  have times (k : ℕ) :
      Adic.L R • (T.conj g x - x) ∈ mults R O (k+1) ↔
      T.conj g x - x ∈ mults R O k := by
    simpa only [pow_one, Nat.cast_smul_eq_nsmul, Nat.add_sub_cancel] using
      (pow_smul_mem_mults (R := R) (M := O) (x := T.conj g x - x) (n := k+1) (t := 1))
  have e := telescope_conj T hg lo (Adic.L R)
  constructor
  · have e' := mults_antitone (R := R) (M := O) (Nat.le_succ (d+1)) e
    simpa only [sub_add_cancel] using add_mem e' ((times d).mpr lo)
  · intro h
    apply hi
    apply (times (d+1)).mp
    simpa only [sub_sub_cancel] using sub_mem h e

/-- A single nonzero difference has a finite exact adic depth. -/
theorem first_depth [Module.Free R O] {x : O} (hx : x ≠ 0) :
    ∃ d : ℕ, x ∈ mults R O d ∧ x ∉ mults R O (d+1) := by
  classical
  have h : ∃ n, x ∉ mults R O n := by
    by_contra! bad
    exact hx (eq_zero_of_mem_mults bad)
  have hn : x ∉ mults R O (Nat.find h) := Nat.find_spec h
  have pos : 0 < Nat.find h := Nat.pos_of_ne_zero fun e => hn (by rw [e]; simp)
  refine ⟨Nat.find h - 1, ?_, ?_⟩
  · by_contra no
    exact Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega) no
  · rwa [Nat.sub_add_cancel pos]

/-- Every depth from the first onwards occurs in the orbit. -/
theorem eventual_depth_of_kernel [Module.Free R O] [Module.IsTorsionFree R O]
    (hF : F ∈ T.G) (hg : g ∈ T.ker 2) (move : ¬ Commute (T.ρ g) (T.ρ F)) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ a : GalQ,
      T.ρ (a * F * a⁻¹) - T.ρ F ∈ mults R O d ∧
      T.ρ (a * F * a⁻¹) - T.ρ F ∉ mults R O (d+1) := by
  have ne : T.conj g (T.ρ F) - T.ρ F ≠ 0 :=
    sub_ne_zero.mpr (fun e => move ((T.conj_eq_self (T.ker_le 2 hg)).mp e))
  obtain ⟨d₀,lo,hi⟩ := first_depth (R := R) ne
  have allDepths (d : ℕ) (hd : d₀ ≤ d) :
      ∃ a ∈ T.ker 2, T.conj a (T.ρ F) - T.ρ F ∈ mults R O d ∧
        T.conj a (T.ρ F) - T.ρ F ∉ mults R O (d+1) := by
    induction d, hd using Nat.le_induction with
    | base => exact ⟨g,hg,lo,hi⟩
    | succ d _ ih =>
      obtain ⟨a,ha,u,v⟩ := ih
      exact ⟨a ^ Adic.L R, pow_mem ha _, exact_depth_succ T ha u v⟩
  refine ⟨d₀, fun d hd => ?_⟩
  obtain ⟨a,ha,u,v⟩ := allDepths d hd
  refine ⟨a, ?_⟩
  rw [T.map_conj (T.ker_le _ ha) hF]
  exact ⟨u,v⟩

/-- If the level-two kernel centralizes x, every conjugate is already
obtained from one of finitely many coset representatives. -/
theorem finite_orbit_of_kernel_fixed (hG : ∀ g, g ∈ T.G) {x : O}
    (fixed : ∀ g ∈ T.ker 2, Commute (T.ρ g) x) :
    (Set.range fun g => T.conj g x).Finite := by
  apply (Set.finite_range (fun q : GalQ ⧸ T.ker 2 => T.conj q.out x)).subset
  rintro _ ⟨g,rfl⟩
  refine ⟨QuotientGroup.mk g, ?_⟩
  obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul (T.ker 2) g
  change T.conj (QuotientGroup.mk g : GalQ ⧸ T.ker 2).out x = T.conj g x
  rw [hk, T.conj_mul (hG g) (hG k), LinearMap.comp_apply,
    (T.conj_eq_self (hG k)).mpr (fixed _ k.2)]

/-- The congruence condition characterizes an infinite orbit exactly.
The converse uses distinct elements at distinct finite depths. -/
theorem infinite_orbit_iff_kernel [Module.Free R O] [Module.IsTorsionFree R O]
    (hG : ∀ g, g ∈ T.G) (F : GalQ) :
    (Set.range fun g => T.conj g (T.ρ F)).Infinite ↔
      ∃ g ∈ T.ker 2, ¬ Commute (T.ρ g) (T.ρ F) := by
  constructor
  · intro inf
    by_contra! fixed
    exact inf (finite_orbit_of_kernel_fixed T hG fixed)
  rintro ⟨g,hg,move⟩
  obtain ⟨d₀,depth⟩ := eventual_depth_of_kernel T (hG F) hg move
  choose a ha using fun n : ℕ => depth (d₀+n) (Nat.le_add_right _ _)
  let f (n : ℕ) := T.ρ (a n * F * (a n)⁻¹)
  have diff {i j : ℕ} (h : i < j) : f i ≠ f j := by
    intro eq
    apply (ha i).2
    change f i - T.ρ F ∈ _
    rw [eq]
    exact mults_antitone (show d₀+i+1 ≤ d₀+j by omega) (ha j).1
  have inj : Function.Injective f := by
    intro i j eq
    exact le_antisymm (le_of_not_gt fun h => diff h eq.symm)
      (le_of_not_gt fun h => diff h eq)
  intro fin
  apply Set.infinite_range_of_injective inj
  apply fin.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨a n,(T.map_conj (hG (a n)) (hG F)).symm⟩

end AdicOrbit

section Gap
variable {ℓ : ℕ} [Fact ℓ.Prime] {W : HeightedPlaceSystem}
    [StateTheory] [ElementFunctorNoiseTheory]
    {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V]
    [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
    {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup ℚ) V}

/-- Variant of Recheck238.uniform_of_depth in which finitely many initial
depths may be missing. Only the eventual condition enters the ultrafilter. -/
theorem uniform_of_eventual_depth
    [Module.Finite ℤ_[ℓ] (Spanned ρ)] [Module.Free ℤ_[ℓ] (Spanned ρ)]
    (T : GalRep ℤ_[ℓ] (Spanned ρ)) (hG : T.G = (toQ ℚ).range)
    (hT : ∀ g, T.ρ (toQ ℚ g) = matrixOf ρ g)
    {p : ℕ} (hp : GoodPrime ρ p) (d₀ : ℕ)
    (depth : let F := (AlgebraicPrime.base p).frob
             ∀ d : ℕ, d₀ ≤ d → ∃ g : GalQ,
               T.ρ (g * F * g⁻¹) - T.ρ F ∈ mults ℤ_[ℓ] (Spanned ρ) d ∧
               T.ρ (g * F * g⁻¹) - T.ρ F ∉ mults ℤ_[ℓ] (Spanned ρ) (d + 1))
    {θ : ℝ} {tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]}
    {Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)}
    (hz : ∀ (J : Index) (s : J → ℝ), (∀ i, 0 < s i) → ShtukaOf W ρ θ tr Z J s) :
    GLN238.UniformGap (fun s m t u => W.ht (Z s m t u)) := by
  by_contra fail
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : U.toFilter ≤ atTop := Ultrafilter.of_le _
  obtain ⟨r,s,hr,hpos,rt,_,dich⟩ := GLN238.diagonal_gap _ U hu fail
  have hr1 (i : ℕ) : 1 ≤ r i := (Nat.succ_le_succ (Nat.zero_le i)).trans (hr i)
  let J : Index := ⟨ℕ, U, fun i => (r i : ℝ), fun i => by exact_mod_cast hr1 i, rt⟩
  have sz : J.PowSize ℤ_[ℓ] r (Real.log (Adic.L ℤ_[ℓ])) := by
    refine ⟨.of_forall fun _ => pow_pos (Adic.pos_real _) _, tendsto_const_nhds.congr ?_⟩
    intro i
    change _ = Real.log ((Adic.L ℤ_[ℓ] : ℝ) ^ r i) / (r i : ℝ)
    rw [Real.log_pow, mul_div_cancel_left₀ _ (show (r i : ℝ) ≠ 0 by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mp (hr1 i)))]
  choose g hg using fun i => depth (max (r i) d₀) (le_max_right _ _)
  have pair := pair_of_conjugates (W := W) (I := J) T hG hT hp r g (by
    have late : ∀ᶠ i in U, d₀ ≤ i := (eventually_ge_atTop d₀).filter_mono hu
    apply late.mono
    intro i hi
    have le : d₀ ≤ r i := hi.trans ((Nat.le_succ i).trans (hr i))
    simpa only [max_eq_left le] using hg i)
  have h := hz J s hpos
  have sh := h.short (fun _ => p) 0 (.const _) (.of_forall fun _ => hp)
  obtain ⟨E,he,ht,outside⟩ := Index.exists_measurable_of_nearly sh
  obtain ⟨a,b,x,y,ha,hb,hx,hy,hlo,hhi⟩ := pair E he ht
  have ax := outside a ha x hx
  have by' := outside b hb y hy
  simp only [mul_zero] at ax by'
  refine exclude_window h.low.toIsLattice ax by' sz (Real.log_pos (Adic.one_lt_real _)) hlo hhi ?_
  intro m hm
  exact (dich m hm).imp_right fun H => H.mono fun _ h => h.2


/-- A single noncommuting element of the level-two kernel suffices. -/
theorem uniform_of_kernel
    [Module.Finite ℤ_[ℓ] (Spanned ρ)] [Module.Free ℤ_[ℓ] (Spanned ρ)]
    (T : GalRep ℤ_[ℓ] (Spanned ρ)) (hG : T.G = (toQ ℚ).range)
    (hT : ∀ g, T.ρ (toQ ℚ g) = matrixOf ρ g)
    {p : ℕ} (hp : GoodPrime ρ p)
    {h : GalQ} (hkh : h ∈ T.ker 2)
    (hmove : ¬ Commute (T.ρ h) (T.ρ (AlgebraicPrime.base p).frob))
    {θ : ℝ} {tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]}
    {Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)}
    (hz : ∀ (J : Index) (s : J → ℝ), (∀ i, 0 < s i) → ShtukaOf W ρ θ tr Z J s) :
    GLN238.UniformGap (fun s m t u => W.ht (Z s m t u)) := by
  have hF : (AlgebraicPrime.base p).frob ∈ T.G := by rw [hG]; exact onto_Q _
  obtain ⟨d₀,depth⟩ := eventual_depth_of_kernel T hF hkh hmove
  exact uniform_of_eventual_depth T hG hT hp d₀ depth hz

variable [FiniteDimensional ℚ_[ℓ] V] [Nontrivial V] {C θ : ℝ} {p : ℕ}

/-- Test Theorem D by one Frobenius and a single congruence witness.
Only the noncommutation is measured on V. The level-two test is in the
actual integral order generated by the representation. -/
theorem test_kernel
    (hρ : IsNumberFieldGaloisRepresentation ρ) (ss : ρ.IsSemisimpleRepresentation)
    (hθ : 0 ≤ θ)
    (htrace : ∀ᶠ u : Place ℚ in cofinite, ∀ σ, IsFrobeniusAt u σ →
      SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ))
    (hp : GoodPrime ρ p)
    (F G : NumberFieldGaloisGroup ℚ) (hf : toQ ℚ F = (AlgebraicPrime.base p).frob)
    (deep : matrixOf ρ G - 1 ∈ mults ℤ_[ℓ] (Spanned ρ) 2)
    (move : ¬ Commute (ρ G) (ρ F))
    (hD : RepresentationHasShtuka W) :
    HasNonzero W ∧
      ∀ (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)),
        (∀ (I : Index) (u : I → ℝ), (∀ i, 0 < u i) → ShtukaOf W ρ θ tr Z I u) →
        GLN238.UniformGap (fun a m t u => W.ht (Z a m t u)) := by
  obtain ⟨T,_,range,_,matrix,_,small⟩ :=
    ShtukaTheory.Shtuka.ShtukaCorollaries.exists_rep hρ ss htrace
  let _ : Module.Finite ℤ_[ℓ] (Spanned ρ) := (small testIndex).finite
  let _ : Module.Free ℤ_[ℓ] (Spanned ρ) := (small testIndex).free
  have kh : toQ ℚ G ∈ T.ker 2 := by
    rw [T.mem_ker, range, matrix]
    exact ⟨onto_Q _, deep⟩
  have mv : ¬ Commute (T.ρ (toQ ℚ G)) (T.ρ (AlgebraicPrime.base p).frob) := by
    rw [← hf, matrix, matrix]
    intro comm
    exact move (congrArg (fun x : Spanned ρ => x.1) comm.eq)
  have gaps (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ))
      (hz : ∀ (I : Index) (u : I → ℝ), (∀ i, 0 < u i) → ShtukaOf W ρ θ tr Z I u) :
      GLN238.UniformGap (fun a m t u => W.ht (Z a m t u)) :=
    uniform_of_kernel T range matrix hp kh mv hz
  refine ⟨?_,gaps⟩
  obtain ⟨tr,Z,_,hz⟩ := hD ℓ ℚ V ρ C θ hρ ss hθ htrace
  obtain ⟨B,_,N,h⟩ := gaps tr Z hz
  obtain ⟨m,_,_,u,_,v,ne⟩ := h N le_rfl 1 one_pos
  exact ⟨Res ℤ_[ℓ] (Spanned ρ) m, inferInstance, inferInstance, Z 1 m u v, ne⟩

/-- An infinite orbit supplies a witness without any adelic openness
condition on the image. -/
theorem witness_of_infinite_orbit
    (T : GalRep ℤ_[ℓ] (Spanned ρ)) (hG : T.G = (toQ ℚ).range)
    (hT : ∀ g, T.ρ (toQ ℚ g) = matrixOf ρ g)
    (F : NumberFieldGaloisGroup ℚ)
    (inf : (Set.range fun g => ρ (g * F * g⁻¹)).Infinite) :
    ∃ G, matrixOf ρ G - 1 ∈ mults ℤ_[ℓ] (Spanned ρ) 2 ∧ ¬ Commute (ρ G) (ρ F) := by
  have allG (g : GalQ) : g ∈ T.G := by rw [hG]; exact onto_Q _
  by_contra! no
  have fixed (g : GalQ) (hg : g ∈ T.ker 2) : Commute (T.ρ g) (T.ρ (toQ ℚ F)) := by
    obtain ⟨a,rfl⟩ := onto_Q g
    have deep := (T.mem_ker.mp hg).2
    rw [hT] at deep
    rw [hT,hT]
    exact Subtype.ext (no a deep).eq
  have fin := finite_orbit_of_kernel_fixed T allG fixed
  apply inf
  apply (fin.image (fun x : Spanned ρ => x.1)).subset
  rintro _ ⟨a,rfl⟩
  refine ⟨_,⟨toQ ℚ a,rfl⟩,?_⟩
  change (T.conj (toQ ℚ a) (T.ρ (toQ ℚ F))).1 = ρ (a * F * a⁻¹)
  rw [← T.map_conj (allG (toQ ℚ a)) (allG (toQ ℚ F)), ← map_inv, ← map_mul, ← map_mul, hT]
  rfl

/-- Over ℚ, one good Frobenius whose conjugacy orbit in the image is
infinite suffices, for any rank and every prime ℓ (including 2). -/
theorem test_infinite_orbit
    (hρ : IsNumberFieldGaloisRepresentation ρ) (ss : ρ.IsSemisimpleRepresentation)
    (hθ : 0 ≤ θ)
    (htrace : ∀ᶠ u : Place ℚ in cofinite, ∀ σ, IsFrobeniusAt u σ →
      SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ))
    (hp : GoodPrime ρ p)
    (F : NumberFieldGaloisGroup ℚ) (hf : toQ ℚ F = (AlgebraicPrime.base p).frob)
    (inf : (Set.range fun g => ρ (g * F * g⁻¹)).Infinite)
    (hD : RepresentationHasShtuka W) :
    HasNonzero W ∧
      ∀ (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)),
        (∀ (I : Index) (u : I → ℝ), (∀ i, 0 < u i) → ShtukaOf W ρ θ tr Z I u) →
        GLN238.UniformGap (fun a m t u => W.ht (Z a m t u)) := by
  obtain ⟨T,_,range,_,matrix,_,_⟩ :=
    ShtukaTheory.Shtuka.ShtukaCorollaries.exists_rep hρ ss htrace
  obtain ⟨G,deep,move⟩ := witness_of_infinite_orbit T range matrix F inf
  exact test_kernel hρ ss hθ htrace hp F G hf deep move hD

end Gap

#print axioms eventual_depth_of_kernel
#print axioms infinite_orbit_iff_kernel
#print axioms uniform_of_eventual_depth
#print axioms test_kernel
#print axioms test_infinite_orbit

end Height238
end

end


-- Module TwoPrimes
section


/-!
# Two Frobenius polynomials suffice

At 3, the polynomial X² + 2X + 5 is irreducible, while X² + 11 splits
with distinct roots. Thus in dimension two a root B of the former cannot
commute with a traceless root A of the latter. A power of B that is 1
modulo 9 in the generated order is still noncommuting.

No choice of a stable lattice, CM action, or large-image theorem is needed.
The construction of the arithmetic representation is separate.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
noncomputable section

namespace Height238

open ShtukaTheory Weights.Statement
open ShtukaTheory.Statement (Spanned matrixOf)

/-- Integral recurrence for B^n = a_n + b_n B. -/
private def coeff : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => let c := coeff n; (-5*c.2, c.1 - 2*c.2)

section Reduction

variable {O : Type} [Ring O]

private theorem reduction (B : O) (poly : B * B + 2 * B + 5 = 0) (n : ℕ) :
    B ^ n = (coeff n).1 • (1 : O) + (coeff n).2 • B := by
  have sq : B * B = (-5 : ℤ) • (1 : O) + (-2 : ℤ) • B := by
    rw [zsmul_eq_mul, zsmul_eq_mul]
    norm_num
    rw [add_assoc] at poly
    exact (eq_neg_of_add_eq_zero_left poly).trans (by abel)
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [pow_succ, ih, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, sq, smul_add,
      smul_smul, smul_smul]
    simp only [coeff]
    rw [mul_comm (coeff n).2 (-5), mul_comm (coeff n).2 (-2), neg_mul (2 : ℤ),
      sub_smul, neg_smul (2 * (coeff n).2)]
    abel

theorem pow24 (B : O) (poly : B * B + 2 * B + 5 = 0) :
    B ^ 24 = (-88883495 : ℤ) • (1 : O) + (-121008888 : ℤ) • B := by
  rw [reduction B poly, show coeff 24 = (-88883495,-121008888) by decide]

theorem congruent_one [Algebra ℤ_[3] O] (B : O) (poly : B * B + 2 * B + 5 = 0) :
    ∃ y : O, ((3 : ℕ) : ℤ_[3]) ^ 2 • y = B ^ 24 - 1 := by
  rw [pow24 B poly]
  refine ⟨(-9875944 : ℤ) • (1 : O) + (-13445432 : ℤ) • B, ?_⟩
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℤ,
    smul_add, smul_smul, smul_smul,
    show ((↑(3^2 : ℕ)) * (-9875944 : ℤ)) = -88883495 - 1 by decide,
    show ((↑(3^2 : ℕ)) * (-13445432 : ℤ)) = -121008888 by decide,
    sub_smul, one_smul]
  abel

end Reduction

/-- Hensel at 1. The value 12 vanishes modulo 3 and the derivative 2 is a unit. -/
theorem sqrt_neg_eleven : ∃ a : ℚ_[3], a * a = -11 := by
  let P : Polynomial ℤ := Polynomial.X ^ 2 + 11
  have h12 : ‖(12 : ℤ_[3])‖ < 1 := by
    exact_mod_cast (PadicInt.norm_natCast_lt_one_iff (p := 3) (n := 12)).mpr (by decide)
  have h2 : ‖(2 : ℤ_[3])‖ = 1 := by
    exact_mod_cast (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by decide)
  have h : ‖Polynomial.aeval (1 : ℤ_[3]) P‖ <
      ‖Polynomial.aeval (1 : ℤ_[3]) P.derivative‖ ^ 2 := by
    norm_num [P, Polynomial.derivative_pow, map_ofNat, h2]
    exact h12
  obtain ⟨x, hx, _⟩ := hensels_lemma h
  have hx' : x * x = -11 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [P, map_add, map_mul, Polynomial.aeval_X, map_ofNat, pow_two] using hx
  refine ⟨(x : ℚ_[3]), ?_⟩
  exact congrArg (fun z : ℤ_[3] => (z : ℚ_[3])) hx'

section Endomorphisms

variable {V : Type} [AddCommGroup V] [Module ℚ_[3] V]
  [FiniteDimensional ℚ_[3] V] [Nontrivial V]

/-- A square root of -1 in the endomorphism ring constructed from B alone. -/
theorem complex_structure (B : Module.End ℚ_[3] V)
    (poly : B * B + 2 * B + 5 = 0) :
    ∃ J : Module.End ℚ_[3] V, J * J = -1 ∧ B = -1 + 2 * J := by
  let J := (2 : ℚ_[3])⁻¹ • (B + 1)
  have h : (2 : ℚ_[3]) • J = B + 1 :=
    smul_inv_smul₀ (by norm_num) _
  have h' : (B + 1) * (B + 1) = (-4 : ℚ_[3]) • (1 : Module.End ℚ_[3] V) := by
    rw [Algebra.smul_def, map_neg, map_ofNat, mul_one]
    have h2 : (2 : Module.End ℚ_[3] V) = 1 + 1 := by
      simpa using (Nat.cast_succ (R := Module.End ℚ_[3] V) 1)
    have h5 : (5 : Module.End ℚ_[3] V) = 4 + 1 := by
      simpa using (Nat.cast_succ (R := Module.End ℚ_[3] V) 4)
    rw [h5,h2,add_mul,one_mul] at poly
    rw [add_mul, mul_add, mul_one, one_mul]
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = B * B + (B + B) + (4 + 1) := by abel
      _ = 0 := poly
  refine ⟨J, ?_, ?_⟩
  · apply smul_right_injective (Module.End ℚ_[3] V) (show (4 : ℚ_[3]) ≠ 0 by norm_num)
    calc
      (4 : ℚ_[3]) • (J * J) = ((2 : ℚ_[3]) • J) * ((2 : ℚ_[3]) • J) := by
        rw [smul_mul_assoc (2 : ℚ_[3]) J, mul_smul_comm (2 : ℚ_[3]) J J,
          smul_smul (2 : ℚ_[3]) (2 : ℚ_[3])]
        norm_num
      _ = (4 : ℚ_[3]) • (-1 : Module.End ℚ_[3] V) := by rw [h, h', neg_smul, smul_neg]
  · have tw : (2 : ℚ_[3]) • J = 2 * J := by rw [two_smul, two_mul]
    rw [← tw, h]
    abel

/-- Every eigenspace of a map commuting with J is J-stable, hence zero or full.
The trace condition rules out scalar A. -/
theorem incompatible_at_three (A B : Module.End ℚ_[3] V)
    (dim : Module.finrank ℚ_[3] V = 2)
    (trA : LinearMap.trace ℚ_[3] V A = 0) (sqA : A * A = -11)
    (poly : B * B + 2 * B + 5 = 0) : ¬ Commute B A := by
  intro comm
  obtain ⟨J, hJ, e⟩ := complex_structure B poly
  obtain ⟨a, ha⟩ := sqrt_neg_eleven
  have an : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  have h2 : (2 : Module.End ℚ_[3] V) = 1 + 1 := by
    simpa using (Nat.cast_succ (R := Module.End ℚ_[3] V) 1)
  have ca : J * A = A * J := by
    have c := comm.eq
    rw [e, ← show (2 : ℚ_[3]) • J = 2 * J by rw [two_smul, h2, add_mul, one_mul],
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, neg_one_mul, mul_neg_one,
      add_right_inj] at c
    exact smul_right_injective _ (show (2 : ℚ_[3]) ≠ 0 by norm_num) c
  have nonscalar (b : ℚ_[3]) (nb : b ≠ 0) : A ≠ b • (1 : Module.End ℚ_[3] V) := by
    intro eq
    rw [eq, map_smul, LinearMap.trace_one, dim, smul_eq_mul] at trA
    exact (mul_ne_zero nb (by norm_num)) trA
  obtain ⟨w, hw⟩ : ∃ w : V, A w + a • w ≠ 0 := by
    by_contra! hh
    apply nonscalar (-a) (neg_ne_zero.mpr an)
    ext w
    simpa using eq_neg_of_add_eq_zero_left (hh w)
  let v := A w + a • w
  have av : A v = a • v := by
    have sq : A * A = (a * a) • (1 : Module.End ℚ_[3] V) := by
      rw [ha, Algebra.smul_def, map_neg, map_ofNat, mul_one, sqA]
    unfold v
    rw [map_add, map_smul, ← Module.End.mul_apply, sq, LinearMap.smul_apply,
      Module.End.one_apply, smul_add, smul_smul, add_comm]
  have ajv : A (J v) = a • J v := by
    rw [← Module.End.mul_apply, ← ca, Module.End.mul_apply, av, map_smul]
  have hn (x : ℚ_[3]) : x ^ 2 ≠ -1 := by rw [pow_two]; exact GLN238.no_root x
  apply nonscalar a an
  apply LinearMap.ext_on_range (GLN238.cm_cyclic hn dim J hJ v hw)
  intro i
  rw [LinearMap.smul_apply, Module.End.one_apply]
  split <;> assumption

end Endomorphisms

variable {V : Type} [AddCommGroup V] [Module ℚ_[3] V] [Module ℤ_[3] V]
  [IsScalarTower ℤ_[3] ℚ_[3] V] [FiniteDimensional ℚ_[3] V] [Nontrivial V]

theorem pow24_noncommute (A B : Module.End ℚ_[3] V)
    (poly : B * B + 2 * B + 5 = 0) (move : ¬ Commute B A) :
    ¬ Commute (B^24) A := by
  intro h
  have c := h.eq
  rw [pow24 _ poly, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, add_right_inj] at c
  rw [← Int.cast_smul_eq_zsmul ℚ_[3], ← Int.cast_smul_eq_zsmul ℚ_[3]] at c
  apply move
  exact smul_right_injective _
      (show ((-121008888 : ℤ) : ℚ_[3]) ≠ 0 by norm_num) c

theorem matrixOf_pow (ρ : Representation ℚ_[3] (NumberFieldGaloisGroup ℚ) V)
    (G : NumberFieldGaloisGroup ℚ) (n : ℕ) : matrixOf ρ (G^n) = (matrixOf ρ G)^n := by
  apply Subtype.ext
  change ρ (G^n) = (Spanned ρ).val ((matrixOf ρ G)^n)
  rw [map_pow, map_pow]
  rfl

theorem matrixOf_poly (ρ : Representation ℚ_[3] (NumberFieldGaloisGroup ℚ) V)
    (G : NumberFieldGaloisGroup ℚ) (poly : ρ G * ρ G + 2 * ρ G + 5 = 0) :
    matrixOf ρ G * matrixOf ρ G + 2 * matrixOf ρ G + 5 = 0 := by
  apply Subtype.ext
  change (Spanned ρ).val (matrixOf ρ G * matrixOf ρ G + 2 * matrixOf ρ G + 5) =
    (Spanned ρ).val 0
  simp only [map_add, map_mul, map_ofNat, map_zero]
  exact poly

theorem two_primes (ρ : Representation ℚ_[3] (NumberFieldGaloisGroup ℚ) V)
    (F G : NumberFieldGaloisGroup ℚ) (dim : Module.finrank ℚ_[3] V = 2)
    (trF : LinearMap.trace ℚ_[3] V (ρ F) = 0) (sqF : ρ F * ρ F = -11)
    (poly : ρ G * ρ G + 2 * ρ G + 5 = 0) :
    ρ.IsSemisimpleRepresentation ∧
      matrixOf ρ (G^24) - 1 ∈ mults ℤ_[3] (Spanned ρ) 2 ∧
      ¬ Commute (ρ (G^24)) (ρ F) := by
  obtain ⟨J, hJ, e⟩ := complex_structure (ρ G) poly
  refine ⟨GLN238.semisimple_3 ρ G dim J hJ 1 (Or.inl rfl) (by simpa using e), ?_, ?_⟩
  · rw [matrixOf_pow]
    exact congruent_one (matrixOf ρ G) (matrixOf_poly ρ G poly)
  · rw [map_pow]
    exact pow24_noncommute (ρ F) (ρ G) poly
      (incompatible_at_three (ρ F) (ρ G) dim trF sqF poly)

/-- Complete list of affine points modulo 11 for y² = x³ - x.
The function `GLN238.a` includes the point at infinity separately. -/
theorem points11 : GLN238.affinePoints 11 =
    [(0,0), (1,0), (4,4), (4,7), (6,1), (6,10), (8,3), (8,8), (9,4), (9,7), (10,0)] := by
  decide

theorem counts_five_eleven : GLN238.a 5 = -2 ∧ GLN238.a 11 = 0 := by
  unfold GLN238.a
  rw [GLN238.points5, points11]
  decide

#print axioms two_primes
#print axioms counts_five_eleven

end Height238
end

end


-- Module Test238
section


/-!
# A two-prime test for nonzero height
Work in the arithmetic Frobenius convention. No CM action, open-image
assumption, a priori semisimplicity, or prescribed lifts are required.
-/
noncomputable section
open scoped FiniteCoverTheory.Flags ENNReal
open Filter ShtukaTheory Weights.Statement Polynomial
open Weights.Field (toQ)
open ShtukaTheory.Statement (Spanned matrixOf GoodPrime ShtukaOf RepresentationHasShtuka)
namespace Height238
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {ρ : TestRep}

theorem CurveData.certificate (d : CurveData ρ) :
    ∃ F G : NumberFieldGaloisGroup ℚ, toQ ℚ F = (AlgebraicPrime.base 11).frob ∧
      ρ.IsSemisimpleRepresentation ∧ matrixOf ρ (G^24) - 1 ∈ mults ℤ_[3] (Spanned ρ) 2 ∧
      ¬ Commute (ρ (G^24)) (ρ F) := by
  obtain ⟨F,hF,cF⟩ := d.base_lift 11 (by decide) (by decide)
  obtain ⟨G,_,cG⟩ := d.base_lift 5 (by decide) (by decide)
  have trF := trace_of_curvePoly cF
  rw [counts_five_eleven.2, Int.cast_zero] at trF
  have a := LinearMap.aeval_self_charpoly (ρ F)
  have b := LinearMap.aeval_self_charpoly (ρ G)
  rw [cF, curvePoly, counts_five_eleven.2] at a
  rw [cG, curvePoly, counts_five_eleven.1] at b
  have sq : ρ F * ρ F = -11 := by
    rw [eq_neg_iff_add_eq_zero]
    norm_num [pow_two] at a
    exact a
  have poly : ρ G * ρ G + 2 * ρ G + 5 = 0 := by
    norm_num [pow_two, sub_eq_add_neg] at b
    exact b
  exact ⟨F,G,hF,two_primes ρ F G (by simp [Plane]) trF sq poly⟩

variable [StateTheory] [ElementFunctorNoiseTheory] {W : HeightedPlaceSystem}

theorem curve_gap (d : CurveData ρ) (hD : RepresentationHasShtuka W) :
    HasNonzero W ∧
      ∀ (tr : Spanned ρ →ₗ[ℤ_[3]] ℤ_[3]) (Z : ℝ → W.Boxes ℤ_[3] (Spanned ρ)),
        (∀ (I : Index) (u : I → ℝ), (∀ i, 0 < u i) → ShtukaOf W ρ 2 tr Z I u) →
        GLN238.UniformGap (fun a m t u => W.ht (Z a m t u)) := by
  obtain ⟨F,G,hF,ss,deep,move⟩ := d.certificate
  exact test_kernel d.galois ss (by norm_num : (0:ℝ) ≤ 2) d.small d.good11 F (G^24) hF deep move hD

theorem of_arithmetic_input (h : ArithmeticInput) (hD : RepresentationHasShtuka W) :
    HasNonzero W := by
  obtain ⟨ρ,d⟩ := h
  exact (curve_gap d hD).1

theorem positive_of_arithmetic (h : ArithmeticInput) (hD : RepresentationHasShtuka W) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ x : W.L Ω, 0 < W.ht x ∧ W.ht x ≠ ∞ :=
  finite_positive (of_arithmetic_input h hD)

#print axioms CurveData.certificate
#print axioms curve_gap
#print axioms of_arithmetic_input
#print axioms positive_of_arithmetic
#check curve_gap
#check positive_of_arithmetic
end Height238
end

end


-- Module Canonical238
section

/-!
# Retain the explicit witness in GLN Theorem D

Adapted under Apache-2.0 from constantterm/gln, revision 9924a353,
Motives/AbelianVarieties/Shtukas/Shtuka/RepresentationHasShtuka.lean.
The tail starting at "have hV := small I" is unchanged. The sole change to
the proof is to return the GalRep T, in addition to the facts about its boxes.
This information cannot be inferred solely from the existential statement of D.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ShtukaTheory.Shtuka
open Filter Weights.Statement
open ShtukaTheory.Statement (Spanned matrixOf GoodPrime FrobAt AtPrimes ShtukaOf)
open Weights.Field (toQ)

theorem canonical238 [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws]
    (W : HeightedPlaceSystem) [W.HasShtukas]
    {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
    [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
    [FiniteDimensional ℚ_[ℓ] V] [Nontrivial V]
    {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V} {C θ : ℝ}
    (hρ : IsNumberFieldGaloisRepresentation ρ) (ss : ρ.IsSemisimpleRepresentation)
    (hθ : 0 ≤ θ)
    (h : ∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ →
      SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ)) :
    ∃ (T : GalRep ℤ_[ℓ] (Spanned ρ)) (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]),
      Module.Finite ℤ_[ℓ] (Spanned ρ) ∧ Module.Free ℤ_[ℓ] (Spanned ρ) ∧
      (∀ g, T.ρ (toQ K g) = matrixOf ρ g) ∧
      ∀ (I : Index) (s : I → ℝ), (∀ i, 0 < s i) → ShtukaOf W ρ θ tr (T.shtuka W) I s := by
  obtain ⟨T, tr, hG, hS, hT, htr, small⟩ := ShtukaCorollaries.exists_rep hρ ss h
  refine ⟨T, tr, (small Height238.testIndex).finite, (small Height238.testIndex).free, hT, fun I s hs => ?_⟩
  have hV := small I
  have := hV.finite
  have := hV.free
  have z := HeightedPlaceSystem.HasShtukas.zFacts (W := W) hV
  have st := standard_self hs
  have good p : GoodPrime ρ p ↔ p.Prime ∧ p ∉ T.S := by
    rw [← Finset.mem_coe, hS]
    simp only [Galois.bad, Set.mem_ofPred_eq, not_and, not_or, not_exists, not_le, not_not]
    exact ⟨fun g => ⟨g.1, fun _ => ⟨g.2, g.3, g.4⟩⟩, fun ⟨a, b⟩ => ⟨a, (b a).1, (b a).2.1, (b a).2.2⟩⟩
  have place {ω F} (f : FrobAt W ρ ω F) : GoodPlace W (fun _ : I => T) ω :=
    ⟨⟨f.good.mono fun _ g => g.1, f.good.mono fun _ g => ((good _).1 g).2, f.moderate⟩,
      f.frob.mono fun _ e => hG.ge ⟨_, e⟩⟩
  have primes {P} (k : ∀ p a, Good (fun _ : I => T) p → I.SizeLE (fun i => p i) a →
      HoldsAtPlacesOverPrimeSequence W (fun _ => T) p fun ω => ∀ F, FrobAt W ρ ω F → P a ω F) : AtPrimes W ρ I P := fun p a ha hp =>
    Eventually.mono (k p a ⟨hp.mono fun _ g => g.1, hp.mono fun _ g => ((good _).1 g).2, ha.moderate⟩ ha)
      fun _ k F f => k (place f).degOne F f
  refine ⟨z.low hs, fun m n t hm => z.scale hs (hm.cast (fun i => (mul_div_cancel_right₀ _ (hs i).ne').symm) rfl) n t,
    fun ω F Δ f => z.lattice Δ hs (place f), fun ω F j f => ?_, primes fun p a hp ha => ?_, fun Y l k => ?_,
    primes fun p a hp _ => .of_nearly ?_⟩
  · obtain ⟨a, b⟩ := z.frob j hs (place f) st.sizeLE
    exact ⟨a.of_eq (f.frob.mono fun i e => by simp only [GalRep.conj, ← e, ← map_pow, ← map_inv, hT]),
      b.of_eq (f.frob.mono fun i e => by simp only [GalRep.conj, ← e, ← map_pow, ← map_inv, hT])⟩
  · refine (Z_frob W hV hs hp ha hθ st ?_).mono fun ω v F f => v.of_eq (f.frob.mono fun i e => by rw [← e, hT])
    obtain ⟨B, hB⟩ := Galois.exists_finset_of_cofinite h
    refine ⟨max C (B.sup id + 1 : ℕ), .of_forall fun _ v hp le _ mem => ?_⟩
    obtain ⟨g, e⟩ := hG.le mem
    obtain ⟨u, hu, F⟩ := Galois.place_of_isFrob (e ▸ AlgebraicPrime.isFrob_frob hp)
    obtain ⟨t, ht, bound⟩ := hB u (fun m => by
      rw [Weights.Field.below_eq_of_placeNorm_eq hp hu] at m
      exact (Nat.lt_of_succ_le (Nat.cast_le.1 (le_of_max_le_right le))).not_ge (Finset.le_sup (f := id) m)) g F
    refine ⟨t, PadicInt.ext ?_, (hu ▸ bound).trans (by gcongr; exact le_max_left ..)⟩
    rw [← e, hT, htr, PadicInt.coe_intCast]
    exact ht
  · refine Equal.of_le (z.low hs).toIsLattice l.toIsLattice (Z_out hV hs l st (AtLarge.atWindow (.of_forall fun p hp ha => ?_)))
    refine ((HoldsAtPlacesOverPrimeSequence.goodPlace W hp).and (.of_nearly (k p 0 ha.negligible ((hp.prime.and hp.notMem).mono fun _ => (good _).2)))).mono
      fun ω ⟨⟨g, _⟩, k⟩ => ?_
    obtain ⟨F, hF⟩ := I.skolem (P := fun i F => toQ K F = W.frob (ω i)) (g.degOne.mono fun _ m => hG.le m)
    exact ((k F ⟨g.moderate, (g.prime.and g.notMem).mono fun _ => (good _).2, hF⟩).mono (by simp)).of_eq
      (hF.mono fun i e => by rw [← e, hT]; rfl)
  · filter_upwards [Z_tfae W hV hs hp st, nearly_isLattice (z.low hs) hs st p] with ω t l _ _
    refine ⟨(W.generic_finer _).bdd (Z_one W hV hs), fun x y a b hx hy => ?_, fun x a => t x a _ (.head _) _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
    exact ((((t x a _ (.head _) _ (.tail _ (.head _))).1 hx).comp hy (Fibre.isLattice_β _) l l).mono (add_comm ..).le).of_eq
      (.of_forall fun i => LinearMap.ext_ring (by simp))

#print axioms canonical238
end ShtukaTheory.Shtuka

end


-- Module NeutralHN
section


/-!
# A nonzero canonical box forces a nonzero HN step from zero-height inputs

This implication only concerns the explicit boxes GalRep.shtuka. For the
canonical choice see Canonical238.lean. It would not be legitimate to infer
the shape of the boxes from the existential statement of Theorem D alone.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped FiniteCoverTheory.Flags ENNReal
open ShtukaTheory MeasureTheory TensorProduct
open GaussianFoundations (Flag)

namespace Height238
variable (W : HeightedPlaceSystem)

def NeutralStep (Ω : Type) : Prop :=
  ∃ C : AlgebraicPrime → W.Flag Ω, AlgebraicPrime.Simple C ∧
    (∀ v t, W.ht (C v t) = 0) ∧ ∃ t, W.ht (W.hn C t) ≠ 0

variable {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]

/-- The unmodified input in GalRep.spread, specialized to the coefficient box. -/
def rawMarks (T : GalRep R O) (s : ℝ) (n t : ℕ) (v : AlgebraicPrime) :
    W.Flag (Res R (O ⊗[R] R) n) :=
  (s * (T.raw T.frame (GalRep.win n) v / ∫ u, T.raw T.frame (GalRep.win n) u) : ℝ) •
    ((Module.finrank R O : ℝ) • GalRep.mark W (T.ρ v.frob) (W.β R n t))

theorem raw_simple (T : GalRep R O) (s : ℝ) (n t : ℕ) :
    AlgebraicPrime.Simple (rawMarks W T s n t) := by
  obtain ⟨⟨H, hH⟩, D, hD⟩ := T.stable_frame.simple (GalRep.win n)
  let G : OpenSubgroup GalQ := ⟨T.ker n, T.isOpen_ker n⟩
  refine ⟨⟨H ⊓ G, ?_⟩, D, ?_⟩
  · intro g hg v
    unfold rawMarks
    rw [hH g hg.1 v]
    by_cases d : T.raw T.frame (GalRep.win n) v = 0
    · rw [d, zero_div, mul_zero, Flag.zero_smul, Flag.zero_smul]
    · obtain ⟨w, m⟩ := T.raw_ne_zero_iff_mem_window.1 d
      have e := T.frob_smul_sub (Galois.mem_window.1 w).1
        (Galois.mem_window.1 w).2.1 (show g ∈ T.ker n from hg.2) (T.stable_frame.sub _ m)
      rw [GalRep.mark_eq_of_mk_eq (W := W) (Res.mk_eq_mk.2 e) (W.β R n t)]
  · intro v hv
    unfold rawMarks
    rw [hD v hv, zero_div, mul_zero, Flag.zero_smul]

variable [Module.Finite R O]

/-- Pointwise, not just after integration. The useful step is at u*s. -/
theorem canonical_height (T : GalRep R O) {s : ℝ} (hs : 0 < s) (n t : ℕ) (u : ℝ) :
    W.ht (T.shtuka W s n t u) = W.ht (W.hn (rawMarks W T s n t) (u*s)) := by
  unfold GalRep.shtuka GalRep.tensor GalRep.spread
  rw [W.move_eq, GaussianFoundations.Flag.map_apply, W.coe_mapM, W.ht_map,
    Flag.smul_apply _ (inv_pos.mpr hs), div_inv_eq_mul]
  rfl

variable [HeightAverageLaws]

theorem raw_neutral (T : GalRep R O) (s : ℝ) (n t : ℕ) (v : AlgebraicPrime) :
    ∀ u, W.ht (rawMarks W T s n t v u) = 0 := by
  apply (W.height_eq_zero _).mp
  unfold rawMarks
  rw [W.height_dil, W.height_dil]
  have hb := (W.height_eq_zero _).mpr (DerivedFlagNotes.zeroHeight_β W R n t)
  have hm : W.height (GalRep.mark W (T.ρ v.frob) (W.β R n t)) = 0 := by
    unfold GalRep.mark
    exact le_bot_iff.mp ((W.height_along _ _).trans hb.le)
  rw [hm, mul_zero, mul_zero]

theorem canonical_step (T : GalRep R O) {s : ℝ} (hs : 0 < s) {n t : ℕ} {u : ℝ}
    (live : W.ht (T.shtuka W s n t u) ≠ 0) : NeutralStep W (Res R (O ⊗[R] R) n) := by
  rw [canonical_height W T hs] at live
  exact ⟨_, raw_simple W T s n t, raw_neutral W T s n t, u*s, live⟩

#print axioms raw_simple
#print axioms raw_neutral
#print axioms canonical_height
#print axioms canonical_step
end Height238
end

end


-- Module Clip238
section


/-!
# Neutral input marks and a positive, finite output step

Clip the given simple marks to bounded flags, keeping every input
step neutral. A single finite set of primes works throughout.
Only the clipped output is asserted to admit a finite positive step.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped FiniteCoverTheory.Flags ENNReal Topology
open ShtukaTheory Filter MeasureTheory
open GaussianFoundations (Flag)
open FiniteCoverTheory.Flags (clip clip_mem_Icc_const tendsto_truncation
  anchor_nonneg anchor_nonpos)

namespace Height238

variable (W : HeightedPlaceSystem) {Ω : Type}

/-- A finite-support input admits one weight-scale description, with scale
times weight exactly one at each nonzero input. -/
theorem flat_weight (C : AlgebraicPrime → W.Flag Ω) (hC : AlgebraicPrime.Simple C) :
    ∃ (w : Weight) (s : ℝ), 0 < s ∧ ∀ v, s * w.d v = 1 ∨ C v = 0 := by
  classical
  obtain ⟨T, ht⟩ := hC.supp
  let S := insert 0 (T.filter fun p => p = 0 ∨ p.Prime)
  let f (v : AlgebraicPrime) : ℝ := if v.p ∈ S then 1 else 0
  have hs : ∀ p ∈ S, p = 0 ∨ p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with e | h
    · exact .inl e
    · exact (Finset.mem_filter.mp h).2
  have h0 : 0 ∈ S := Finset.mem_insert_self ..
  have hf : AlgebraicPrime.Simple f := (AlgebraicPrime.locConst_const (1 : ℝ)).simple_ite S
  have nn : ∀ v, 0 ≤ f v := fun v => by unfold f; split <;> norm_num
  have pos : 0 < ∫ v, f v := by
    unfold f
    rw [AlgebraicPrime.integral_p hs (fun _ => 1)]
    have card := Finset.card_pos.mpr (show S.Nonempty from ⟨0, h0⟩)
    simpa using (Nat.cast_pos (α := ℝ)).mpr card
  refine ⟨Weight.normalize f, ∫ v, f v, pos, fun v => ?_⟩
  by_cases h : v.p ∈ T
  · have mem : v.p ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h,v.zero_or_prime⟩)
    left
    rw [Weight.normalize_d nn hf pos, mul_div_cancel₀ _ pos.ne']
    exact ite_eq_left mem
  · exact .inr (ht v h)

variable [Finite Ω] [Nonempty Ω]

theorem finite_step {y : W.Flag Ω} (lo : W.height y ≠ 0) (hi : W.height y ≠ ∞) :
    ∃ t, 0 < W.ht (y t) ∧ W.ht (y t) ≠ ∞ := by
  have meas : Measurable fun t => W.ht (y t) :=
    measurable_of_Ioi fun c =>
      y.measurableSet_step ((W.height_lowerSemicontinuous Ω).isOpen_preimage c)
  by_contra none
  apply lo
  refine (lintegral_eq_zero_iff meas).mpr ?_
  filter_upwards [ae_lt_top meas hi] with t ht
  exact not_ne_iff.mp fun h => none ⟨t, pos_iff_ne_zero.mpr h, ht.ne⟩

variable [HeightAverageLaws]

theorem neutral_finite_step (C : AlgebraicPrime → W.Flag Ω) (hC : AlgebraicPrime.Simple C)
    (neutral : ∀ v t, W.ht (C v t) = 0) (live : ∃ t, W.ht (W.hn C t) ≠ 0) :
    ∃ C' : AlgebraicPrime → W.Flag Ω, AlgebraicPrime.Simple C' ∧
      (∀ v t, W.ht (C' v t) = 0) ∧
      ∃ t, 0 < W.ht (W.hn C' t) ∧ W.ht (W.hn C' t) ≠ ∞ := by
  classical
  obtain ⟨w,s,pos,hw⟩ := flat_weight W C hC
  have eq (D : AlgebraicPrime → W.Flag Ω) (supp : ∀ v, C v = 0 → D v = 0) :
      W.avg w s D = (s⁻¹ : ℝ) • W.hn D := by
    unfold Preworld.avg
    congr 2
    funext v
    rcases hw v with h | h
    · rw [h, Flag.one_smul]
    · rw [supp v h, Flag.smul_zero]
  have hn : W.height (W.hn C) ≠ 0 := by
    obtain ⟨t,ht⟩ := live
    exact fun h => ht ((W.height_eq_zero _).mp h t)
  have avg : 0 < W.height (W.avg w s C) := by
    rw [eq C (fun _ => id), W.height_dil]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr pos)).ne' hn
  have near : {y : W.Flag Ω | 0 < W.height y} ∈ 𝓝 (W.avg w s C) :=
    W.height_lowerSemicontinuous₂ _ _ avg
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp near
  have close : ∀ᶠ b : ℝ in atTop, ∀ y ∈ hC.finite_range.toFinset,
      dist (clip y (-b) b) y < ε/2 :=
    (eventually_all_finset _).mpr fun y _ =>
      (Metric.tendsto_nhds.mp (tendsto_truncation y)) _ (half_pos he)
  obtain ⟨b,hb,close⟩ := ((eventually_gt_atTop (0 : ℝ)).and close).exists
  let D (v : AlgebraicPrime) := clip (C v) (-b) b
  have clip_zero : clip (0 : W.Flag Ω) (-b) b = 0 :=
    FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc ⟨anchor_nonpos (neg_nonpos.mpr hb.le), anchor_nonneg hb.le⟩
  have simple : AlgebraicPrime.Simple D := hC.map (fun y => clip y (-b) b) clip_zero
  have bound : dist (W.avg w s D) (W.avg w s C) ≤ ε/2 :=
    W.dist_avg_le pos simple.loc.marks hC.loc.marks fun v _ =>
      (close (C v) (hC.finite_range.mem_toFinset.mpr ⟨v,rfl⟩)).le
  have lo : 0 < W.height (W.avg w s D) :=
    ball (Metric.mem_ball.mpr (bound.trans_lt (half_lt_self he)))
  have hi : W.height (W.avg w s D) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (W.height_avg (b := b) pos simple.loc.marks fun v _ =>
        clip_mem_Icc_const (C v) (by linarith : -b ≤ b))
  have clear (v : AlgebraicPrime) : W.height (D v) = 0 :=
    nonpos_iff_eq_zero.mp ((W.height_clip_le₂ (C v) (-b) b).trans
      ((W.height_eq_zero _).mpr (neutral v)).le)
  refine ⟨D,simple,fun v => (W.height_eq_zero _).mp (clear v),?_⟩
  obtain ⟨u,h1,h2⟩ := finite_step W lo.ne' hi
  have scale := eq D (fun v h => by unfold D; rw [h,clip_zero])
  rw [scale, Flag.smul_apply _ (inv_pos.mpr pos)] at h1 h2
  exact ⟨_,h1,h2⟩

#print axioms flat_weight
#print axioms finite_step
#print axioms neutral_finite_step
end Height238
end

end


-- Module Result238
section

/-!
# Issue 238: nonzero HN outputs from inputs of height zero

The first result refers to the *actual* untruncated canonical construction.
The second permits clipping the input flags, on the same finite domain.
It yields a step with finite, strictly positive height.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped FiniteCoverTheory.Flags ENNReal
open ShtukaTheory TensorProduct Weights.Statement
open ShtukaTheory.Statement (Spanned matrixOf ShtukaOf)
namespace Height238

def FiniteGain (W : HeightedPlaceSystem) : Prop :=
  ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
    ∃ C : AlgebraicPrime → W.Flag Ω, AlgebraicPrime.Simple C ∧
      (∀ v t, W.ht (C v t) = 0) ∧
      ∃ t, 0 < W.ht (W.hn C t) ∧ W.ht (W.hn C t) ≠ ∞

theorem canonical_exists [HeightAverageLaws] (W : HeightedPlaceSystem)
    {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [Module.Finite R O]
    (T : GalRep R O) {s : ℝ} (hs : 0 < s) {n t : ℕ} {u : ℝ}
    (live : W.ht (T.shtuka W s n t u) ≠ 0) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ NeutralStep W Ω :=
  ⟨Res R (O ⊗[R] R) n, inferInstance, inferInstance, canonical_step W T hs live⟩

variable [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws]
  (W : HeightedPlaceSystem) [W.HasShtukas]

/-- For all sufficiently large depth windows and every positive scale,
the canonical boxes contain a nonzero step, giving a neutral-input HN
witness at the corresponding modulus. No claim of finiteness on this
particular step is needed. -/
theorem canonical_windows {ρ : TestRep} (d : CurveData ρ) :
    ∃ T : GalRep ℤ_[3] (Spanned ρ),
      Module.Finite ℤ_[3] (Spanned ρ) ∧
      (∀ g, T.ρ (Weights.Field.toQ ℚ g) = matrixOf ρ g) ∧
      ∃ K : ℕ, 1 < K ∧ ∃ N : ℕ, ∀ r ≥ N, ∀ s : ℝ, 0 < s →
        ∃ n : ℕ, r < n ∧ n ≤ K*r ∧
          (∃ t ≤ n, ∃ u : ℝ, W.ht (T.shtuka W s n t u) ≠ 0) ∧
          ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ NeutralStep W Ω := by
  obtain ⟨_, _, _, ss, _, _⟩ := d.certificate
  obtain ⟨T, tr, fin, free, hT, hZ⟩ :=
    Shtuka.canonical238 W d.galois ss (by norm_num : (0 : ℝ) ≤ 2) d.small
  obtain ⟨K, hK, N, h⟩ :=
    (curve_gap d (Shtuka.theoremD W)).2 tr (T.shtuka W) hZ
  refine ⟨T, fin, hT, K, hK, N, fun r hr s hs => ?_⟩
  obtain ⟨n, hn, hn', t, ht, u, hu⟩ := h r hr s hs
  exact ⟨n, hn, hn', ⟨t, ht, u, hu⟩, canonical_exists W T hs hu⟩

/-- The concrete geometric consequence uses no extra arithmetic input. -/
theorem neutral_gain (h : ArithmeticInput) : FiniteGain W := by
  obtain ⟨ρ, d⟩ := h
  obtain ⟨T, _, _, K, _, N, h⟩ := canonical_windows W d
  obtain ⟨n, _, _, _, Ω, fin, ne, C, simple, zero, live⟩ := h N le_rfl 1 one_pos
  exact ⟨Ω, fin, ne, neutral_finite_step W C simple zero live⟩

#print axioms canonical_windows
#print axioms neutral_gain
#check canonical_windows
#check neutral_gain
end Height238
end

end


-- Module Lift238
section


/-!
# Visible gain on the embedded HN output

Parameterize just the two compatibility fields of HeightedPlaceSystem.In.
The ambient averaging operation is a parameter. When taken to be Zones.hn,
the two equalities in the hypotheses are I.ht_eq and I.hn_eq.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped FiniteCoverTheory.Flags ENNReal
open ShtukaTheory
open GaussianFoundations (Lin World Bdl ht Neutral)
open GaussianFoundations.Flag (extendedHeight eheight_ne_top eheight_eq_zero
  eht_eq_ofReal_of_finiteHeight)

namespace Height238

variable {L : Lin} [World L] {W : HeightedPlaceSystem}
  (j : ∀ {Ω : Type}, GaussianFoundations.Flag.Map (W.L Ω) (L.Sub Unit))
  (A : (AlgebraicPrime → GaussianFoundations.Flag (L.Sub Unit)) → GaussianFoundations.Flag (L.Sub Unit))
  (ht_eq : ∀ {Ω : Type} (X : W.L Ω), W.ht X = extendedHeight (j X))
  (hn_eq : ∀ {Ω : Type} {C : AlgebraicPrime → W.Flag Ω}, AlgebraicPrime.Simple C →
    GaussianFoundations.Flag.map (W.hn C) j = A (fun v => GaussianFoundations.Flag.map (C v) j))

include ht_eq hn_eq in
theorem embedded_gain (g : FiniteGain W) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∃ C : AlgebraicPrime → W.Flag Ω, AlgebraicPrime.Simple C ∧
      (∀ v t, Neutral (j (C v t))) ∧
      ∃ t : ℝ, ∃ X : W.L Ω, A (fun v => GaussianFoundations.Flag.map (C v) j) t = j X ∧
        Bdl (j X) ∧ 0 < ht (j X) ∧ ¬ Neutral (j X) := by
  obtain ⟨Ω, f, n, C, hC, hz, t, p, fin⟩ := g
  refine ⟨Ω, f, n, C, hC, fun v u => ?_, t, W.hn C t, ?_, ?_⟩
  · exact eheight_eq_zero.mp ((ht_eq _).symm.trans (hz v u))
  · rw [← hn_eq hC, GaussianFoundations.Flag.map_apply]
  · rw [ht_eq] at p fin
    have b := eheight_ne_top.mp fin
    refine ⟨b, ?_, fun hn => p.ne' (eheight_eq_zero.mpr hn)⟩
    rw [eht_eq_ofReal_of_finiteHeight b] at p
    exact ENNReal.ofReal_pos.mp p

include ht_eq hn_eq in
theorem gain_of_neutral_step
    (bounded : ∀ C : AlgebraicPrime → GaussianFoundations.Flag (L.Sub Unit),
      AlgebraicPrime.Simple C → ∀ t : ℝ, Bdl (A C t))
    {Ω : Type} (C : AlgebraicPrime → W.Flag Ω) (hC : AlgebraicPrime.Simple C)
    {t : ℝ} (live : W.ht (W.hn C t) ≠ 0) :
    Bdl (j (W.hn C t)) ∧ 0 < ht (j (W.hn C t)) ∧ ¬ Neutral (j (W.hn C t)) := by
  have b := bounded _ (hC.map (fun y => GaussianFoundations.Flag.map y j) (GaussianFoundations.Flag.map_zero _)) t
  rw [← hn_eq hC, GaussianFoundations.Flag.map_apply] at b
  rw [ht_eq] at live
  refine ⟨b, ?_, fun hn => live (eheight_eq_zero.mpr hn)⟩
  rw [eht_eq_ofReal_of_finiteHeight b] at live
  exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr live)

/- The *same* canonical step has positive finite height in any compatible
ambient where a simple family averages to a flag with bundle steps. -/
include ht_eq hn_eq in
theorem raw_embedded_step [HeightAverageLaws]
    (bounded : ∀ C : AlgebraicPrime → GaussianFoundations.Flag (L.Sub Unit),
      AlgebraicPrime.Simple C → ∀ t : ℝ, Bdl (A C t))
    {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [Module.Finite R O]
    (T : GalRep R O) {s : ℝ} (hs : 0 < s) {n t : ℕ} {u : ℝ}
    (live : W.ht (T.shtuka W s n t u) ≠ 0) :
    let C := rawMarks W T s n t
    let X := W.hn C (u*s)
    AlgebraicPrime.Simple C ∧
      (∀ v r, Neutral (j (C v r))) ∧
      A (fun v => GaussianFoundations.Flag.map (C v) j) (u*s) = j X ∧
      Bdl (j X) ∧ 0 < ht (j X) ∧ ¬ Neutral (j X) := by
  let C := rawMarks W T s n t
  have simple := raw_simple W T s n t
  rw [canonical_height W T hs] at live
  refine ⟨simple, fun v r => ?_, ?_, ?_⟩
  · exact eheight_eq_zero.mp ((ht_eq _).symm.trans (raw_neutral W T s n t v r))
  · rw [← hn_eq simple, GaussianFoundations.Flag.map_apply]
  · exact gain_of_neutral_step (W := W) (L := L) j A ht_eq hn_eq bounded C simple live

#print axioms raw_embedded_step
#print axioms embedded_gain
#print axioms gain_of_neutral_step
end Height238
end

end


-- Module Density238
section


/-!
# A bounded adjoint-image alternative for the height question

Here the extra input is GLN's explicit Chebotarev hypothesis. We use
`RampLaws.mass` to approximate any element of the image by Frobenius in
the *integral order*. If the uniform height conclusion fails even for
one witness, the entire level-two kernel acts trivially on that order.
The number of distinct conjugations is then bounded. The conclusion
concerns the adjoint action, not the size of the original image.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000

open scoped FiniteCoverTheory.Flags
open Filter MeasureTheory ShtukaTheory Weights.Statement
open Weights.Field (toQ)
open ShtukaTheory.Statement (Spanned matrixOf GoodPrime ShtukaOf RepresentationHasShtuka)

namespace Height238

section Dense
variable {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]
    (T : GalRep R O) [Chebotarev]
    {tr : O →ₗ[R] R}

/-- Specialize the weighted Chebotarev estimate to a constant representation.
The order of approximation is arbitrary, but fixed before the prime is found. -/
theorem frobenius_approx
    (sm : Shtuka.Small (fun _ : testIndex => T) tr)
    {a : GalQ} (ha : a ∈ T.G) (e : ℕ) :
    ∃ v : AlgebraicPrime, v.p.Prime ∧ v.p ∉ T.S ∧
      T.ρ v.frob - T.ρ a ∈ mults R O (e+1) := by
  obtain ⟨c,hc,estimate⟩ := Shtuka.RampLaws.mass sm e
  obtain ⟨i,at_i⟩ := estimate.exists
  let x := Real.exp (Real.sqrt (testIndex.U i))
  have pos : 0 < ∫ v, T.raw (T.cls e a) x v :=
    hc.trans_le ((at_i x le_rfl).1 a ha)
  have exists_v : ∃ v, T.raw (T.cls e a) x v ≠ 0 := by
    by_contra! no
    simp only [no, integral_zero, lt_self_iff_false] at pos
  obtain ⟨v,hv⟩ := exists_v
  obtain ⟨win,cls⟩ := T.raw_ne_zero_iff_mem_window.mp hv
  exact ⟨v,(Galois.mem_window.mp win).1,(Galois.mem_window.mp win).2.1,cls.2⟩

/-- Kernel centrality on the chosen good Frobenii implies centrality
on the entire image. Normality inside T.G transfers the hypothesis from
base lifts to all lifts before approximation. -/
theorem central_from_good
    (sm : Shtuka.Small (fun _ : testIndex => T) tr)
    (allG : ∀ a, a ∈ T.G)
    (fixed : ∀ p : ℕ, p.Prime → p ∉ T.S →
      ∀ g ∈ T.ker 2, Commute (T.ρ g) (T.ρ (AlgebraicPrime.base p).frob)) :
    ∀ g ∈ T.ker 2, ∀ a, Commute (T.ρ g) (T.ρ a) := by
  let _ : Module.Free R O := sm.free
  intro g hg a
  have lift_fixed (v : AlgebraicPrime) (pv : v.p.Prime) (good : v.p ∉ T.S) :
      T.conj g (T.ρ v.frob) = T.ρ v.frob := by
    obtain ⟨b,hb⟩ := v.exists_smul_base
    have eq : T.ρ v.frob = T.conj b (T.ρ (AlgebraicPrime.base v.p).frob) := by
      have t := T.frob_smul (v := AlgebraicPrime.base v.p)
        (by simpa using pv) (by simpa using good) (allG b) (allG _)
      rw [hb] at t
      exact t
    have k : b⁻¹ * g * b ∈ T.ker 2 := by
      simpa only [inv_inv] using T.conj_mem_ker (allG b⁻¹) hg
    have q := (T.conj_eq_self (allG _)).mpr (fixed _ pv good _ k)
    rw [eq, ← LinearMap.comp_apply, ← T.conj_mul (allG g) (allG b)]
    have swap : g * b = b * (b⁻¹ * g * b) := by group
    rw [swap, T.conj_mul (allG b) (allG _), LinearMap.comp_apply, q]
  apply (T.conj_eq_self (allG g)).mp
  apply sub_eq_zero.mp
  apply eq_zero_of_mem_mults (R := R)
  intro n
  obtain ⟨v,pv,good,close⟩ := frobenius_approx T sm (allG a) n
  have u := map_mem_mults (T.conj g) close
  rw [map_sub, lift_fixed v pv good] at u
  have d := (mults R O (n+1)).sub_mem close u
  rw [sub_sub_sub_cancel_left] at d
  exact mults_antitone (Nat.le_succ n) d

end Dense

section Adjoint
variable {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
    [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
    {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup ℚ) V}

/-- Conjugation on the full integral order generated by the image. -/
def orderAdjoint (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup ℚ) V)
    (g : NumberFieldGaloisGroup ℚ) (x : Spanned ρ) : Spanned ρ :=
  matrixOf ρ g * x * matrixOf ρ g⁻¹

/-- It suffices to commute with all generators to fix the whole order. -/
theorem kernel_fixes_order
    (T : GalRep ℤ_[ℓ] (Spanned ρ)) (allG : ∀ g, g ∈ T.G)
    (matrix : ∀ g, T.ρ (toQ ℚ g) = matrixOf ρ g)
    (central : ∀ g ∈ T.ker 2, ∀ a, Commute (T.ρ g) (T.ρ a))
    (g : GalQ) (hg : g ∈ T.ker 2) (x : Spanned ρ) :
    T.conj g x = x := by
  have sub : Spanned ρ ≤ Subalgebra.centralizer ℤ_[ℓ] {(T.ρ g).1} := by
    apply Algebra.adjoin_le
    rintro _ ⟨a,rfl⟩
    apply (Subalgebra.mem_centralizer_iff ℤ_[ℓ]).mpr
    intro b hb
    rw [Set.mem_singleton_iff.mp hb]
    have c := central g hg (toQ ℚ a)
    rw [matrix] at c
    exact congrArg (fun y : Spanned ρ => y.1) c.eq
  apply (T.conj_eq_self (allG g)).mpr
  exact Subtype.ext ((Subalgebra.mem_centralizer_iff ℤ_[ℓ]).mp (sub x.2) _ (Set.mem_singleton _))

theorem adjoint_bound
    [Module.Free ℤ_[ℓ] (Spanned ρ)] [Module.Finite ℤ_[ℓ] (Spanned ρ)]
    (T : GalRep ℤ_[ℓ] (Spanned ρ)) (allG : ∀ g, g ∈ T.G)
    (matrix : ∀ g, T.ρ (toQ ℚ g) = matrixOf ρ g)
    (central : ∀ g ∈ T.ker 2, ∀ a, Commute (T.ρ g) (T.ρ a)) :
    (Set.range (orderAdjoint ρ)).Finite ∧
    (Set.range (orderAdjoint ρ)).ncard ≤ ℓ ^ (2 * Module.finrank ℤ_[ℓ] (Spanned ρ)) := by
  let reps := fun q : GalQ ⧸ T.ker 2 => fun x => T.conj q.out x
  have sub : Set.range (orderAdjoint ρ) ⊆ Set.range reps := by
    rintro _ ⟨g,rfl⟩
    refine ⟨QuotientGroup.mk (toQ ℚ g), ?_⟩
    obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul (T.ker 2) (toQ ℚ g)
    funext x
    dsimp only [reps]
    rw [hk, T.conj_mul (allG _) (allG k), LinearMap.comp_apply,
      kernel_fixes_order T allG matrix central _ k.2, T.conj_apply,
      ← map_inv, matrix, matrix]
    rfl
  have ft := Set.finite_range reps
  refine ⟨ft.subset sub, (Set.ncard_le_ncard sub ft).trans ?_⟩
  have top : T.G = ⊤ := top_unique fun g _ => allG g
  have lim := T.index_ker_le 2
  rw [top, Subgroup.index_top, mul_one, Subgroup.index_eq_card] at lim
  exact (Finite.card_range_le reps).trans lim

variable [FiniteDimensional ℚ_[ℓ] V] [Nontrivial V]
    {W : HeightedPlaceSystem} [StateTheory] [ElementFunctorNoiseTheory] [Chebotarev]
    {C θ : ℝ}

/-- Failure for one admissible witness forces a level-two congruence
subgroup to act trivially, and hence a finite adjoint image. No assumption
that Theorem D holds for all representations is needed for this direction. -/
theorem adjoint_of_gap_failure
    (hρ : IsNumberFieldGaloisRepresentation ρ) (ss : ρ.IsSemisimpleRepresentation)
    (htrace : ∀ᶠ u : Place ℚ in cofinite, ∀ σ, IsFrobeniusAt u σ →
      SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ))
    {tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]} {Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)}
    (hz : ∀ (I : Index) (u : I → ℝ), (∀ i, 0 < u i) → ShtukaOf W ρ θ tr Z I u)
    (fail : ¬ GLN238.UniformGap (fun a m t u => W.ht (Z a m t u))) :
    (∀ g, matrixOf ρ g - 1 ∈ mults ℤ_[ℓ] (Spanned ρ) 2 → ∀ x, orderAdjoint ρ g x = x) ∧
    (Set.range (orderAdjoint ρ)).Finite ∧
    (Set.range (orderAdjoint ρ)).ncard ≤ ℓ ^ (2 * Module.finrank ℤ_[ℓ] (Spanned ρ)) := by
  obtain ⟨T,_,range,hS,matrix,_,small⟩ :=
    ShtukaTheory.Shtuka.ShtukaCorollaries.exists_rep hρ ss htrace
  have allG (g : GalQ) : g ∈ T.G := by rw [range]; exact onto_Q _
  let _ : Module.Finite ℤ_[ℓ] (Spanned ρ) := (small testIndex).finite
  let _ : Module.Free ℤ_[ℓ] (Spanned ρ) := (small testIndex).free
  have good p : GoodPrime ρ p ↔ p.Prime ∧ p ∉ T.S := by
    rw [← Finset.mem_coe, hS]
    simp only [Galois.bad, Set.mem_ofPred_eq, not_and, not_or, not_exists, not_le, not_not]
    exact ⟨fun g => ⟨g.1, fun _ => ⟨g.2, g.3, g.4⟩⟩,
      fun ⟨a, b⟩ => ⟨a, (b a).1, (b a).2.1, (b a).2.2⟩⟩
  have central := central_from_good T (small testIndex) allG
    (fun p hp hS' _ hg => by
      by_contra mv
      exact fail (uniform_of_kernel T range matrix ((good p).mpr ⟨hp,hS'⟩) hg mv hz))
  refine ⟨?_,adjoint_bound T allG matrix central⟩
  intro g deep x
  have hg : toQ ℚ g ∈ T.ker 2 := by rw [T.mem_ker, matrix]; exact ⟨allG _,deep⟩
  have e := kernel_fixes_order T allG matrix central _ hg x
  rw [T.conj_apply, ← map_inv, matrix, matrix] at e
  exact e

/-- An infinite adjoint image suffices. There is no prescribed good
prime in the hypotheses of this version. -/
theorem test_infinite_adjoint
    (hρ : IsNumberFieldGaloisRepresentation ρ) (ss : ρ.IsSemisimpleRepresentation)
    (hθ : 0 ≤ θ)
    (htrace : ∀ᶠ u : Place ℚ in cofinite, ∀ σ, IsFrobeniusAt u σ →
      SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ))
    (inf : (Set.range (orderAdjoint ρ)).Infinite)
    (hD : RepresentationHasShtuka W) :
    HasNonzero W ∧
      ∀ (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)),
        (∀ (I : Index) (u : I → ℝ), (∀ i, 0 < u i) → ShtukaOf W ρ θ tr Z I u) →
        GLN238.UniformGap (fun a m t u => W.ht (Z a m t u)) := by
  have gaps (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ))
      (hz : ∀ (I : Index) (u : I → ℝ), (∀ i, 0 < u i) → ShtukaOf W ρ θ tr Z I u) :
      GLN238.UniformGap (fun a m t u => W.ht (Z a m t u)) := by
    by_contra fail
    exact inf (adjoint_of_gap_failure hρ ss htrace hz fail).2.1
  refine ⟨?_,gaps⟩
  obtain ⟨_,_,_,_,_,_,small⟩ :=
    ShtukaTheory.Shtuka.ShtukaCorollaries.exists_rep hρ ss htrace
  let _ : Module.Finite ℤ_[ℓ] (Spanned ρ) := (small testIndex).finite
  let _ : Module.Free ℤ_[ℓ] (Spanned ρ) := (small testIndex).free
  obtain ⟨tr,Z,_,hz⟩ := hD ℓ ℚ V ρ C θ hρ ss hθ htrace
  obtain ⟨B,_,N,h⟩ := gaps tr Z hz
  obtain ⟨m,_,_,u,_,v,ne⟩ := h N le_rfl 1 one_pos
  exact ⟨Res ℤ_[ℓ] (Spanned ρ) m, inferInstance, inferInstance, Z 1 m u v, ne⟩

end Adjoint

#print axioms frobenius_approx
#print axioms central_from_good
#print axioms adjoint_of_gap_failure
#print axioms test_infinite_adjoint

end Height238
end

end


-- Module Hn238
section


/-!
# A quantitative step of the actual HN flag

Fix one element X of finite height. For every cutoff strictly below that
height and all sufficiently large positive scales, every GLN weight w
produces a finite-height step above the cutoff. The scale threshold is
independent of w. The input is the same indicator flag at every prime,
multiplied by the scale and the weight. This input need not be neutral.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped FiniteCoverTheory.Flags ENNReal Topology
open ShtukaTheory Filter MeasureTheory
open GaussianFoundations (Flag)
open FiniteCoverTheory.Flags (anchor_le_iff le_anchor_iff anchor_mono)
open AbelianMotives.Flags (inCap_ind)

namespace Height238
variable {W : HeightedPlaceSystem} {Ω : Type} [Finite Ω] [Nonempty Ω]

theorem height_ind (X : W.L Ω) : W.height (Flag.ind X) = W.ht X := by
  have e (t : ℝ) : W.ht (Flag.ind X t) =
      (Set.Ioc (0 : ℝ) 1).indicator (fun _ => W.ht X) t := by
    rw [Flag.ind_apply, Set.indicator_apply]
    split_ifs <;> first | (exfalso; grind) | simp [W.ht_top, W.ht_bot]
  simp [Preworld.height, e]

/-- A bounded flag of finite height above a cutoff must have an actual
finite-height step above that cutoff on its unit interval. -/
theorem step_above {y : W.Flag Ω} {a : ℝ≥0∞}
    (cap : y ∈ Set.Icc (Flag.const 0) (Flag.const 1))
    (lo : a < W.height y) (hi : W.height y ≠ ∞) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, a < W.ht (y t) ∧ W.ht (y t) ≠ ∞ := by
  have meas : Measurable fun t => W.ht (y t) :=
    measurable_of_Ioi fun c =>
      y.measurableSet_step ((W.height_lowerSemicontinuous Ω).isOpen_preimage c)
  by_contra none
  apply lo.not_ge
  calc
    W.height y ≤ ∫⁻ t : ℝ, (Set.Ioc (0 : ℝ) 1).indicator (fun _ => a) t := by
      apply lintegral_mono_ae
      filter_upwards [ae_lt_top meas hi] with t ht
      rw [Set.indicator_apply]
      split_ifs with h
      · exact le_of_not_gt fun l => none ⟨t, h, l, ht.ne⟩
      · rcases le_or_gt t 0 with h0 | h0
        · have top : y t = ⊤ := top_le_iff.mp
            ((anchor_le_iff.mp cap.1).ge.trans (y.step_le h0))
          rw [top, W.ht_top]
        · have h1 : 1 < t := lt_of_not_ge fun l => h ⟨h0,l⟩
          rw [le_anchor_iff.mp cap.2 t h1, W.ht_bot]
    _ = a := by simp

def hnInput (X : W.L Ω) (s : ℝ) (w : Weight) (v : AlgebraicPrime) : W.Flag Ω :=
  (s * w.d v : ℝ) • Flag.ind X

omit [Finite Ω] [Nonempty Ω] in
theorem simple_hnInput (X : W.L Ω) (s : ℝ) (w : Weight) :
    AlgebraicPrime.Simple (hnInput (W := W) X s w) :=
  (w.simple.const_mul s).map (fun a => a • Flag.ind X) (Flag.zero_smul _)

variable [HeightAverageLaws]

theorem hn_step_above (X : W.L Ω) (hf : W.ht X ≠ ∞) {a : ℝ≥0∞}
    (ha : a < W.ht X) :
    ∀ᶠ s : ℝ in atTop, ∀ w : Weight, ∃ t ∈ Set.Ioc (0 : ℝ) s,
      a < W.ht ((W.hn (hnInput (W := W) X s w)) t) ∧
      W.ht ((W.hn (hnInput (W := W) X s w)) t) ≠ ∞ := by
  let z : W.Flag Ω := Flag.ind X
  have eqz : W.height z = W.ht X := height_ind (W := W) X
  have near : {y : W.Flag Ω | a < W.height y} ∈ 𝓝 z :=
    W.height_lowerSemicontinuous₂ z a (show a < W.height z from ha.trans_eq eqz.symm)
  obtain ⟨ε, he, ball⟩ := Metric.mem_nhds_iff.mp near
  let H := (W.ht X).toReal
  have hh : W.height z ≤ ENNReal.ofReal H := by
    rw [eqz, ENNReal.ofReal_toReal hf]
  filter_upwards [eventually_gt_atTop (2 * H / ε ^ 2), eventually_gt_atTop (0 : ℝ)]
    with s hs pos
  intro w
  let y := W.avg w s (fun _ => z)
  have bound : dist y z ^ 2 ≤ 2 * H / s :=
    W.dist_avg_const pos ENNReal.toReal_nonneg hh
  have d : dist y z < ε := by
    have u := (div_lt_iff₀ (pow_pos he 2)).mp hs
    have v : 2 * H / s < ε ^ 2 :=
      (div_lt_iff₀ pos).mpr (by rwa [mul_comm _ s])
    nlinarith
  have lower : a < W.height y := ball (Metric.mem_ball.mpr d)
  have cap : y ∈ Set.Icc (Flag.const 0) (Flag.const 1) :=
    W.inCap_avg pos (.const z) (fun _ _ => inCap_ind X)
  have upper : W.height y ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (W.height_avg (w := w) (s := s) (b := 1) pos (.const z) ?_)
    exact fun _ _ => ⟨(anchor_mono (by norm_num : -(1 : ℝ) ≤ 0)).trans
      (inCap_ind X).1, (inCap_ind X).2⟩
  obtain ⟨u, hu, hlo, hhi⟩ := step_above (W := W) cap lower upper
  have cut : y u = W.hn (hnInput (W := W) X s w) (u * s) := by
    change ((s⁻¹ : ℝ) • W.hn (hnInput (W := W) X s w)) u = _
    rw [Flag.smul_apply _ (inv_pos.mpr pos), div_inv_eq_mul]
  rw [cut] at hlo hhi
  exact ⟨u*s, ⟨mul_pos hu.1 pos, mul_le_of_le_one_left pos.le hu.2⟩, hlo, hhi⟩

theorem exists_positive_hn (h : HasNonzero W) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ C : AlgebraicPrime → W.Flag Ω,
      AlgebraicPrime.Simple C ∧ ∃ t : ℝ, 0 < W.ht ((W.hn C) t) ∧
        W.ht ((W.hn C) t) ≠ ∞ := by
  obtain ⟨Ω, f, n, X, hp, hf⟩ := finite_positive h
  obtain ⟨s, hs⟩ := (hn_step_above (W := W) X hf hp).exists
  obtain ⟨t, -, ht⟩ := hs default
  exact ⟨Ω, f, n, _, simple_hnInput (W := W) X s default, t, ht⟩

#print axioms step_above
#print axioms hn_step_above
#print axioms exists_positive_hn
end Height238
end

end

end

-- kit/Count238
section
/-!
The affine point enumeration used in GLN238 agrees, at every rational
place of norm > 3, with the cardinality of the smooth reduced curve,
after adjoining the point at infinity.
-/
noncomputable section
open NumberField Weights.Statement
namespace Height238
set_option autoImplicit false
set_option maxHeartbeats 1800000

def curveModel (R : Type) [CommRing R] : WeierstrassCurve R := ⟨0,0,0,-1,0⟩

private theorem rows_nodup (p : ℕ) : (GLN238.affinePoints p).Nodup := by
  unfold GLN238.affinePoints
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => ?_, ?_⟩
  · exact (List.nodup_range.filter _).map (fun _ _ h => congrArg Prod.snd h)
  · apply List.nodup_range.imp
    intro a b h z hz hz'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨_, _, he⟩ := List.mem_map.mp hz'
    exact h (congrArg Prod.fst he.symm)

private theorem row_iff (p x y : ℕ) :
    (x,y) ∈ GLN238.affinePoints p ↔ x < p ∧ y < p ∧
      (y : ZMod p)^2 = (x : ZMod p)^3 - (x : ZMod p) := by
  have aux (hx : x < p) :
      (y*y)%p = (x^3+p-x)%p ↔ (y : ZMod p)^2 = (x : ZMod p)^3 - (x : ZMod p) := by
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_sub (by omega : x ≤ x^3+p),
      Nat.cast_add, Nat.cast_pow, ZMod.natCast_self, add_zero, pow_two]
  simp only [GLN238.affinePoints, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, h⟩, rfl, rfl⟩
    exact ⟨ha, hb, (aux ha).mp h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨x, hx, y, ⟨hy, (aux hx).mpr h⟩, rfl, rfl⟩

private def rowEquiv (p : ℕ) [NeZero p] :
    {xy : ZMod p × ZMod p // xy.2^2 = xy.1^3 - xy.1} ≃
    ↥(GLN238.affinePoints p).toFinset where
  toFun xy := ⟨(xy.1.1.val, xy.1.2.val), List.mem_toFinset.mpr <| (row_iff p _ _).mpr
    ⟨ZMod.val_lt _, ZMod.val_lt _, by simpa using xy.2⟩⟩
  invFun xy := ⟨((xy.1.1 : ZMod p), (xy.1.2 : ZMod p)),
    ((row_iff p _ _).mp (List.mem_toFinset.mp xy.2)).2.2⟩
  left_inv xy := by apply Subtype.ext; simp
  right_inv xy := by
    obtain ⟨hx,hy,_⟩ := (row_iff p _ _).mp (List.mem_toFinset.mp xy.2)
    apply Subtype.ext
    exact Prod.ext (ZMod.val_natCast_of_lt hx) (ZMod.val_natCast_of_lt hy)

theorem model_count (v : Weights.Statement.Place ℚ) (hv : 3 < Weights.Statement.ResidueFieldSize v) :
    Nat.card ((curveModel (𝓞 ℚ)).map (Ideal.Quotient.mk v.asIdeal)).toAffine.Point =
      (GLN238.affinePoints (Weights.Statement.ResidueFieldSize v)).length + 1 := by
  let p := ResidueFieldSize v
  have prime : p.Prime := by
    rw [show p = Weights.Field.below v from Weights.Field.placeNorm_rat_eq_below v]
    exact Weights.Field.below_prime v
  let _ : Fact p.Prime := ⟨prime⟩
  let _ := Ideal.Quotient.field v.asIdeal
  let _ := Fintype.ofFinite (𝓞 ℚ ⧸ v.asIdeal)
  let e : (𝓞 ℚ ⧸ v.asIdeal) ≃+* ZMod p := FiniteField.ringEquivOfCardEq (by
    rw [ZMod.card, ← Nat.card_eq_fintype_card]; rfl)
  let C := (curveModel (𝓞 ℚ)).map (Ideal.Quotient.mk v.asIdeal)
  have h2 : (2 : 𝓞 ℚ) ∉ v.asIdeal := by
    intro h
    have h' := (Weights.Field.natCast_mem_iff (p := 2) (by decide) v).mp (by simpa using h)
    rw [Weights.Field.placeNorm_rat_eq_below, h'] at hv
    omega
  have hΔ : (curveModel (𝓞 ℚ)).Δ ∉ v.asIdeal := by
    have hh : (curveModel (𝓞 ℚ)).Δ = (2 : 𝓞 ℚ)^6 := by
      norm_num [curveModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    rw [hh]
    exact fun h => h2 (v.isPrime.mem_of_pow_mem 6 h)
  let _ : C.IsElliptic := ⟨by
    rw [isUnit_iff_ne_zero]
    unfold C
    rwa [WeierstrassCurve.map_Δ, ne_eq, Ideal.Quotient.eq_zero_iff_mem]⟩
  let d : {xy : (𝓞 ℚ ⧸ v.asIdeal) × (𝓞 ℚ ⧸ v.asIdeal) // C.toAffine.Equation xy.1 xy.2} ≃
      {xy : ZMod p × ZMod p // xy.2^2 = xy.1^3 - xy.1} :=
    Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) (by
      intro xy
      change C.toAffine.Equation xy.1 xy.2 ↔ (e xy.2)^2 = (e xy.1)^3 - e xy.1
      rw [← map_pow, ← map_pow, ← map_sub, e.injective.eq_iff, WeierstrassCurve.Affine.equation_iff]
      simp [C, curveModel, WeierstrassCurve.map, sub_eq_add_neg])
  let allPoints := C.toAffine.pointEquiv.trans (d.trans (rowEquiv p)).optionCongr
  rw [Nat.card_congr allPoints, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_coe, List.toFinset_card_of_nodup (rows_nodup p)]

#print axioms model_count

end Height238
end
end

-- kit/Tate238
section
/-!
The 3-adic test for issue 238 via GLN's own elliptic-curve library.
Use the covariant Tate representation and arithmetic Frobenius throughout.
The four arguments to fromTateLaws are instantiated in ArithmeticClosed.lean.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open NumberField Weights.Statement Weights.Field ShtukaTheory Matrix
open FontaineMazurTheory.Elliptic
namespace Height238

abbrev Mat3 := Matrix (Fin 2) (Fin 2) ℤ_[3]
abbrev IntegralRep3 := NumberFieldGaloisGroup ℚ →* Mat3
abbrev ourCurve := (curveModel (𝓞 ℚ)).baseChange ℚ

theorem model_disc : (curveModel (𝓞 ℚ)).Δ = (2 : 𝓞 ℚ)^6 := by
  norm_num [curveModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem ourCurve_smooth : ourCurve.IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  change ((curveModel (𝓞 ℚ)).map (algebraMap (𝓞 ℚ) ℚ)).Δ ≠ 0
  rw [WeierstrassCurve.map_Δ, model_disc, map_pow, map_ofNat]
  norm_num

theorem model_unram (v : Place ℚ) (hv : 3 < ResidueFieldSize v) :
    (curveModel (𝓞 ℚ)).Δ ∉ v.asIdeal ∧ ((3 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := by
  rw [placeNorm_rat_eq_below] at hv
  rw [model_disc]
  constructor
  · intro h
    have hh : ((2 : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by simpa using v.isPrime.mem_of_pow_mem 6 h
    have := (natCast_mem_iff (p := 2) (by decide) v).mp hh
    omega
  · intro h
    have := (natCast_mem_iff (p := 3) (by decide) v).mp h
    omega

def extend3 : Mat3 →ₐ[ℤ_[3]] Module.End ℚ_[3] Plane :=
  ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ_[3] ≃ₐ[ℚ_[3]] Module.End ℚ_[3] Plane
    ).toAlgHom.restrictScalars ℤ_[3]).comp ((Algebra.ofId ℤ_[3] ℚ_[3]).mapMatrix)

def rationalRep (P : IntegralRep3) : TestRep := extend3.toMonoidHom.comp P

theorem continuous_rational {P : IntegralRep3} (hp : Continuous P) :
    Weights.Statement.IsContinuous (rationalRep P) := by
  intro v l
  apply l.continuous_of_finiteDimensional.comp
  change Continuous fun σ => ((P σ).map (algebraMap ℤ_[3] ℚ_[3])) *ᵥ v
  apply continuous_pi
  intro i
  simp only [mulVec, dotProduct, Matrix.map_apply]
  apply continuous_finsetSum
  intro j _
  exact Continuous.mul (continuous_subtype_val.comp
    ((continuous_apply j).comp ((continuous_apply i).comp hp))) continuous_const

theorem charpoly_rational {P : IntegralRep3} {σ : NumberFieldGaloisGroup ℚ} {p : ℕ}
    (ht : (P σ).trace = (GLN238.a p : ℤ_[3])) (hd : (P σ).det = (p : ℤ_[3])) :
    (rationalRep P σ).charpoly = curvePoly p := by
  let f := algebraMap ℤ_[3] ℚ_[3]
  change ((P σ).map f).toLin'.charpoly = _
  have htr : ((P σ).map f).trace = f (P σ).trace := (AddMonoidHom.map_trace f.toAddMonoidHom (P σ)).symm
  have hdet : ((P σ).map f).det = f (P σ).det := (f.map_det _).symm
  rw [Matrix.charpoly_toLin', Matrix.charpoly_fin_two, htr, hdet, ht, hd, map_intCast, map_natCast]
  rfl

theorem fromTateLaws
    (hex : ∃ P : IntegralRep3, IsTateRep ourCurve P)
    (hc : ∀ {P : IntegralRep3}, IsTateRep ourCurve P → Continuous P)
    (hg : ∀ {v : Place ℚ}, (curveModel (𝓞 ℚ)).Δ ∉ v.asIdeal →
      IsGood ourCurve v ∧ traceAt ourCurve v = Ideal.absNorm v.asIdeal + 1 -
        Nat.card ((curveModel (𝓞 ℚ)).map (Ideal.Quotient.mk v.asIdeal)).toAffine.Point)
    (hr : ∀ {P : IntegralRep3} {v : Place ℚ}, IsTateRep ourCurve P → IsGood ourCurve v →
      ((3 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal →
      ∀ Q : Ideal (𝓞 (AlgebraicClosure ℚ)), [Q.IsMaximal] → [Q.LiesOver v.asIdeal] →
      (∀ σ ∈ Q.inertia (NumberFieldGaloisGroup ℚ), P σ = 1) ∧
      ∀ σ : NumberFieldGaloisGroup ℚ,
        (∀ x : 𝓞 (AlgebraicClosure ℚ), σ • x - x ^ Ideal.absNorm v.asIdeal ∈ Q) →
        (P σ).trace = traceAt ourCurve v ∧ (P σ).det = Ideal.absNorm v.asIdeal) :
    ArithmeticInput := by
  obtain ⟨P, hP⟩ := hex
  refine ⟨rationalRep P, continuous_rational (hc hP), ?_, ?_⟩
  · rintro v hv σ ⟨Q,hQ,hL,hσ⟩
    have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q v.asIdeal
    obtain ⟨hΔ, h3⟩ := model_unram v hv
    have e := (hr hP (hg hΔ).1 h3 Q).1 σ (Ideal.mem_inertia.mpr hσ)
    change extend3 (P σ) = 1
    rw [e,map_one]
  · rintro v hv σ ⟨Q,hQ,hL,hσ⟩
    have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q v.asIdeal
    obtain ⟨hΔ, h3⟩ := model_unram v hv
    obtain ⟨good,ht⟩ := hg hΔ
    obtain ⟨tr,det⟩ := (hr hP good h3 Q).2 σ hσ
    refine charpoly_rational ?_ det
    rw [tr, ht, model_count v hv]
    rfl

#print axioms fromTateLaws
end Height238
end
end

-- kit/ArithmeticClosed
section
/-!
Closing the former arithmetic hypothesis from the project’s Tate module
and good-reduction proofs, without any elliptic-curve typeclass assumption.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
open NumberField FontaineMazurTheory.Elliptic
namespace Height238

theorem arithmetic_closed : ArithmeticInput := by
  let _ : ourCurve.IsElliptic := ourCurve_smooth
  refine fromTateLaws (exists_isTateRep 3 ourCurve) ?_ ?_ ?_
  · intro P h
    exact h.continuous
  · intro v h
    exact isGood_of_notMem (K := ℚ) (V := curveModel (𝓞 ℚ)) h
  · intro P v t g a Q i j
    exact t.of_isGood g a Q

#print axioms arithmetic_closed
#check arithmetic_closed
end Height238
end

-- kit/Embedding238
section
noncomputable section
namespace Height238
open ShtukaTheory
open GaussianFoundations (Lin World Bdl ht Neutral)
open GaussianFoundations.Flag (extendedHeight)

variable {W : HeightedPlaceSystem} {L : Lin} [World L]
  (J : W.toSystem.In L)
  (ht_eq : ∀ {Ω : Type} (X : W.L Ω), W.ht X = extendedHeight (J.sub X))

include ht_eq in
/-- The only extra compatibility needed beyond the underlying embedding
is the height equation. No assumptions on the local reductions, sites,
averaging operator or scaling of the original system occur here. -/
theorem nonneutral_system_image [StateTheory] [ElementFunctorNoiseTheory]
    (h : ArithmeticInput) (hD : Statement.RepresentationHasShtuka W) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∃ X : W.L Ω, Bdl (J.sub X) ∧ 0 < ht (J.sub X) ∧ ¬ Neutral (J.sub X) :=
  positive_image (W := W) (L := L) (fun {_} X => J.sub X) ht_eq
    (of_arithmetic_input h hD)

#print axioms nonneutral_system_image
#check nonneutral_system_image

end Height238
end
end

-- kit/HNStep238
section
/-!
Uniform lower bound on steps in the embedded HN output.  The fixed input
X can already be non-neutral. The separate neutral-input theorem assumes
HasShtukas and does not follow from this statement.
-/
noncomputable section
open Filter ShtukaTheory
open scoped ENNReal FiniteCoverTheory.Flags
open GaussianFoundations (Lin World Bdl ht Neutral)
open GaussianFoundations.Flag (extendedHeight eheight_eq_zero eheight_ne_top
    eht_eq_ofReal_of_finiteHeight)
namespace Height238
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {W : HeightedPlaceSystem} {L : Lin} [World L]
    (J : W.toSystem.In L)
    (A : (AlgebraicPrime → GaussianFoundations.Flag (L.Sub Unit)) →
      GaussianFoundations.Flag (L.Sub Unit))

/-- One fixed domain, object, and positive bound work at every sufficiently
large scale and every weight. The index of the output step may vary. -/
def RobustImage : Prop :=
  ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : W.L Ω,
    Bdl (J.sub X) ∧ 0 < ht (J.sub X) ∧
    ∀ᶠ s : ℝ in atTop, ∀ w : Weight,
      let C := hnInput (W := W) X s w
      AlgebraicPrime.Simple C ∧
      ∃ t ∈ Set.Ioc (0 : ℝ) s, ∃ Y : W.L Ω,
        A (fun v => GaussianFoundations.Flag.map (C v) J.sub) t = J.sub Y ∧
        Bdl (J.sub Y) ∧ ht (J.sub X) / 2 < ht (J.sub Y) ∧ ¬ Neutral (J.sub Y)

theorem robust_of_nonzero [HeightAverageLaws]
    (he : ∀ {Ω : Type} (X : W.L Ω), W.ht X = extendedHeight (J.sub X))
    (hn : ∀ {Ω : Type} {C : AlgebraicPrime → W.Flag Ω}, AlgebraicPrime.Simple C →
      GaussianFoundations.Flag.map (W.hn C) J.sub = A (fun v => GaussianFoundations.Flag.map (C v) J.sub))
    (nz : HasNonzero W) : RobustImage (W := W) J A := by
  obtain ⟨Ω, f, n, X, hX, hp, _⟩ := positive_image (W := W) (L := L) (fun {_} X => J.sub X) he nz
  have e : W.ht X = ENNReal.ofReal (ht (J.sub X)) :=
    (he X).trans (eht_eq_ofReal_of_finiteHeight hX)
  have hf : W.ht X ≠ ∞ := by rw [e]; exact ENNReal.ofReal_ne_top
  have half : ENNReal.ofReal (ht (J.sub X)/2) < W.ht X := by
    rw [e]
    exact (ENNReal.ofReal_lt_ofReal_iff hp).2 (half_lt_self hp)
  refine ⟨Ω, f, n, X, hX, hp, ?_⟩
  filter_upwards [hn_step_above (W := W) X hf half] with s hs
  intro w
  let C := hnInput (W := W) X s w
  have hC : AlgebraicPrime.Simple C := simple_hnInput (W := W) X s w
  obtain ⟨t, ht', lo, hi⟩ := hs w
  let Y := W.hn C t
  change ENNReal.ofReal (ht (J.sub X)/2) < W.ht Y at lo
  change W.ht Y ≠ ∞ at hi
  rw [he] at lo hi
  have hY := eheight_ne_top.mp hi
  refine ⟨hC, t, ht', Y, ?_, hY, ?_, ?_⟩
  · rw [← hn hC, GaussianFoundations.Flag.map_apply]
  · rw [eht_eq_ofReal_of_finiteHeight hY] at lo
    exact lt_of_not_ge fun h => lo.not_ge (ENNReal.ofReal_le_ofReal h)
  · exact fun h => (lt_of_le_of_lt bot_le lo).ne' (eheight_eq_zero.mpr h)

#print axioms robust_of_nonzero
end Height238
end
end

-- kit/Answer238
section
/-!
# GLN question 238

No arithmetic or global theory class remains as an argument of
positive_of_D. The premise is the existing theorem D on the same W.
The final statement about neutral inputs has the stronger HasShtukas
hypothesis. None of the statements infer theorem D from a bare In.
-/
noncomputable section
open ShtukaTheory
open ShtukaTheory.Statement (Spanned ShtukaOf)
open scoped FiniteCoverTheory.Flags ENNReal
open GaussianFoundations (Lin World Bdl ht Neutral)
open GaussianFoundations.Flag (extendedHeight)
namespace Height238
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {W : HeightedPlaceSystem}

/-- One arithmetic test works for every system satisfying D. There
actually are boxes with the indicated property. The gap constants
may depend on the witness and do not bound the numerical height. -/
theorem gap_witness :
    ∃ ρ : TestRep, CurveData ρ ∧ ∀ V : HeightedPlaceSystem,
    Statement.RepresentationHasShtuka V →
    ∃ (tr : Spanned ρ →ₗ[ℤ_[3]] ℤ_[3]) (Z : ℝ → V.Boxes ℤ_[3] (Spanned ρ)),
      (∀ x, tr x = LinearMap.trace ℚ_[3] Plane x.1) ∧
      (∀ (I : Index) (u : I → ℝ), (∀ i, 0 < u i) → ShtukaOf V ρ 2 tr Z I u) ∧
      GLN238.UniformGap (fun a m t u => V.ht (Z a m t u)) := by
  let _ := elementFunctorNoiseTheory_holds
  obtain ⟨ρ, d⟩ := arithmetic_closed
  obtain ⟨_, _, _, ss, _, _⟩ := d.certificate
  refine ⟨ρ, d, ?_⟩
  intro V hD
  obtain ⟨tr, Z, eq, hz⟩ := hD 3 ℚ Plane ρ 1 2 d.galois ss (by norm_num) d.small
  exact ⟨tr, Z, eq, hz, (curve_gap d hD).2 tr Z hz⟩

/-- A finite positive witness for every individual W satisfying D. -/
theorem positive_of_D (hD : Statement.RepresentationHasShtuka W) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : W.L Ω, 0 < W.ht X ∧ W.ht X ≠ ∞ := by
  let _ := elementFunctorNoiseTheory_holds
  exact positive_of_arithmetic arithmetic_closed hD

theorem impossible_zero (hD : Statement.RepresentationHasShtuka W) :
    ¬ (∀ {Ω : Type} [Finite Ω] [Nonempty Ω], ∀ X : W.L Ω, W.ht X = 0) := by
  obtain ⟨Ω, fin, ne, X, hp, _⟩ := positive_of_D hD
  exact fun z => hp.ne' (z X)

/-- The same embedding used in the height equation has a non-neutral image.
No ambient sites or averaging laws as additional parameters. -/
theorem image_of_D {L : Lin} [World L] (J : W.toSystem.In L)
    (he : ∀ {Ω : Type} (X : W.L Ω), W.ht X = extendedHeight (J.sub X))
    (hD : Statement.RepresentationHasShtuka W) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∃ X : W.L Ω, Bdl (J.sub X) ∧ 0 < ht (J.sub X) ∧ ¬ Neutral (J.sub X) := by
  let _ := elementFunctorNoiseTheory_holds
  exact nonneutral_system_image (W := W) J he arithmetic_closed hD

/-- On an embedding compatible with height and HN, there is one
strictly positive threshold, uniform in all sufficiently large
scales and all weights. No neutrality of the input is asserted. -/
theorem robust_of_D {L : Lin} [World L] (J : W.toSystem.In L)
    (A : (AlgebraicPrime → GaussianFoundations.Flag (L.Sub Unit)) →
      GaussianFoundations.Flag (L.Sub Unit))
    (he : ∀ {Ω : Type} (X : W.L Ω), W.ht X = extendedHeight (J.sub X))
    (hn : ∀ {Ω : Type} {C : AlgebraicPrime → W.Flag Ω}, AlgebraicPrime.Simple C →
      GaussianFoundations.Flag.map (W.hn C) J.sub = A (fun v => GaussianFoundations.Flag.map (C v) J.sub))
    (hD : Statement.RepresentationHasShtuka W) : RobustImage (W := W) J A := by
  let _ := elementFunctorNoiseTheory_holds
  exact robust_of_nonzero (W := W) J A he hn (of_arithmetic_input arithmetic_closed hD)

/-- The stronger hypothesis gives a finite positive step even with neutral inputs. -/
theorem gain_of_shtukas (W : HeightedPlaceSystem) [W.HasShtukas] : FiniteGain W := by
  let _ := elementFunctorNoiseTheory_holds
  exact neutral_gain W arithmetic_closed

/-- Preserve every side condition recorded by the caller on the same witness.
In particular this allows an existential package containing D to be strengthened in place. -/
theorem same_witness {P : HeightedPlaceSystem → Prop}
    (h : ∃ W, P W ∧ Statement.RepresentationHasShtuka W) :
    ∃ W, P W ∧ Statement.RepresentationHasShtuka W ∧
      ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : W.L Ω, 0 < W.ht X ∧ W.ht X ≠ ∞ := by
  obtain ⟨W, p, d⟩ := h
  exact ⟨W, p, d, positive_of_D d⟩

#print axioms gap_witness
#print axioms positive_of_D
#print axioms impossible_zero
#print axioms image_of_D
#print axioms robust_of_D
#print axioms gain_of_shtukas
#print axioms same_witness
#check positive_of_D
#check image_of_D
#check robust_of_D
#check gain_of_shtukas
end Height238
end
end

-- kit/DirectGeneric238
section

/-!
No premise on the particular choice of sites is needed. For the generic
model the intended f is the definitional identification, and its height
equation is the definition of Model.preworld. These two interfaces are
explicit in the standalone check. The native file uses the real construction.
-/
noncomputable section
open ShtukaTheory
open GaussianFoundations (Lin World Constants Bdl ht Neutral)
open GaussianFoundations.Flag (extendedHeight)
open FiniteCoverTheory.Entropy (Gauss)
open FiniteCoverTheory.Systems.Frame (generic)
namespace Height238
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem generic_of_D {W : HeightedPlaceSystem} {L : Lin} [World L] {C : Constants L}
    (G : Gauss C) (f : ∀ {Ω : Type}, W.L Ω → (generic L).Space G Ω)
    (he : ∀ {Ω : Type} (X : W.L Ω), W.ht X = extendedHeight (Generic.sub (f X)))
    (hD : Statement.RepresentationHasShtuka W) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∃ Y : (generic L).Space G Ω, Bdl (Generic.sub Y) ∧
        0 < ht (Generic.sub Y) ∧ ¬ Neutral (Generic.sub Y) := by
  have nz : HasNonzero W := by
    obtain ⟨Ω, fin, ne, X, p, _⟩ := positive_of_D hD
    exact ⟨Ω, fin, ne, X, p.ne'⟩
  obtain ⟨Ω, fin, ne, X, b, p, nn⟩ :=
    positive_image (W := W) (L := L) (fun {_} X => Generic.sub (f X)) he nz
  exact ⟨Ω, fin, ne, f X, b, p, nn⟩

#print axioms generic_of_D
#check generic_of_D
end Height238
end
end

-- kit/FixedImage238
section

/-!
Move the places while keeping the embedding and ambient HN operation fixed.
The original system need not be known to satisfy D or HasShtukas.
The premise is a realisation over suitable places, not a bare System.In.
See native/ for the proposed application of the project's construction.
-/
noncomputable section
open ShtukaTheory
open scoped ENNReal FiniteCoverTheory.Flags
open GaussianFoundations (Lin World Bdl ht Neutral)
open GaussianFoundations.Flag (extendedHeight eheight_eq_zero eheight_ne_top
    eht_eq_ofReal_of_finiteHeight)
namespace Height238
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {L : Lin} [World L] {T : ShtukaTheory.System}
    (J : T.In L)
    (A : (AlgebraicPrime → GaussianFoundations.Flag (L.Sub Unit)) →
      GaussianFoundations.Flag (L.Sub Unit))

/-- Witnessed at the level of the underlying embedding. No choice of places
or of a heighted extension is mentioned in this conclusion. -/
def NeutralGainIn : Prop :=
  ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
    ∃ C : AlgebraicPrime → T.Flag Ω, AlgebraicPrime.Simple C ∧
    (∀ v t, Neutral (J.sub (C v t))) ∧
    ∃ t : ℝ, ∃ X : T.L Ω, A (fun v => GaussianFoundations.Flag.map (C v) J.sub) t = J.sub X ∧
      Bdl (J.sub X) ∧ 0 < ht (J.sub X) ∧ ¬ Neutral (J.sub X)

/-- A new choice of readings supplies the canonical shtukas on the same
underlying system. Both comparison equations are for the fixed J and A. -/
def HasRealisation : Prop :=
  ∃ V : HeightedPlaceSystem, V.HasShtukas ∧
    ∃ e : T = V.toSystem,
      let K : V.toSystem.In L := e ▸ J
      (∀ {Ω : Type} (X : V.L Ω), V.ht X = extendedHeight (K.sub X)) ∧
      (∀ {Ω : Type} {C : AlgebraicPrime → V.Flag Ω}, AlgebraicPrime.Simple C →
        GaussianFoundations.Flag.map (V.hn C) K.sub =
          A (fun v => GaussianFoundations.Flag.map (C v) K.sub))

theorem from_realisation (h : HasRealisation J A) : NeutralGainIn J A := by
  obtain ⟨V, sv, e, h⟩ := h
  subst T
  exact embedded_gain (W := V) (L := L) J.sub A h.1 h.2 (gain_of_shtukas V)

theorem image_gain (h : NeutralGainIn J A) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∃ X : T.L Ω, Bdl (J.sub X) ∧ 0 < ht (J.sub X) ∧ ¬ Neutral (J.sub X) := by
  obtain ⟨Ω, fin, ne, _, _, _, _, X, _, hb, hp, hn⟩ := h
  exact ⟨Ω, fin, ne, X, hb, hp, hn⟩

variable {W : HeightedPlaceSystem}

/-- Pull back the very same neutral family and positive output, without
invoking D, HasShtukas or scaling on W. -/
theorem return_gain (I : W.toSystem.In L)
    (he : ∀ {Ω : Type} (X : W.L Ω), W.ht X = extendedHeight (I.sub X))
    (hn : ∀ {Ω : Type} {C : AlgebraicPrime → W.Flag Ω}, AlgebraicPrime.Simple C →
      GaussianFoundations.Flag.map (W.hn C) I.sub = A (fun v => GaussianFoundations.Flag.map (C v) I.sub))
    (g : NeutralGainIn I A) : FiniteGain W := by
  obtain ⟨Ω, fin, ne, C, simple, zero, t, X, eq, b, p, _⟩ := g
  refine ⟨Ω, fin, ne, C, simple, fun v u => (he _).trans (eheight_eq_zero.mpr (zero v u)), t, ?_⟩
  have out : I.sub (W.hn C t) = I.sub X := by
    rw [← eq, ← hn simple, GaussianFoundations.Flag.map_apply]
  rw [he, out, eht_eq_ofReal_of_finiteHeight b]
  exact ⟨ENNReal.ofReal_pos.mpr p, ENNReal.ofReal_ne_top⟩

theorem change_places (I : W.toSystem.In L)
    (he : ∀ {Ω : Type} (X : W.L Ω), W.ht X = extendedHeight (I.sub X))
    (hn : ∀ {Ω : Type} {C : AlgebraicPrime → W.Flag Ω}, AlgebraicPrime.Simple C →
      GaussianFoundations.Flag.map (W.hn C) I.sub = A (fun v => GaussianFoundations.Flag.map (C v) I.sub))
    (h : HasRealisation I A) : FiniteGain W ∧ RobustImage (W := W) I A := by
  have g := return_gain (W := W) A I he hn (from_realisation I A h)
  refine ⟨g, robust_of_nonzero (W := W) I A he hn ?_⟩
  obtain ⟨Ω, fin, ne, C, _, _, t, p, _⟩ := g
  exact ⟨Ω, fin, ne, W.hn C t, p.ne'⟩

#print axioms from_realisation
#print axioms image_gain
#print axioms return_gain
#print axioms change_places
#check change_places
end Height238
end
end

-- FullSpectrum238
section


section
/-!
# Independent products amplify height

Let P r h mean that an object of rank r and finite height h occurs on
some finite nonempty domain. Meet and join of two independent copies
give the same two update laws as intersection and union of independent
events, with height following the derivative of the rank polynomial.
No a priori bounds on r are needed for this argument.
-/
namespace Height238
set_option autoImplicit false

/-- A meet or a join always improves the height by a factor 6/5 outside
[2/5,3/5]. In the middle one first moves the rank out of this interval
without losing height. Each step takes one or two independent products. -/
theorem product_boost {P : ℝ → ℝ → Prop}
    (andRule : ∀ {r h}, P r h → P (r*r) (2*r*h))
    (orRule : ∀ {r h}, P r h → P (2*r-r*r) (2*(1-r)*h))
    {r h : ℝ} (start : P r h) (pos : 0 < h) :
    ∃ r' h', P r' h' ∧ (6/5)*h ≤ h' := by
  rcases le_or_gt r (2/5) with lo | lo
  · exact ⟨_, _, orRule start, mul_le_mul_of_nonneg_right (by linarith) pos.le⟩
  rcases le_or_gt (3/5) r with hi | hi
  · exact ⟨_, _, andRule start, mul_le_mul_of_nonneg_right (by linarith) pos.le⟩
  rcases le_or_gt (1/2) r with above | below
  · have ge : h ≤ 2*r*h := le_mul_of_one_le_left pos.le (by linarith)
    have rk : 6/5 ≤ 2*(1-r*r) := by
      nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ r) hi.le]
    exact ⟨_, _, orRule (andRule start), mul_le_mul rk ge pos.le (by linarith)⟩
  · have ge : h ≤ 2*(1-r)*h := le_mul_of_one_le_left pos.le (by linarith)
    have rk : 6/5 ≤ 2*(2*r-r*r) := by
      nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 1-r) (show 1-r ≤ 3/5 by linarith)]
    exact ⟨_, _, andRule (orRule start), mul_le_mul rk ge pos.le (by linarith)⟩

/-- The rank and height can vary with the cutoff. -/
theorem unbounded_by_products {P : ℝ → ℝ → Prop}
    (andRule : ∀ {r h}, P r h → P (r*r) (2*r*h))
    (orRule : ∀ {r h}, P r h → P (2*r-r*r) (2*(1-r)*h))
    {r h : ℝ} (start : P r h) (pos : 0 < h) (M : ℝ) :
    ∃ r' h', P r' h' ∧ M < h' := by
  have iter (n : ℕ) : ∃ x y, P x y ∧ (6/5)^n*h ≤ y := by
    induction n with
    | zero => exact ⟨_, _, start, by simp⟩
    | succ n ih =>
      obtain ⟨x, y, ready, bound⟩ := ih
      obtain ⟨u, v, done, gain⟩ := product_boost andRule orRule ready
        (lt_of_lt_of_le (by positivity) bound)
      refine ⟨u, v, done, le_trans ?_ gain⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left bound (by norm_num)
  obtain ⟨n, exceeds⟩ := pow_unbounded_of_one_lt (M/h) (show (1 : ℝ) < 6/5 by norm_num)
  obtain ⟨x, y, ready, bound⟩ := iter n
  exact ⟨x, y, ready, lt_of_lt_of_le ((div_lt_iff₀ pos).mp exceeds) bound⟩

#print axioms product_boost
#print axioms unbounded_by_products
end Height238
end


section

/-!
# Prescribing the rank and height simultaneously
The domain can change. Keep the embedding fixed throughout.
-/
namespace Height238
set_option autoImplicit false
set_option maxHeartbeats 1800000

structure SpectrumLaws (P : ℝ → ℝ → Prop) : Prop where
  unitRank : ∀ {r h}, P r h → 0 ≤ r ∧ r ≤ 1
  zero : ∀ q : ℝ, 0 < q → q < 1 → P q 0
  meet : ∀ {r h t k}, P r h → P t k → P (r*t) (t*h+r*k)
  join : ∀ {r h t k}, P r h → P t k → P (r+t-r*t) ((1-t)*h+(1-r)*k)

namespace SpectrumLaws
variable {P : ℝ → ℝ → Prop} (laws : SpectrumLaws P)
include laws

theorem unbounded {r h : ℝ} (a : P r h) (hh : 0 < h) (M : ℝ) :
    ∃ r' h', P r' h' ∧ M < h' := by
  refine unbounded_by_products ?_ ?_ a hh M
  · intro x y u
    convert laws.meet u u using 1
    ring
  · intro x y u
    convert laws.join u u using 1
    <;> ring

/-- A large finite witness is first intersected with a neutral object,
then joined with a second independent neutral object.  The two ranks
are chosen to set both coordinates of the output exactly. -/
theorem prescribe {r h : ℝ} (a : P r h) (hh : 0 < h)
    {q t : ℝ} (hq : 0 < q) (hq' : q < 1) (ht : 0 ≤ t) : P q t := by
  rcases ht.eq_or_lt with e|ht
  · rw [← e]
    exact laws.zero q hq hq'
  obtain ⟨x, H, witness, large⟩ := laws.unbounded a hh (max (t/q) (t/(1-q)))
  obtain ⟨x0, x1⟩ := laws.unitRank witness
  have qa := (max_lt_iff.mp large).1
  have qb := (max_lt_iff.mp large).2
  have H0 := lt_trans (div_pos ht hq) qa
  let u := t / H
  have up : 0 < u := div_pos ht H0
  have uq : u < q := (div_lt_iff₀ H0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hq).mp qa)
  have uq' : u < 1-q :=
    (div_lt_iff₀ H0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hq')).mp qb)
  let b := q - x*u
  have bp : 0 < b := sub_pos.mpr ((mul_le_of_le_one_left up.le x1).trans_lt uq)
  have ub : u < 1-b := by dsimp [b]; linarith [mul_nonneg x0 up.le]
  have bp' : 0 < 1-b := up.trans ub
  let c := u/(1-b)
  have cp : 0 < c := div_pos up bp'
  have cl : c < 1 := (div_lt_one bp').mpr ub
  have cancel : (1-b)*c = u := mul_div_cancel₀ u bp'.ne'
  have ratio : u * H = t := div_mul_cancel₀ t H0.ne'
  have v := laws.join (laws.meet witness (laws.zero c cp cl)) (laws.zero b bp (by linarith))
  have rEq : x*c + b - x*c*b = q := by
    calc
      _ = b + x*((1-b)*c) := by ring
      _ = q := by rw [cancel]; dsimp [b]; ring
  have hEq : (1-b)*(c*H+x*0)+(1-x*c)*0 = t := by
    rw [mul_zero, add_zero, mul_zero, add_zero, ← mul_assoc, cancel, ratio]
  rwa [rEq,hEq] at v

#print axioms unbounded
#print axioms prescribe
end SpectrumLaws
end Height238
end


section

/-! Exact neutral interpolation on the two-element domain.
The construction uses a genuine Gaussian chart of the given system. -/
noncomputable section
open ShtukaTheory
open GaussianFoundations (Lin World Neutral rk)
open MeasureTheory ProbabilityTheory Filter Set
open scoped FiniteCoverTheory.Flags Topology

namespace Height238
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem quantile238 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : ∃ t : ℝ, μ.real (Iio t) = q := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually_le_const h0).exists
  obtain ⟨b, hb, ba⟩ :=
    (((tendsto_cdf_atTop μ).eventually_const_le h1).and (eventually_ge_atTop a)).exists
  have c : ContinuousOn (cdf μ) (Icc a b) := by
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Iic b) μ :=
      (integrable_const (μ := μ) (1 : ℝ)).integrableOn
    have hc := hi.continuousOn_Iic_primitive_Iic.mono (Icc_subset_Iic_self (a := a))
    rw [show (⇑(cdf μ)) = (fun x => μ.real (Iic x)) from funext (cdf_eq_real μ)]
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using hc
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc ba c (show q ∈ Icc (cdf μ a) (cdf μ b) from ⟨ha, hb⟩)
  exact ⟨t, (measureReal_congr Iio_ae_eq_Iic).trans ((cdf_eq_real μ t).symm.trans ht)⟩

/-- A finite domain with only two elements already supplies every strict
intermediate rank, through neutral chart steps. -/
theorem whole_rank238 (T : ShtukaTheory.System) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    ∃ t : ℝ, rk ((T.whole (Fin 2) 1) t) = q := by
  let F := T.whole (Fin 2) 1
  have e : F.law = gaussianReal 0 (Real.log 2).toNNReal := by
    have h := T.displ_zero_chart (isChart_bot (Ω := Fin 2)) (fun _ => (1 : ℝ))
    change F.law = gaussianReal 0 (‖F‖ ^ 2).toNNReal at h
    have hs : ‖F‖ ^ 2 = Real.log 2 := by
      simpa using T.size_whole_sq (Ω := Fin 2) 1
    rw [h, hs]
  have hp : IsProbabilityMeasure F.law := by rw [e]; infer_instance
  have hn : NullSingletonClass F.law := by
    rw [e]
    apply nullSingletonClass_gaussianReal
    exact (Real.toNNReal_pos.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2))).ne'
  obtain ⟨t, ht⟩ := quantile238 F.law (q := 1 - q) (sub_pos.mpr h1) (sub_lt_self 1 h0)
  rw [F.law_Iio, T.total_eq] at ht
  exact ⟨t, show rk (F t) = q by linarith only [ht]⟩

theorem neutral_rank {L : Lin} [World L] {T : ShtukaTheory.System} (J : T.In L)
    {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    ∃ X : T.L (Fin 2), rk X = q ∧ Neutral (J.sub X) := by
  obtain ⟨t, ht⟩ := whole_rank238 T h0 h1
  exact ⟨T.whole (Fin 2) 1 t, ht, GaussianFoundations.Flag.eheight_eq_zero.mp
    (J.clear (fun _ => (1 : ℝ)) t (isChart_bot (Ω := Fin 2)))⟩

#print axioms quantile238
#print axioms whole_rank238
#print axioms neutral_rank
end Height238
end
end


section
/-!
Product rules for actual System.In embeddings.
This file uses only their `prod` and `embed` fields.
The degree identities use the two tensor axioms of a World directly.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open ShtukaTheory
open GaussianFoundations GaussianFoundations.Motives
open GaussianFoundations.TestsBoundedBy (move exists_move)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsProd)
open scoped FiniteCoverTheory.Flags
namespace Height238

variable {L : Lin} [World L] {T : ShtukaTheory.System}
namespace Product

theorem aut (τ : Aut L) {X : L.Sub Unit} (b : Bdl X) :
    Bdl (τ • X) ∧ ht (τ • X) = ht X := by
  have aux (σ : Aut L) {Y : L.Sub Unit} (h : Bdl Y) : Bdl (σ • Y) ∧ ht (σ • Y) ≤ ht Y := by
    have hR : Bdl (Aut.graph σ) := σ.2.1.1
    have hz : ht (Aut.graph σ) = 0 := σ.2.1.2
    have hc : Bdl (Y.comap (Mat.fst (κ := Unit))) := Bdl.comap h
    exact ⟨Bdl.relImage hR h,
      (ht_map_le _ (Bdl.inf hc hR)).trans ((ht_inf_le hc hR).trans
        ((add_le_add (ht_comap_le _ h) hz.le).trans_eq (add_zero _)))⟩
  obtain ⟨b', h⟩ := aux τ b
  exact ⟨b', h.antisymm (by simpa using (aux τ⁻¹ b').2)⟩

theorem shifted (u : Site ↪ Site) {X : L.Sub Unit} (h : Bdl X) :
    On (Set.range u) (move u X) ∧ Bdl (move u X) ∧ ht (move u X) = ht X ∧ rk (move u X) = rk X := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨g, a⟩ := Site.exists_extend c u.injective.injOn
  have he : move u X = perm g X := (exists_move u).choose_spec o a
  refine ⟨?_, ?_, ?_, (move u).rk_eq X⟩ <;> rw [he]
  · exact On.mono (On.image o g) ((Set.image_congr a).subset.trans (Set.image_subset_range ..))
  · exact Invariant.bdl_perm g h
  · exact Invariant.ht_perm g h

theorem meet_height {X Y : L.Sub Unit} (ind : Indep X Y) (a : Bdl X) (b : Bdl Y) :
    ht (X ⊓ Y) = rk Y * ht X + rk X * ht Y := by
  obtain ⟨S, h, k⟩ := ind
  have e := World.deg_tens (fun _ => 0) (fun _ => 0) h k a b
  have r := ht_reindex (Equiv.prodPUnit Unit) (Bdl.tens a b)
  rw [Lin.Sub.tens_unit, Lin.Sub.pow_unit] at r
  rw [r]
  simp only [deg, add_zero, vol_zero, zero_sub] at e
  linarith

theorem join_height {X Y : L.Sub Unit} (ind : Indep X Y) (a : Bdl X) (b : Bdl Y) :
    ht (X ⊔ Y) = (1 - rk Y) * ht X + (1 - rk X) * ht Y := by
  obtain ⟨S, h, k⟩ := ind
  have e := (World.slopes_tens (fun _ => 0) (fun _ => 0) h ((On S).top (ι := Unit)) k
    ((On Sᶜ).top (ι := Unit)) a Bdl.top b Bdl.top le_top le_top).1
  have ri := ht_reindex (Equiv.prodPUnit Unit) (Bdl.tens a b)
  have rl := ht_reindex (Equiv.prodPUnit Unit) (Bdl.tens a (Bdl.top (ι := Unit)))
  have rr := ht_reindex (Equiv.prodPUnit Unit) (Bdl.tens (Bdl.top (ι := Unit)) b)
  have rs := ht_reindex (Equiv.prodPUnit Unit)
    (Bdl.sup (Bdl.tens a (Bdl.top (ι := Unit))) (Bdl.tens (Bdl.top (ι := Unit)) b))
  simp only [Lin.Sub.reindex_sup, Lin.Sub.tens_unit, Lin.Sub.pow_unit, inf_top_eq, top_inf_eq] at ri rl rr rs
  simp only [deg, add_zero, vol_zero, zero_sub] at e
  linarith [meet_height ⟨S, h, k⟩ a b]

end Product

/-- The product implementation may depend on the embedding. The two rank
and height formulas hold in the image of this same fixed embedding. -/
theorem product_rules (J : T.In L) {Ω A : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A]
    {X : T.L Ω} {Y : T.L A} (bX : Bdl (J.sub X)) (bY : Bdl (J.sub Y)) :
    let P := J.sub (T.inl A X ⊓ T.inr Ω Y)
    let Q := J.sub (T.inl A X ⊔ T.inr Ω Y)
    Bdl P ∧ rk P = rk (J.sub X) * rk (J.sub Y) ∧
    ht P = rk (J.sub Y) * ht (J.sub X) + rk (J.sub X) * ht (J.sub Y) ∧
    Bdl Q ∧ rk Q = rk (J.sub X) + rk (J.sub Y) - rk (J.sub X) * rk (J.sub Y) ∧
    ht Q = (1 - rk (J.sub Y)) * ht (J.sub X) + (1 - rk (J.sub X)) * ht (J.sub Y) := by
  obtain ⟨φ, ψ, ⟨τ, u, v, d, f, g⟩, l, r⟩ := J.prod Ω A
  obtain ⟨ou, bu, hu, ru⟩ := Product.shifted u bX
  obtain ⟨ov, bv, hv, rv⟩ := Product.shifted v bY
  have i := On.indep ou ov d
  obtain ⟨bi, hi⟩ := Product.aut τ (Bdl.inf bu bv)
  obtain ⟨bs, hs⟩ := Product.aut τ (Bdl.sup bu bv)
  dsimp only
  rw [(J.embed (Ω × A)).inf, (J.embed (Ω × A)).sup, l X, r Y, f, g,
      ← Aut.smul_inf, ← Aut.smul_sup]
  refine ⟨bi, ?_, ?_, bs, ?_, ?_⟩
  · rw [Aut.rk_smul, i.rk_inf, ru, rv]
  · rw [hi, Product.meet_height i bu bv, ru, rv, hu, hv]
  · rw [Aut.rk_smul, i.rk_sup, ru, rv]
    ring
  · rw [hs, Product.join_height i bu bv, ru, rv, hu, hv]

#print axioms product_rules
#check product_rules
end Height238
end
end


section

/-!
# GLN #238. The finite rank-height spectrum of one fixed embedding

In these statements Ω is allowed to vary over finite nonempty domains.
There is no change to the fixed ambient space or to the embedding.
-/
noncomputable section
open ShtukaTheory Filter
open GaussianFoundations (Lin World rk ht Neutral Bdl)
open GaussianFoundations.Flag (extendedHeight eheight_eq_zero eheight_ne_top
    eht_eq_ofReal_of_finiteHeight)
open scoped ENNReal FiniteCoverTheory.Flags
namespace Height238
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {L : Lin} [World L] {T : ShtukaTheory.System}

def Occurs (J : T.In L) (r h : ℝ) : Prop :=
  ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : T.L Ω,
    Bdl (J.sub X) ∧ rk (J.sub X) = r ∧ ht (J.sub X) = h

theorem occurs_laws (J : T.In L) : SpectrumLaws (Occurs J) where
  unitRank := by
    rintro _ _ ⟨Ω, _, _, X, _, rfl, _⟩
    exact ⟨GaussianFoundations.rk_nonneg _, GaussianFoundations.rk_le_one _⟩
  zero := by
    intro q h0 h1
    obtain ⟨X,r,n⟩ := neutral_rank J h0 h1
    exact ⟨Fin 2, inferInstance, inferInstance, X, n.1, ((J.embed _).rk_eq X).trans r, n.2⟩
  meet := by
    rintro _ _ _ _ ⟨Ω, f, n, X, a, rfl, rfl⟩ ⟨A, g, m, Y, b, rfl, rfl⟩
    obtain ⟨p, pr, ph, _⟩ := product_rules J a b
    exact ⟨Ω × A, inferInstance, inferInstance, T.inl A X ⊓ T.inr Ω Y, p, pr, ph⟩
  join := by
    rintro _ _ _ _ ⟨Ω, f, n, X, a, rfl, rfl⟩ ⟨A, g, m, Y, b, rfl, rfl⟩
    obtain ⟨_, _, _, p, pr, ph⟩ := product_rules J a b
    exact ⟨Ω × A, inferInstance, inferInstance, T.inl A X ⊔ T.inr Ω Y, p, pr, ph⟩

def FullSpectrum (J : T.In L) : Prop :=
  ∀ q t : ℝ, 0 < q → q < 1 → 0 ≤ t → Occurs J q t

theorem of_positive_image (J : T.In L)
    (p : ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : T.L Ω,
      Bdl (J.sub X) ∧ 0 < ht (J.sub X) ∧ ¬ Neutral (J.sub X)) : FullSpectrum J := by
  obtain ⟨Ω, f, n, X, b, pos, _⟩ := p
  have e : Occurs J (rk (J.sub X)) (ht (J.sub X)) := ⟨Ω, f, n, X, b, rfl, rfl⟩
  exact fun _ _ h k l => (occurs_laws J).prescribe e pos h k l

theorem spectrum_of_realisation (J : T.In L)
    (A : (AlgebraicPrime → GaussianFoundations.Flag (L.Sub Unit)) → GaussianFoundations.Flag (L.Sub Unit))
    (a : HasRealisation J A) : FullSpectrum J :=
  of_positive_image J (image_gain J A (from_realisation J A a))

variable {W : HeightedPlaceSystem} (I : W.toSystem.In L)
    (he : ∀ {Ω : Type} (X : W.L Ω), W.ht X = extendedHeight (I.sub X))

include he in
theorem spectrum_iff : FullSpectrum I ↔ HasNonzero W := by
  constructor
  · intro h
    obtain ⟨Ω, f, n, X, b, _, e⟩ := h (1/2) 1 (by norm_num) (by norm_num) zero_le_one
    refine ⟨Ω, f, n, X, ?_⟩
    rw [he, eht_eq_ofReal_of_finiteHeight b,e]
    simp
  · intro h
    exact of_positive_image I (positive_image (W := W) (L := L) (fun {_} X => I.sub X) he h)

include he in
theorem spectrum_of_D (d : Statement.RepresentationHasShtuka W) : FullSpectrum I :=
  of_positive_image I (image_of_D (W := W) I he d)

include he in
theorem spectrum_witness (p : FullSpectrum I) {q t : ℝ} (hq : 0 < q) (hq' : q < 1) (ht : 0 ≤ t) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : W.L Ω, rk X = q ∧ W.ht X = ENNReal.ofReal t := by
  obtain ⟨Ω,f,n,X,b,r,h⟩ := p q t hq hq' ht
  refine ⟨Ω, f, n, X, ((I.embed _).rk_eq X).symm.trans r, ?_⟩
  rw [he, eht_eq_ofReal_of_finiteHeight b,h]

include he in
/-- Any finite lower bound for a step of the actual embedded HN.
The input may have positive height. The same input object works for all
large scales and all weights. The cutoff and the output may vary. -/
theorem arbitrary_hn_bound
    (A : (AlgebraicPrime → GaussianFoundations.Flag (L.Sub Unit)) → GaussianFoundations.Flag (L.Sub Unit))
    (hn : ∀ {Ω : Type} {C : AlgebraicPrime → W.Flag Ω}, AlgebraicPrime.Simple C →
      GaussianFoundations.Flag.map (W.hn C) I.sub = A (fun v => GaussianFoundations.Flag.map (C v) I.sub))
    (p : FullSpectrum I) {q : ℝ} (hq : 0 < q) (hq' : q < 1) (M : ℝ) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : W.L Ω, rk X = q ∧ W.ht X ≠ ∞ ∧
    ∀ᶠ s : ℝ in atTop, ∀ w : Weight, let C := hnInput (W := W) X s w
      AlgebraicPrime.Simple C ∧ ∃ t ∈ Set.Ioc (0 : ℝ) s, ∃ Y : W.L Ω,
      A (fun v => GaussianFoundations.Flag.map (C v) I.sub) t = I.sub Y ∧
      Bdl (I.sub Y) ∧ M < ht (I.sub Y) ∧ ¬ Neutral (I.sub Y) := by
  let u := max M 0 + 1
  have up : 0 < u := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  obtain ⟨Ω,f,n,X,hX,h⟩ := spectrum_witness (W := W) I he p hq hq' up.le
  have hf : W.ht X ≠ ∞ := by rw [h]; exact ENNReal.ofReal_ne_top
  have lower : ENNReal.ofReal M < W.ht X := by
    rw [h]
    exact (ENNReal.ofReal_lt_ofReal_iff up).mpr ((le_max_left _ _).trans_lt (lt_add_one _))
  refine ⟨Ω,f,n,X,hX,hf,?_⟩
  filter_upwards [hn_step_above (W := W) X hf lower] with s hs
  intro w
  let C := hnInput (W := W) X s w
  have hc : AlgebraicPrime.Simple C := simple_hnInput (W := W) X s w
  obtain ⟨t,ht',lo,hi⟩ := hs w
  let Y := W.hn C t
  change ENNReal.ofReal M < W.ht Y at lo
  change W.ht Y ≠ ∞ at hi
  rw [he] at lo hi
  have b := eheight_ne_top.mp hi
  refine ⟨hc,t,ht',Y,?_,b,?_,?_⟩
  · rw [← hn hc, GaussianFoundations.Flag.map_apply]
  · rw [eht_eq_ofReal_of_finiteHeight b] at lo
    exact lt_of_not_ge fun h => lo.not_ge (ENNReal.ofReal_le_ofReal h)
  · exact fun h => (lt_of_le_of_lt bot_le lo).ne' (eheight_eq_zero.mpr h)

#print axioms occurs_laws
#print axioms of_positive_image
#print axioms spectrum_of_realisation
#print axioms spectrum_iff
#print axioms spectrum_of_D
#print axioms spectrum_witness
#print axioms arbitrary_hn_bound
#check spectrum_iff
#check arbitrary_hn_bound
end Height238
end
end


section
noncomputable section
namespace Height238
open ShtukaTheory
open GaussianFoundations (Lin World)
open GaussianFoundations.Flag (extendedHeight)
open scoped FiniteCoverTheory.Flags
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {L : Lin} [World L] {W : HeightedPlaceSystem}
  (I : W.toSystem.In L)
  (he : ∀ {Ω : Type} (X : W.L Ω), W.ht X = extendedHeight (I.sub X))

include he in
/-- For positivity alone any auxiliary averaging operation A suffices.
It need not be the operation of the system whose height we are testing. -/
theorem from_other_average
    (A : (AlgebraicPrime → GaussianFoundations.Flag (L.Sub Unit)) → GaussianFoundations.Flag (L.Sub Unit))
    (a : HasRealisation I A) : FullSpectrum I ∧ HasNonzero W := by
  have p := spectrum_of_realisation I A a
  exact ⟨p,(spectrum_iff (W := W) I he).mp p⟩

include he in
/-- Scaling and the stated Chebotarev law supply the canonical construction. -/
theorem finite_gain_of_scaling [Chebotarev] [W.HasScaling] :
    FiniteGain W ∧ FullSpectrum I := by
  let _ : ElementFunctorNoiseTheory := elementFunctorNoiseTheory_holds
  let _ : W.HasShtukas := Shtuka.hasShtukas W
  have gain := gain_of_shtukas W
  refine ⟨gain, (spectrum_iff (W := W) I he).mpr ?_⟩
  obtain ⟨Ω,f,n,C,_,_,t,positive,_⟩ := gain
  exact ⟨Ω,f,n,W.hn C t,positive.ne'⟩

#print axioms from_other_average
#print axioms finite_gain_of_scaling
#check finite_gain_of_scaling
end Height238
end
end

end

-- Uniform238
section
/-!
# Uniformity on rectangles inside the rank interval
One finite domain works simultaneously for a continuum of prescribed pairs.
There is no requirement that its size be independent of the rectangle.
-/
namespace Height238
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
open ShtukaTheory
open GaussianFoundations (Lin World rk ht Neutral Bdl)
open GaussianFoundations.Flag (extendedHeight eht_eq_ofReal_of_finiteHeight)
open scoped ENNReal FiniteCoverTheory.Flags
variable {L : Lin} [World L] {T : ShtukaTheory.System}

theorem neutral_closed (J : T.In L) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    ∃ X : T.L (Fin 2), rk (J.sub X) = q ∧ Neutral (J.sub X) := by
  rcases h0.eq_or_lt with rfl|hq
  · have bot : J.sub (⊥ : T.L (Fin 2)) = ⊥ :=
      GaussianFoundations.rk_eq_zero.mp (by rw [(J.embed _).rk_eq]; simp)
    exact ⟨⊥, by rw [bot]; simp, by rw [bot]; exact (Neutral : GaussianFoundations.Class L).bot⟩
  obtain ⟨X,r,b⟩ := neutral_rank J hq h1
  exact ⟨X, ((J.embed _).rk_eq X).trans r, b⟩

theorem uniform_image (J : T.In L) (p : FullSpectrum J)
    {δ B : ℝ} (hd : 0 < δ) (hb : 0 ≤ B) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∀ q t : ℝ, δ ≤ q → q ≤ 1 - δ → 0 ≤ t → t ≤ B →
        ∃ X : T.L Ω, Bdl (J.sub X) ∧ rk (J.sub X) = q ∧ ht (J.sub X) = t := by
  let H := B/δ + 1
  have hH : 0 < H := add_pos_of_nonneg_of_pos (div_nonneg hb hd.le) one_pos
  obtain ⟨Ω,f,n,X,bX,rX,hX⟩ := p (1/2) H (by norm_num) (by norm_num) hH.le
  refine ⟨(Ω × Fin 2) × Fin 2, inferInstance, inferInstance, ?_⟩
  intro q t q0 q1 t0 t1
  let u := t/H
  have u0 : 0 ≤ u := div_nonneg t0 hH.le
  have ud : u < δ := (div_lt_iff₀ hH).mpr (by
    rw [mul_comm]; exact t1.trans_lt ((div_lt_iff₀ hd).mp (lt_add_one _)))
  let b := q-u/2
  have bp : 0 < b := by dsimp [b]; linarith
  have ub : u < 1-b := by dsimp [b]; linarith
  have bp' : 0 < 1-b := u0.trans_lt ub
  let c := u/(1-b)
  have cp : 0 ≤ c := div_nonneg u0 bp'.le
  have cl : c < 1 := (div_lt_one bp').mpr ub
  have cancel : (1-b)*c = u := mul_div_cancel₀ u bp'.ne'
  have ratio : u * H = t := div_mul_cancel₀ t hH.ne'
  obtain ⟨Y,rY,nY⟩ := neutral_closed J cp cl
  obtain ⟨Z,rZ,nZ⟩ := neutral_closed J bp.le (by linarith)
  have bY : Bdl (J.sub Y) := nY.1
  have bZ : Bdl (J.sub Z) := nZ.1
  have hY : ht (J.sub Y) = 0 := nY.2
  have hZ : ht (J.sub Z) = 0 := nZ.2
  let U := T.inl (Fin 2) X ⊓ T.inr Ω Y
  obtain ⟨bU,rU,hU,_⟩ := product_rules J bX bY
  obtain ⟨_,_,_,bV,rV,hV⟩ := product_rules J bU bZ
  refine ⟨T.inl (Fin 2) U ⊔ T.inr (Ω × Fin 2) Z,bV,?_,?_⟩
  · rw [rV, rU, rX, rY, rZ]
    calc
      _ = b + (1-b)*c/2 := by ring
      _ = q := by rw [cancel]; dsimp [b]; ring
  · rw [hV,hU,hZ,rZ,rY,hX,hY,mul_zero,add_zero,mul_zero,add_zero,← mul_assoc,cancel,ratio]

theorem uniform_original {W : HeightedPlaceSystem} (I : W.toSystem.In L)
    (he : ∀ {Ω : Type} (X : W.L Ω), W.ht X = extendedHeight (I.sub X))
    (p : HasNonzero W) {δ B : ℝ} (hd : 0 < δ) (hb : 0 ≤ B) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∀ q t : ℝ, δ ≤ q → q ≤ 1 - δ → 0 ≤ t → t ≤ B →
        ∃ X : W.L Ω, rk X = q ∧ W.ht X = ENNReal.ofReal t := by
  obtain ⟨Ω,f,n,k⟩ := uniform_image I ((spectrum_iff (W := W) I he).mpr p) hd hb
  refine ⟨Ω,f,n,?_⟩
  intro q t a b c d
  obtain ⟨X, e, r, h⟩ := k q t a b c d
  refine ⟨X, ((I.embed _).rk_eq X).symm.trans r, ?_⟩
  rw [he,eht_eq_ofReal_of_finiteHeight e,h]

#print axioms neutral_closed
#print axioms uniform_image
#print axioms uniform_original
#check uniform_original
end
end Height238
end

-- Bound238
section
noncomputable section
namespace Height238
open ShtukaTheory Filter
open GaussianFoundations (Lin World rk ht Neutral Bdl Flag)
open scoped ENNReal FiniteCoverTheory.Flags
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {L : Lin} [World L] {T : ShtukaTheory.System}
    (J : T.In L)
    (A : (AlgebraicPrime → GaussianFoundations.Flag (L.Sub Unit)) → GaussianFoundations.Flag (L.Sub Unit))

/-- An HN statement entirely in the image of the fixed embedding.
The scale threshold may depend on q and M, but not on the weight. -/
def UnboundedHN : Prop :=
  ∀ q M : ℝ, 0 < q → q < 1 → ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : T.L Ω,
    rk (J.sub X) = q ∧ Bdl (J.sub X) ∧
    ∀ᶠ s : ℝ in atTop, ∀ w : Weight,
      let C : AlgebraicPrime → T.Flag Ω := fun v => (s * w.d v : ℝ) • Flag.ind X
      AlgebraicPrime.Simple C ∧ ∃ t ∈ Set.Ioc (0 : ℝ) s, ∃ Y : T.L Ω,
        A (fun v => GaussianFoundations.Flag.map (C v) J.sub) t = J.sub Y ∧
        Bdl (J.sub Y) ∧ M < ht (J.sub Y) ∧ ¬ Neutral (J.sub Y)

theorem bounds_of_realisation (h : HasRealisation J A) :
    NeutralGainIn J A ∧ UnboundedHN J A := by
  refine ⟨from_realisation J A h, ?_⟩
  have p := spectrum_of_realisation J A h
  obtain ⟨V, _, e, he⟩ := h
  subst T
  intro q M hq hu
  obtain ⟨Ω, f, n, X, r, b, lo⟩ :=
    arbitrary_hn_bound (W := V) J he.1 A he.2 p hq hu M
  rw [he.1] at b
  exact ⟨Ω, f, n, X, ((J.embed _).rk_eq X).trans r,
    GaussianFoundations.Flag.eheight_ne_top.mp b, lo⟩

#print axioms bounds_of_realisation
#check bounds_of_realisation
end Height238
end
end

namespace Height238
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open GaussianFoundations (Lin World Sheaves Places Bdl ht Neutral rk)
open scoped ENNReal FiniteCoverTheory.Flags
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Zones L}

/-- One test for a completely arbitrary W.In S. No tables or prime laws. -/
theorem half_one_iff {S : Sites Z.D} {W : HeightedPlaceSystem} (I : W.In S) :
    HasNonzero W ↔ ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∃ X : W.L Ω, rk X = 1 / 2 ∧ W.ht X = 1 := by
  constructor
  · intro p
    have f := (spectrum_iff (W := W) I.toIn (fun {_} => I.ht_eq)).2 p
    simpa only [ENNReal.ofReal_one] using
      spectrum_witness (W := W) I.toIn (fun {_} => I.ht_eq) f
        (q := 1 / 2) (t := 1) (by norm_num) (by norm_num) zero_le_one
  · rintro ⟨Ω, f, n, X, _, h⟩
    exact ⟨Ω, f, n, X, h.trans_ne one_ne_zero⟩

/-- Uniform dichotomy at the exact interface named in issue 238. -/
theorem bare_dichotomy {S : Sites Z.D} {W : HeightedPlaceSystem} (I : W.In S) :
    (∀ {Ω : Type} [Finite Ω] [Nonempty Ω], ∀ X : W.L Ω, W.ht X = 0) ∨
    ∀ δ B : ℝ, 0 < δ → 0 ≤ B →
      ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
        ∀ q t : ℝ, δ ≤ q → q ≤ 1 - δ → 0 ≤ t → t ≤ B →
          ∃ X : W.L Ω, rk X = q ∧ W.ht X = ENNReal.ofReal t := by
  by_cases p : HasNonzero W
  · exact .inr fun _ _ hd hb =>
      uniform_original (W := W) I.toIn (fun {_} => I.ht_eq) p hd hb
  · exact .inl fun {Ω} f n X => by
      by_contra hz
      exact p ⟨Ω, f, n, X, hz⟩

#print axioms half_one_iff
#print axioms bare_dichotomy
#check half_one_iff
#check bare_dichotomy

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

theorem all_images (h : HasTables Z) {T : ShtukaTheory.System}
    (J : T.In L) : FullSpectrum J :=
  spectrum_of_realisation J Z.hn (realise_from_tables h J)

/-- This works even when the original zones are not the auxiliary zones.
No HasScaling, D or HasShtukas is required of this W. -/
theorem original_spectrum (h : HasTables Z) {S : Sites Z'.D}
    {W : HeightedPlaceSystem} (I : W.In S)
    {q t : ℝ} (hq : 0 < q) (hq' : q < 1) (ht : 0 ≤ t) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : W.L Ω, rk X = q ∧ W.ht X = ENNReal.ofReal t :=
  spectrum_witness (W := W) I.toIn (fun {_} => I.ht_eq) (all_images h I.toIn) hq hq' ht

/-- For neutral INPUTS we require the same zones so that the HN maps agree.
The two choices of sites may still be different. -/
theorem original_neutral (h : HasTables Z) {S : Sites Z.D}
    {W : HeightedPlaceSystem} (I : W.In S) :
    FiniteGain W ∧ RobustImage (W := W) I.toIn Z.hn :=
  change_places (W := W) Z.hn I.toIn (fun {_} => I.ht_eq)
    (fun {_} {_} => I.hn_eq) (realise_from_tables h I.toIn)

theorem generic_exact (h : HasTables Z)
    {C : GaussianFoundations.Constants L} (G : FiniteCoverTheory.Entropy.Gauss C)
    {q t : ℝ} (hq : 0 < q) (hq' : q < 1) (ht' : 0 ≤ t) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∃ X : (FiniteCoverTheory.Systems.Frame.generic L).Space G Ω,
        Bdl (ShtukaTheory.Generic.sub X) ∧ rk (ShtukaTheory.Generic.sub X) = q ∧
        ht (ShtukaTheory.Generic.sub X) = t :=
  all_images h (insideGeneric G) q t hq hq' ht'

theorem generic_uniform (h : HasTables Z)
    {C : GaussianFoundations.Constants L} (G : FiniteCoverTheory.Entropy.Gauss C)
    {δ B : ℝ} (hd : 0 < δ) (hb : 0 ≤ B) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∀ q t : ℝ, δ ≤ q → q ≤ 1 - δ → 0 ≤ t → t ≤ B →
        ∃ X : (FiniteCoverTheory.Systems.Frame.generic L).Space G Ω,
          Bdl (ShtukaTheory.Generic.sub X) ∧ rk (ShtukaTheory.Generic.sub X) = q ∧
          ht (ShtukaTheory.Generic.sub X) = t :=
  uniform_image (insideGeneric G) (all_images h (insideGeneric G)) hd hb

/-- Both statements refer to the same given G and to the actual Z.hn.
The unbounded clause is allowed nonneutral inputs. -/
theorem generic_hn (h : HasTables Z)
    {C : GaussianFoundations.Constants L} (G : FiniteCoverTheory.Entropy.Gauss C) :
    NeutralGainIn (insideGeneric G) Z.hn ∧ UnboundedHN (insideGeneric G) Z.hn :=
  bounds_of_realisation (insideGeneric G) Z.hn (realise_from_tables h (insideGeneric G))

theorem generic_positive (h : HasTables Z)
    {C : GaussianFoundations.Constants L} (G : FiniteCoverTheory.Entropy.Gauss C) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∃ X : (FiniteCoverTheory.Systems.Frame.generic L).Space G Ω,
        Bdl (ShtukaTheory.Generic.sub X) ∧ 0 < ht (ShtukaTheory.Generic.sub X) ∧
        ¬ Neutral (ShtukaTheory.Generic.sub X) := by
  obtain ⟨Ω, f, n, X, b, _, e⟩ := generic_exact h G (q := 1/2) (t := 1)
    (by norm_num) (by norm_num) zero_le_one
  have p := zero_lt_one.trans_eq e.symm
  exact ⟨Ω, f, n, X, b, p, fun a => p.ne' a.2⟩

#print axioms common_scaling_sites
#print axioms realise_from_tables
#print axioms all_images
#print axioms original_spectrum
#print axioms original_neutral
#print axioms generic_exact
#print axioms generic_positive
#print axioms generic_uniform
#print axioms generic_hn
#check generic_hn
#check original_spectrum
#check generic_exact
#check original_neutral
end Height238

namespace Height238
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open GaussianFoundations (Bdl rk ht Neutral)
open scoped ENNReal FiniteCoverTheory.Flags
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false

theorem base_generic_exact (B : AbelianMotives.Base)
    {C : GaussianFoundations.Constants B.L} (G : FiniteCoverTheory.Entropy.Gauss C)
    {q t : ℝ} (hq : 0 < q) (hq' : q < 1) (ht' : 0 ≤ t) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∃ X : (FiniteCoverTheory.Systems.Frame.generic B.L).Space G Ω,
        Bdl (ShtukaTheory.Generic.sub X) ∧ rk (ShtukaTheory.Generic.sub X) = q ∧
        ht (ShtukaTheory.Generic.sub X) = t :=
  generic_exact B.tied.hasTables G hq hq' ht'

theorem base_generic_positive (B : AbelianMotives.Base)
    {C : GaussianFoundations.Constants B.L} (G : FiniteCoverTheory.Entropy.Gauss C) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧
      ∃ X : (FiniteCoverTheory.Systems.Frame.generic B.L).Space G Ω,
        Bdl (ShtukaTheory.Generic.sub X) ∧ 0 < ht (ShtukaTheory.Generic.sub X) ∧
        ¬ Neutral (ShtukaTheory.Generic.sub X) :=
  generic_positive B.tied.hasTables G

theorem base_original (B : AbelianMotives.Base) {Z' : Zones B.L} {S : Sites Z'.D}
    {W : HeightedPlaceSystem} (I : W.In S)
    {q t : ℝ} (hq : 0 < q) (hq' : q < 1) (ht : 0 ≤ t) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : W.L Ω, rk X = q ∧ W.ht X = ENNReal.ofReal t :=
  original_spectrum B.tied.hasTables I hq hq' ht

theorem base_neutral (B : AbelianMotives.Base) {S : Sites B.zones.D}
    {W : HeightedPlaceSystem} (I : W.In S) :
    FiniteGain W ∧ RobustImage (W := W) I.toIn B.zones.hn :=
  original_neutral B.tied.hasTables I

#print axioms base_generic_exact
#print axioms base_generic_positive
#print axioms base_original
#print axioms base_neutral
#check base_generic_exact
#check base_original
#check base_neutral
end Height238
