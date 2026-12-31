import Motives.AbelianVarieties.Shtukas.Statement.RepresentationHasShtuka
import Motives.AbelianVarieties.Shtukas.Chart.BetaFlags
import Motives.AbelianVarieties.Shtukas.Chart.ReadingPartitions
import Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps
import Motives.AbelianVarieties.Shtukas.Basic.Places
import Motives.AbelianVarieties.Weights.NumberField.GaloisGroup
import Reciprocity.FontaineMazur.EllipticCurves.GoodReduction
import Reciprocity.FontaineMazur.EllipticCurves.TateModule
import Motives.AbelianVarieties.Shtukas.Galois.Frobenius
import Motives.AbelianVarieties.Shtukas.Shtuka.Main
import Motives.AbelianVarieties.Shtukas.State.Main
import Motives.AbelianVarieties.Shtukas.Noise.Main
import Motives.AbelianVarieties.Shtukas.Average.Main
import Motives.AbelianVarieties.Shtukas.Galois.Main
import Motives.AbelianVarieties.Shtukas.Chart.Nakayama
import Motives.AbelianVarieties.Shtukas.Chart.ShortAverage
import Motives.AbelianVarieties.Model.Main

/-!
Theorem D excludes height zero.

Main statement, `ZeroHeightCurve.exists_ht_ne_zero_of_theoremD`: under the theory classes `[StateTheory]
[ElementFunctorNoiseTheory]`, every `HeightedPlaceSystem` `W` with `RepresentationHasShtuka W` has an element of
nonzero height. `not_theoremD_of_ht_zero` is the same read the other way. There is no hypothesis on a representation:
the proof applies `RepresentationHasShtuka W` to the library's Tate representation of `y² = x³ - x` at `ℓ = 3`
(`FontaineMazurTheory.Elliptic.exists_isTateRep`), with the base Frobenius at `7`, a Frobenius at the place of norm
`5`, the count of `8` points over the residue field of norm `5`, and complex multiplication `(x, y) ↦ (-x, ι y)` on
the Tate module, all constructed in this file (`exists_cm_data`).

Corollaries (section `Corollaries`): `exists_ht_ne_zero_of_hasShtukas`, under the hypotheses of the library's
`ShtukaTheory.Shtuka.theoremD` (`[StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws]`, `[W.HasShtukas]`);
`exists_ht_ne_zero_of_hasScaling`, for every `W` with `[W.HasScaling]`, the theory classes and `W.HasShtukas` being
supplied by the library's instances and by its `elementFunctorNoiseTheory_holds`; `exists_in_ht_ne_zero`, for every
`B : AbelianMotives.Base`, some sites `S` and some `W` with `Nonempty (W.In S)` and an element of nonzero height
(from the library's `Base.exists_placeSystem_scaling_counts`).

Not addressed: a `HeightedPlaceSystem` satisfying `In` alone, with neither `RepresentationHasShtuka W` nor
`HasScaling`. Not compiled here: the library's `base_exists`, which gives an `AbelianMotives.Base`.

The relations used (`J² = -1`, `ρ(F)J = -Jρ(F)`, `ρ(G)J = Jρ(G)`, `ρ(G)² + 2ρ(G) + 5 = 0`) and the curve are those of
the second reply to upstream issue 238 (https://github.com/constantterm/gln/issues/238). That reply describes a Lean
file. A later comment by its author attaches an archive, described in `OPEN-ITEMS.md` item 1; this file does not use
it, and has no uniform bound of the kind the reply describes.

The file is built in layers, each kept with its own statement: `DerivedFlagsClosed.lean` (repeated so that the file
stands alone); `ZeroHeightThmD.exists_ht_ne_zero_of_galois`; `ZeroHeightHG.exists_ht_ne_zero_of_cm_rat`;
`ZeroHeightRep.exists_ht_ne_zero_of_cm_min`; `ZeroHeightTate.exists_ht_ne_zero_of_isTateRep` and
`exists_ht_ne_zero_of_cmCurve`; then namespace `ZeroHeightCurve`. Each of the intermediate statements, from
`exists_ht_ne_zero_of_galois` on, has hypotheses on a representation that the later ones discharge. The comments between layers record how the file grew.

Notes only: not a Lake target. Written by an AI model (Claude), checked with `lake env lean` and `#print axioms`
at commit 9924a353 (Lean 4.34.1). Not by, and not endorsed by, the author of this library. Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[Finite Ω]` `[Nonempty Ω]` `[∀ i, AddCommGroup (X i)]` `[∀ i, AddCommGroup (X' i)]`
`[∀ i, Finite (X i)]` `[∀ i, Finite (X' i)]` `[CommRing R]` `[Adic R]` `[AddCommGroup M]` `[Module R M]`
`[AddCommGroup M']` `[Module R M']` `[∀ n, Finite (Res R M n)]` `[∀ n, Finite (Res R M' n)]` `[Module.Finite R M]`
`[Module.Finite R M']` `[CommRing C]` `[Ring A]` `[Algebra ℤ_[3] A]` `[Field K]` `[NumberField K]`
`[AddCommGroup V]` `[Module ℚ_[3] V]` `[Module ℤ_[3] V]` `[IsScalarTower ℤ_[3] ℚ_[3] V]`
`[FiniteDimensional ℚ_[3] V]` `[Fact ℓ.Prime]` `[Module ℚ_[ℓ] V]` `[Module ℤ_[ℓ] V]` `[IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]`
`[FiniteDimensional ℚ_[ℓ] V]` `[W.IsElliptic]` `[Field F]` `[DecidableEq F]` `[WeierstrassCurve.IsElliptic W]`
`[Field R]`.
-/

/- Last layer (namespace `ZeroHeightCurve`, after the marker `-- END ZeroHeightRep`): the remaining hypotheses of
`ZeroHeightTate.exists_ht_ne_zero_of_cmCurve` are discharged.
* the point count at the place of norm 5 (`card_point_cmModel`, by enumeration over `ZMod 5` with `decide`);
* complex multiplication `(x, y) ↦ (-x, ι y)` as an additive map on the points of `y² = x³ - x` (`cmHom`), its matrix on
  the Tate module (`exists_cm_matrix`), and how Frobenius elements act on `ι` (`gal_ι_of_pow`, `frobeniusAt_five_ι`,
  `frob_ι`);
* the existence data (`exists_cm_data`).
Main statement: `ZeroHeightCurve.exists_ht_ne_zero_of_theoremD`. -/
/- Earlier layers. Up to the marker `-- END ZeroHeightCM`: `DerivedFlagsClosed.lean` (repeated) and the statements
`exists_ht_ne_zero_of_galois` and `exists_ht_ne_zero_of_cm_rat`. Between that marker and `-- END ZeroHeightRep`: the
lattice and continuity hypotheses of `exists_ht_ne_zero_of_cm_rat` are derived from the library's `IsNumberFieldGaloisRepresentation`, and
semisimplicity from the relations; then (namespace `ZeroHeightTate`) the hypotheses are specialised to the library's own
Tate representation of an elliptic curve over `ℚ` (`FontaineMazurTheory.Elliptic.IsTateRep`), and to `y² = x³ - x`.
Notes only: not a Lake target. Written by an AI model (Claude), checked with
`lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1). Not by, and not endorsed by, the author of this
library. Apache-2.0, as the library. -/
/- Lines up to `end DerivedFlagNotes` are copied from ShtukaNotes/DerivedFlagsClosed.lean (willmcginnis/gln, shtuka-notes), with one sentence of its header comment updated. -/

/-!
`DerivedFlags.lean` with its two flag hypotheses discharged.

The coefficient flags `W.β R n t` and the quotient flags `W.quot D` (for every additive subgroup `D` of a finite
group) have every step of height zero, because both are chart flags (`Chart.isChart_digits`, and
`IsEquipartitionReading₂.isChart` applied to the coset relation, whose classes are equal-sized). So the comparisons of
`DerivedFlags.lean` hold with no hypothesis on those flags, and for a system whose height is zero everywhere the fibre
and generic forms of `IsLattice`, `Bdd` and `Vec` agree with no flag hypothesis at all.

Still assumed: finite residue groups, here through `Module.Finite` (library instance `Res.finite`). Whether a
`HeightedPlaceSystem` satisfying `In` can have zero height everywhere is not addressed in that
earlier layer; the last section of this file answers it when `RepresentationHasShtuka W` or `W.HasScaling` holds.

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

/-- For a zero-height family of boxes (`hY`) and zero-height quotient flags `W.quot (Res.down R M n t).ker` (`hD`), the `value` clause of `ShtukaOf` (lattice in every fibre) follows from the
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


namespace ZeroHeightThmD
open ShtukaTheory ShtukaTheory.Statement Filter Topology Weights.Statement
open Weights.Field (toQ)
open DerivedFlagNotes

/-- The index on `ℕ` with a non-principal ultrafilter and size function `i + 1`. -/
@[reducible] noncomputable def natIndex : Index where
  carrier := ℕ
  𝒰 := hyperfilter ℕ
  U := fun i => (i : ℝ) + 1
  one_le := fun i => le_add_of_nonneg_left (Nat.cast_nonneg i)
  tendsto := by
    have h : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact h.mono_left (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)

set_option maxHeartbeats 3000000 in
theorem exists_ht_ne_zero_of_exact_depth_pairs [StateTheory] [ElementFunctorNoiseTheory]
    (W : HeightedPlaceSystem) (hD : RepresentationHasShtuka W)
    {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
    [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V] [Nontrivial V]
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V)
    [Module.Finite ℤ_[ℓ] (Spanned ρ)] [Module.Free ℤ_[ℓ] (Spanned ρ)]
    (C θ : ℝ) (hρ : IsNumberFieldGaloisRepresentation ρ) (hss : ρ.IsSemisimpleRepresentation) (hθ : 0 ≤ θ)
    (hst : ∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ))
    (p : ℕ) (hp : GoodPrime ρ p)
    (hH : ∀ (r : ℕ) (A : Set W.Place), W.above p A < 1 / 2 →
      ∃ (ω ω' : W.Place) (F F' : NumberFieldGaloisGroup K),
        ω ∉ A ∧ ω' ∉ A ∧ W.char ω = p ∧ W.char ω' = p ∧ toQ K F = W.frob ω ∧ toQ K F' = W.frob ω' ∧
        matrixOf ρ F - matrixOf ρ F' ∈ mults ℤ_[ℓ] (Spanned ρ) (r + 1) ∧
        matrixOf ρ F - matrixOf ρ F' ∉ mults ℤ_[ℓ] (Spanned ρ) (r + 2)) :
    ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨tr, Z, -, hZ⟩ := hD ℓ K V ρ C θ hρ hss hθ hst
  have S := hZ natIndex (fun _ => 1) (fun _ => one_pos)
  have hℓ : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  have hsz : natIndex.SizeLE (fun _ : natIndex => ((p : ℕ) : ℝ)) 0 := fun b hb =>
    (Real.tendsto_exp_atTop.comp (natIndex.tendsto.const_mul_atTop hb)).eventually_ge_atTop _
  obtain ⟨A, hA, hAS⟩ : ∃ A : natIndex → Set W.Place,
      Tendsto (fun i => W.above p (A i)) natIndex.𝒰 (𝓝 0) ∧
      ∀ ω : natIndex → W.Place, (∀ᶠ i in natIndex.𝒰, ω i ∉ A i) → ∀ F, FrobAt W ρ ω F →
        (W.fibre natIndex ω (fun _ => 1)).Vec (Z ∘ fun _ => 1) (fun i => matrixOf ρ (F i)) (θ * 0) :=
    S.short (fun _ => p) 0 hsz (.of_forall fun _ => hp)
  have hlt : ∀ᶠ i in natIndex.𝒰, W.above p (A i) < 1 / 2 :=
    hA.eventually (gt_mem_nhds (ENNReal.half_pos one_ne_zero))
  obtain ⟨i0, hi0⟩ := hlt.exists
  obtain ⟨ω0, -⟩ := hH 0 (A i0) hi0
  have : Nonempty W.Place := ⟨ω0⟩
  have key : ∀ i : ℕ, ∃ (ω ω' : W.Place) (F F' : NumberFieldGaloisGroup K), W.above p (A i) < 1 / 2 →
      ω ∉ A i ∧ ω' ∉ A i ∧ W.char ω = p ∧ W.char ω' = p ∧ toQ K F = W.frob ω ∧ toQ K F' = W.frob ω' ∧
      matrixOf ρ F - matrixOf ρ F' ∈ mults ℤ_[ℓ] (Spanned ρ) (i + 1) ∧
      matrixOf ρ F - matrixOf ρ F' ∉ mults ℤ_[ℓ] (Spanned ρ) (i + 2) := by
    intro i
    by_cases h : W.above p (A i) < 1 / 2
    · obtain ⟨ω, ω', F, F', h'⟩ := hH i (A i) h
      exact ⟨ω, ω', F, F', fun _ => h'⟩
    · exact ⟨Classical.arbitrary _, Classical.arbitrary _, 1, 1, fun h' => absurd h' h⟩
  choose ω ω' F F' hk using key
  have fa : FrobAt W ρ (I := natIndex) ω F :=
    ⟨⟨0, fun b hb => ((hsz b hb).and hlt).mono fun i h => by
        show |((W.char (ω i) : ℕ) : ℝ)| ≤ _
        rw [(hk i h.2).2.2.1]; exact h.1⟩,
     hlt.mono fun i h => by rw [(hk i h).2.2.1]; exact hp,
     hlt.mono fun i h => (hk i h).2.2.2.2.1⟩
  have fa' : FrobAt W ρ (I := natIndex) ω' F' :=
    ⟨⟨0, fun b hb => ((hsz b hb).and hlt).mono fun i h => by
        show |((W.char (ω' i) : ℕ) : ℝ)| ≤ _
        rw [(hk i h.2).2.2.2.1]; exact h.1⟩,
     hlt.mono fun i h => by rw [(hk i h).2.2.2.1]; exact hp,
     hlt.mono fun i h => (hk i h).2.2.2.2.2.1⟩
  have hY : ∀ i n t, ZeroHeight W ((Z ∘ fun _ : natIndex => (1 : ℝ)) i n t) := fun _ _ _ _ => hne _ _
  have g1 := (vec_fibre_iff_generic_closed W ω (fun _ => 1) (Z ∘ fun _ => 1) _ _ hY).1
    (hAS ω (hlt.mono fun i h => (hk i h).1) F fa)
  have g2 := (vec_fibre_iff_generic_closed W ω' (fun _ => 1) (Z ∘ fun _ => 1) _ _ hY).1
    (hAS ω' (hlt.mono fun i h => (hk i h).2.1) F' fa')
  have d := g1.sub g2
  have lat : (W.generic natIndex).IsLattice (Z ∘ fun _ => 1) := S.low.toIsLattice
  have ps : natIndex.PowSize ℤ_[ℓ] (fun i : ℕ => i + 1) (Real.log ℓ) := by
    refine ⟨.of_forall fun i => ?_, ?_⟩
    · show (0 : ℝ) < (ℓ : ℝ) ^ (i + 1)
      exact pow_pos (by linarith) _
    · have e : (fun i : ℕ => Real.log ((ℓ : ℝ) ^ (i + 1)) / ((i : ℝ) + 1)) = fun _ => Real.log ℓ := by
        funext i
        have : ((i : ℝ) + 1) ≠ 0 := by positivity
        rw [Real.log_pow]; push_cast; field_simp
      show Tendsto (fun i : ℕ => Real.log ((ℓ : ℝ) ^ (i + 1)) / ((i : ℝ) + 1)) _ _
      rw [e]; exact tendsto_const_nhds
  have nul := Fibre.Vec.null_of_mem d lat ps (by rw [mul_zero]; exact Real.log_pos hℓ)
    (hlt.mono fun i h => (hk i h).2.2.2.2.2.2.1)
  have fin := nul (fun i : ℕ => i + 2) ⟨2, .of_forall fun i => by
    show (((i + 2 : ℕ)) : ℝ) ≤ 2 * ((i : ℝ) + 1)
    push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]⟩
  obtain ⟨i, h1, h2⟩ := (fin.and hlt).exists
  exact (hk i h2).2.2.2.2.2.2.2 h1

end ZeroHeightThmD


namespace ZeroHeightThmD
open ShtukaTheory ShtukaTheory.Statement Filter Topology Weights.Statement MeasureTheory
open Weights.Field (toQ)

/-- Haar translation: for `p = 0` or `p` prime (`hp`), if a set `A` of places has `W.above p A < 1 / 2` (`hA`), then for any
open normal subgroup `N` of `GalQ` and any `g` there are two places `ω`, `ω'` outside `A` with `W.char ω = W.char ω' = p`
and `(W.anchor ω * g)⁻¹ * W.anchor ω' ∈ N`. -/
theorem exists_pair_of_small (W : HeightedPlaceSystem) {p : ℕ} (hp : p = 0 ∨ p.Prime) (A : Set W.Place)
    (hA : W.above p A < 1 / 2) (N : Subgroup GalQ) (hNn : N.Normal) (hN : IsOpen (N : Set GalQ)) (g : GalQ) :
    ∃ ω ω' : W.Place, ω ∉ A ∧ ω' ∉ A ∧ W.char ω = p ∧ W.char ω' = p ∧ (W.anchor ω * g)⁻¹ * W.anchor ω' ∈ N := by
  have := W.isProbability_above hp
  have hpr : IsProbabilityMeasure (haar : Measure GalQ) :=
    ⟨by simpa using (W.above_anchor hp).measure_preimage (s := .univ) MeasurableSet.univ.nullMeasurableSet |>.symm⟩
  let T : Set GalQ := ⋃ ω ∈ {ω : W.Place | ω ∉ A ∧ W.char ω = p}, (fun a : GalQ => (W.anchor ω)⁻¹ * a) ⁻¹' (N : Set GalQ)
  have hTo : IsOpen T := isOpen_biUnion fun ω _ => hN.preimage (continuous_const.mul continuous_id)
  have hTm : MeasurableSet T := hTo.measurableSet
  have hc : haar Tᶜ < 1 / 2 := by
    rw [← (W.above_anchor hp).measure_preimage hTm.compl.nullMeasurableSet, W.above_apply]
    refine lt_of_le_of_lt ?_ hA
    rw [W.above_apply]
    refine measure_mono fun ω hω => ?_
    obtain ⟨h1, h2⟩ := hω
    refine ⟨?_, h2⟩
    by_contra hωA
    exact h1 (Set.mem_biUnion (x := ω) ⟨hωA, h2⟩ (by simp [N.one_mem]))
  have hT' : haar ((fun a : GalQ => a * g) ⁻¹' T) = haar T :=
    (measurePreserving_mul_right haar g).measure_preimage hTm.nullMeasurableSet
  have hne : (T ∩ (fun a : GalQ => a * g) ⁻¹' T).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have hsub : (fun a : GalQ => a * g) ⁻¹' T ⊆ Tᶜ := fun a ha haT => by
      have : a ∈ T ∩ (fun a : GalQ => a * g) ⁻¹' T := ⟨haT, ha⟩
      rw [hem] at this; exact this
    have h1 : haar T ≤ haar Tᶜ := hT' ▸ measure_mono hsub
    have h2 : haar T + haar Tᶜ = 1 := by rw [measure_add_measure_compl hTm, measure_univ]
    have h3 : haar T + haar Tᶜ < 1 / 2 + 1 / 2 := ENNReal.add_lt_add (lt_of_le_of_lt h1 hc) hc
    rw [h2, ENNReal.add_halves] at h3
    exact lt_irrefl _ h3
  obtain ⟨a, haT, hagT⟩ := hne
  obtain ⟨ω, hω, hn⟩ := Set.mem_iUnion₂.1 haT
  obtain ⟨ω', hω', hn'⟩ := Set.mem_iUnion₂.1 hagT
  refine ⟨ω, ω', hω.1, hω'.1, hω.2, hω'.2, ?_⟩
  have e : (W.anchor ω * g)⁻¹ * W.anchor ω' =
      (g⁻¹ * ((W.anchor ω)⁻¹ * a) * g⁻¹⁻¹) * ((W.anchor ω')⁻¹ * (a * g))⁻¹ := by group
  rw [e]
  exact N.mul_mem (hNn.conj_mem _ hn _) (N.inv_mem hn')

/-- The measure-and-places hypothesis of `exists_ht_ne_zero_of_exact_depth_pairs` follows, for a prime `p` (`hp`), from two
hypotheses that do not mention places of `W`: every conjugate of the base Frobenius at `p` is `toQ K F` for some `F`
(`hsurj`, a condition on `K`), and for every `r` some `g` and some open normal subgroup `N` of `GalQ` such that lifts of
conjugates by `a` and `a'` with `(a * g)⁻¹ * a' ∈ N` have `ρ`-matrices differing at exact depth `r + 1` (`hG`). -/
theorem exact_depth_pairs_of_galois (W : HeightedPlaceSystem)
    {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
    [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V) (p : ℕ) (hp : p.Prime)
    (hsurj : ∀ a : GalQ, ∃ F : NumberFieldGaloisGroup K, toQ K F = a * (AlgebraicPrime.base p).frob * a⁻¹)
    (hG : ∀ r : ℕ, ∃ (N : Subgroup GalQ) (g : GalQ), N.Normal ∧ IsOpen (N : Set GalQ) ∧
      ∀ (a a' : GalQ), (a * g)⁻¹ * a' ∈ N → ∀ F F' : NumberFieldGaloisGroup K,
        toQ K F = a * (AlgebraicPrime.base p).frob * a⁻¹ → toQ K F' = a' * (AlgebraicPrime.base p).frob * a'⁻¹ →
        matrixOf ρ F - matrixOf ρ F' ∈ mults ℤ_[ℓ] (Spanned ρ) (r + 1) ∧
        matrixOf ρ F - matrixOf ρ F' ∉ mults ℤ_[ℓ] (Spanned ρ) (r + 2)) :
    ∀ (r : ℕ) (A : Set W.Place), W.above p A < 1 / 2 →
      ∃ (ω ω' : W.Place) (F F' : NumberFieldGaloisGroup K),
        ω ∉ A ∧ ω' ∉ A ∧ W.char ω = p ∧ W.char ω' = p ∧ toQ K F = W.frob ω ∧ toQ K F' = W.frob ω' ∧
        matrixOf ρ F - matrixOf ρ F' ∈ mults ℤ_[ℓ] (Spanned ρ) (r + 1) ∧
        matrixOf ρ F - matrixOf ρ F' ∉ mults ℤ_[ℓ] (Spanned ρ) (r + 2) := by
  intro r A hA
  obtain ⟨N, g, hNn, hN, h⟩ := hG r
  obtain ⟨ω, ω', h1, h2, h3, h4, h5⟩ := exists_pair_of_small W (.inr hp) A hA N hNn hN g
  obtain ⟨F, hF⟩ := hsurj (W.anchor ω)
  obtain ⟨F', hF'⟩ := hsurj (W.anchor ω')
  have e : W.frob ω = W.anchor ω * (AlgebraicPrime.base p).frob * (W.anchor ω)⁻¹ := by
    show W.anchor ω * (AlgebraicPrime.base (W.char ω)).frob * (W.anchor ω)⁻¹ = _
    rw [h3]
  have e' : W.frob ω' = W.anchor ω' * (AlgebraicPrime.base p).frob * (W.anchor ω')⁻¹ := by
    show W.anchor ω' * (AlgebraicPrime.base (W.char ω')).frob * (W.anchor ω')⁻¹ = _
    rw [h4]
  exact ⟨ω, ω', F, F', h1, h2, h3, h4, hF.trans e.symm, hF'.trans e'.symm, h _ _ h5 F F' hF hF'⟩

end ZeroHeightThmD

namespace ZeroHeightThmD
open ShtukaTheory ShtukaTheory.Statement Filter Topology Weights.Statement
open Weights.Field (toQ)

/-- A system satisfying Theorem D does not have height zero everywhere, given a representation that meets the
hypotheses of Theorem D, a good prime `p` whose Frobenius conjugates lift along `toQ`, and, for every `r`, a conjugator
that moves `ρ` of Frobenius at exact depth `r + 1`, stably modulo an open normal subgroup. -/
theorem exists_ht_ne_zero_of_galois [StateTheory] [ElementFunctorNoiseTheory]
    (W : HeightedPlaceSystem) (hD : RepresentationHasShtuka W)
    {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
    [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V] [Nontrivial V]
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V)
    [Module.Finite ℤ_[ℓ] (Spanned ρ)] [Module.Free ℤ_[ℓ] (Spanned ρ)]
    (C θ : ℝ) (hρ : IsNumberFieldGaloisRepresentation ρ) (hss : ρ.IsSemisimpleRepresentation) (hθ : 0 ≤ θ)
    (hst : ∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ))
    (p : ℕ) (hp : GoodPrime ρ p)
    (hsurj : ∀ a : GalQ, ∃ F : NumberFieldGaloisGroup K, toQ K F = a * (AlgebraicPrime.base p).frob * a⁻¹)
    (hG : ∀ r : ℕ, ∃ (N : Subgroup GalQ) (g : GalQ), N.Normal ∧ IsOpen (N : Set GalQ) ∧
      ∀ (a a' : GalQ), (a * g)⁻¹ * a' ∈ N → ∀ F F' : NumberFieldGaloisGroup K,
        toQ K F = a * (AlgebraicPrime.base p).frob * a⁻¹ → toQ K F' = a' * (AlgebraicPrime.base p).frob * a'⁻¹ →
        matrixOf ρ F - matrixOf ρ F' ∈ mults ℤ_[ℓ] (Spanned ρ) (r + 1) ∧
        matrixOf ρ F - matrixOf ρ F' ∉ mults ℤ_[ℓ] (Spanned ρ) (r + 2)) :
    ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 :=
  exists_ht_ne_zero_of_exact_depth_pairs W hD ρ C θ hρ hss hθ hst p hp
    (exact_depth_pairs_of_galois W ρ p hp.prime hsurj hG)

end ZeroHeightThmD

#print axioms ZeroHeightThmD.exists_ht_ne_zero_of_exact_depth_pairs
#print axioms ZeroHeightThmD.exists_pair_of_small
#print axioms ZeroHeightThmD.exact_depth_pairs_of_galois
#print axioms ZeroHeightThmD.exists_ht_ne_zero_of_galois

/- From `namespace ZeroHeightHG` on: the exact-depth hypothesis `hG` is derived from the relations. Everything before
is `DerivedFlagsClosed.lean` (repeated) and `exists_ht_ne_zero_of_galois`. -/
namespace ZeroHeightHG
open ShtukaTheory

section Comm
variable {C : Type*} [CommRing C]

theorem comm_base (q qi : C) (h : q ^ 2 + 2 * q + 5 = 0) (e : q * qi = 1) :
    ((-2 - q) * qi) ^ 4 = 1 + 3 * (-8 * (q + 1) * qi ^ 4) := by
  have e4 : q ^ 4 * qi ^ 4 = 1 := by rw [← mul_pow, e, one_pow]
  have hq4 : q ^ 4 = 12 * q + 5 := by linear_combination (q ^ 2 - 2 * q - 1) * h
  have hqb4 : (-2 - q) ^ 4 = -12 * q - 19 := by linear_combination (q ^ 2 + 6 * q + 7) * h
  rw [mul_pow, hqb4]
  linear_combination e4 - qi ^ 4 * hq4

theorem comm_unit (q qi : C) (h : q ^ 2 + 2 * q + 5 = 0) (e : q * qi = 1) :
    (-8 * (q + 1) * qi ^ 4) * ((q + 1) * q ^ 4) = 32 := by
  have e4 : q ^ 4 * qi ^ 4 = 1 := by rw [← mul_pow, e, one_pow]
  linear_combination (-8) * (q + 1) ^ 2 * e4 + (-8) * h

theorem comm_lift (u w : C) (h : u ^ 4 = 1 + 3 * w) (r : ℕ) :
    ∃ s : C, u ^ (4 * 3 ^ r) = 1 + 3 ^ (r + 1) * (w + 3 * s) := by
  induction r with
  | zero => exact ⟨0, by simpa using h⟩
  | succ r ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s + 3 ^ r * (w + 3 * s) ^ 2 + 3 ^ (2 * r) * (w + 3 * s) ^ 3, ?_⟩
    rw [pow_succ 3 r, ← mul_assoc, pow_mul, hs]
    ring

end Comm

section NonComm
variable {A : Type*} [Ring A] [Algebra ℤ_[3] A]

/-- The identities of the commutative section, in a possibly noncommutative algebra, for `q`, `qi` with `q * qi = 1`
(`hq`), `qi * q = 1` (`hq'`) and `q ^ 2 + 2 * q + 5 = 0` (`hquad`), and every `r`. -/
theorem ring_identities (q qi : A) (hq : q * qi = 1) (hq' : qi * q = 1) (hquad : q ^ 2 + 2 * q + 5 = 0) (r : ℕ) :
    (∃ s : A, ((-2 - q) * qi) ^ (4 * 3 ^ r) = 1 + 3 ^ (r + 1) * (-8 * (q + 1) * qi ^ 4 + 3 * s)) ∧
    (-8 * (q + 1) * qi ^ 4) * ((q + 1) * q ^ 4) = 32 := by
  have hc : ({q, qi} : Set A).Pairwise Commute := by
    intro a ha b hb _
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Commute.refl _
    · exact hq.trans hq'.symm
    · exact hq'.trans hq.symm
    · exact Commute.refl _
  let _i : CommRing (Algebra.adjoin ℤ_[3] ({q, qi} : Set A)) := Algebra.adjoinCommRingOfComm ℤ_[3] hc
  let Q : Algebra.adjoin ℤ_[3] ({q, qi} : Set A) := ⟨q, Algebra.subset_adjoin (by simp)⟩
  let Qi : Algebra.adjoin ℤ_[3] ({q, qi} : Set A) := ⟨qi, Algebra.subset_adjoin (by simp)⟩
  have h1 : Q ^ 2 + 2 * Q + 5 = 0 := Subtype.ext hquad
  have h2 : Q * Qi = 1 := Subtype.ext hq
  obtain ⟨s, hs⟩ := comm_lift _ _ (comm_base Q Qi h1 h2) r
  exact ⟨⟨s.1, congrArg Subtype.val hs⟩, congrArg Subtype.val (comm_unit Q Qi h1 h2)⟩

end NonComm

section Depth
variable {A : Type} [Ring A] [Algebra ℤ_[3] A]

/-- The scalar that `mults ℤ_[3]` multiplies by. -/
noncomputable abbrev c3 : ℤ_[3] := ((Adic.L ℤ_[3] : ℕ) : ℤ_[3])

theorem c3_eq : c3 = 3 := by show ((3 : ℕ) : ℤ_[3]) = 3; norm_num

theorem three_pow_mul (k : ℕ) (y : A) : (3 : A) ^ k * y = c3 ^ k • y := by
  rw [c3_eq, Algebra.smul_def, map_pow, map_ofNat]

theorem three_mul' (y : A) : (3 : A) * y = c3 • y := by simpa using three_pow_mul 1 y

theorem mults_mul {k : ℕ} {x : A} (a b : A) (h : x ∈ mults ℤ_[3] A k) : a * x * b ∈ mults ℤ_[3] A k := by
  obtain ⟨y, rfl⟩ := (mem_mults ℤ_[3] A).1 h
  exact (mem_mults ℤ_[3] A).2 ⟨a * y * b, by simp [mul_smul_comm, smul_mul_assoc]⟩

theorem mults_succ_le {k : ℕ} {x : A} (h : x ∈ mults ℤ_[3] A (k + 1)) : x ∈ mults ℤ_[3] A k := by
  obtain ⟨y, rfl⟩ := (mem_mults ℤ_[3] A).1 h
  exact (mem_mults ℤ_[3] A).2 ⟨c3 • y, by rw [smul_smul, ← pow_succ]⟩

theorem reg_pow (hreg : ∀ x : A, c3 • x = 0 → x = 0) (k : ℕ) (x : A) (h : c3 ^ k • x = 0) : x = 0 := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih => exact hreg x (ih (c3 • x) (by rwa [smul_smul, ← pow_succ]))

/-- Exact depth of the difference `al * f * ali - (al * q ^ m * nu) * f * (nui * qi ^ m * ali)` with `m = 4 * 3 ^ r`: it lies
in `mults ℤ_[3] A (r + 1)` and not in `mults ℤ_[3] A (r + 2)`. Only one-sided inverse relations are assumed for `al`, `nu`
and `f`. In the application below, `ali` and `nui` are two-sided inverses of `al` and `nu`, so both terms are conjugates of `f`.
Hypotheses: `c3` acts without torsion on `A` (`hreg`) and `c3 • x ≠ 1` for every `x` (`h3`); the
one-sided inverse relations `hf'`, `hq`, `hq'`, `hal'`, `hnu`; `q ^ 2 + 2 * q + 5 = 0` (`hquad`); `f * q = (-2 - q) * f`
(`hfq`); and `nu - 1 ∈ mults ℤ_[3] A (r + 2)` (`hnu1`). -/
theorem exact_depth_core (hreg : ∀ x : A, c3 • x = 0 → x = 0) (h3 : ∀ x : A, c3 • x ≠ 1)
    (f fi q qi al ali nu nui : A) (hf' : fi * f = 1) (hq : q * qi = 1) (hq' : qi * q = 1)
    (hal' : ali * al = 1) (hnu : nu * nui = 1)
    (hquad : q ^ 2 + 2 * q + 5 = 0) (hfq : f * q = (-2 - q) * f) (r : ℕ)
    (hnu1 : nu - 1 ∈ mults ℤ_[3] A (r + 2)) :
    al * f * ali - (al * q ^ (4 * 3 ^ r) * nu) * f * (nui * qi ^ (4 * 3 ^ r) * ali) ∈ mults ℤ_[3] A (r + 1) ∧
    al * f * ali - (al * q ^ (4 * 3 ^ r) * nu) * f * (nui * qi ^ (4 * 3 ^ r) * ali) ∉ mults ℤ_[3] A (r + 2) := by
  obtain ⟨⟨s, hs⟩, hu⟩ := ring_identities q qi hq hq' hquad r
  generalize 4 * 3 ^ r = m at hs ⊢
  generalize hw0 : -8 * (q + 1) * qi ^ 4 = w0 at hs hu
  have e2 : c3 ^ (r + 1) * c3 = c3 ^ (r + 2) := (pow_succ _ _).symm
  have hqf : f * (-2 - q) = q * f := by rw [mul_sub, hfq]; noncomm_ring
  have hsc : f * (-2 - q) ^ m = q ^ m * f := (show SemiconjBy f (-2 - q) q from hqf).pow_right m
  have hcomm : Commute (-2 - q) qi := ((Commute.ofNat_left 2 qi).neg_left).sub_left (hq.trans hq'.symm)
  have hX : q ^ m * f * qi ^ m = f * ((-2 - q) * qi) ^ m := by
    rw [hcomm.mul_pow, ← mul_assoc, hsc]
  have hXm : f - q ^ m * f * qi ^ m + c3 ^ (r + 1) • (f * w0) ∈ mults ℤ_[3] A (r + 2) := by
    refine (mem_mults ℤ_[3] A).2 ⟨-(f * s), ?_⟩
    have e1 : (3 : A) ^ (r + 1) * (w0 + 3 * s) = c3 ^ (r + 1) • w0 + c3 ^ (r + 2) • s := by
      rw [three_pow_mul, three_mul', smul_add, smul_smul, e2]
    rw [hX, hs, e1]
    simp only [mul_add, mul_one, mul_smul_comm, smul_neg]
    abel
  have hY : q ^ m * nu * f * nui * qi ^ m - q ^ m * f * qi ^ m ∈ mults ℤ_[3] A (r + 2) := by
    have hfnu : f * nu * nui = f := by rw [mul_assoc, hnu, mul_one]
    have e : q ^ m * (1 * (1 * (nu - 1) * f - f * (nu - 1) * 1) * nui) * qi ^ m =
        q ^ m * nu * f * nui * qi ^ m - q ^ m * (f * nu * nui) * qi ^ m := by noncomm_ring
    rw [hfnu] at e
    rw [← e]
    exact mults_mul _ _ (mults_mul _ _ (Submodule.sub_mem _ (mults_mul 1 f hnu1) (mults_mul f 1 hnu1)))
  generalize hD0 : al * f * ali - (al * q ^ m * nu) * f * (nui * qi ^ m * ali) = D
  have hD : D + c3 ^ (r + 1) • (al * (f * w0) * ali) ∈ mults ℤ_[3] A (r + 2) := by
    have eP : c3 ^ (r + 1) • (al * (f * w0) * ali) = al * (c3 ^ (r + 1) • (f * w0)) * ali := by
      simp [mul_smul_comm, smul_mul_assoc]
    have e : D + c3 ^ (r + 1) • (al * (f * w0) * ali) =
        al * (f - q ^ m * f * qi ^ m + c3 ^ (r + 1) • (f * w0)) * ali -
        al * (q ^ m * nu * f * nui * qi ^ m - q ^ m * f * qi ^ m) * ali := by
      rw [eP, ← hD0]
      generalize c3 ^ (r + 1) • (f * w0) = P0
      noncomm_ring
    rw [e]
    exact Submodule.sub_mem _ (mults_mul _ _ hXm) (mults_mul _ _ hY)
  generalize hP0 : al * (f * w0) * ali = P at hD
  refine ⟨?_, fun hmem => ?_⟩
  · have e : D = (D + c3 ^ (r + 1) • P) - c3 ^ (r + 1) • P := by abel
    rw [e]
    exact Submodule.sub_mem _ (mults_succ_le hD) ((mem_mults ℤ_[3] A).2 ⟨_, rfl⟩)
  · have hP : c3 ^ (r + 1) • P ∈ mults ℤ_[3] A (r + 2) := by
      have e : c3 ^ (r + 1) • P = (D + c3 ^ (r + 1) • P) - D := by abel
      rw [e]
      exact Submodule.sub_mem _ hD hmem
    obtain ⟨z, hz⟩ := (mem_mults ℤ_[3] A).1 hP
    have hz' : c3 • z = P := by
      have : c3 ^ (r + 1) • (c3 • z - P) = 0 := by rw [smul_sub, smul_smul, e2, hz, sub_self]
      exact sub_eq_zero.1 (reg_pow hreg _ _ this)
    have hw : w0 = c3 • (fi * (ali * z * al)) := by
      have e : fi * (ali * P * al) = w0 := by
        rw [← hP0]
        calc fi * (ali * (al * (f * w0) * ali) * al) = fi * ((ali * al) * (f * w0) * (ali * al)) := by noncomm_ring
          _ = w0 := by rw [hal', one_mul, mul_one, ← mul_assoc, hf', one_mul]
      rw [← e, ← hz']
      simp [mul_smul_comm, smul_mul_assoc]
    have h32 : (32 : A) = c3 • (fi * (ali * z * al) * ((q + 1) * q ^ 4)) := by
      rw [← hu, hw, smul_mul_assoc]
    refine h3 (11 - fi * (ali * z * al) * ((q + 1) * q ^ 4)) ?_
    rw [smul_sub, ← h32, ← three_mul']
    norm_num

end Depth

section Galois
open ShtukaTheory.Statement Weights.Statement Weights.Field

variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
  [Module ℚ_[3] V] [Module ℤ_[3] V] [IsScalarTower ℤ_[3] ℚ_[3] V]
  (ρ : Representation ℚ_[3] (NumberFieldGaloisGroup K) V)

theorem matrixOf_mul (g h : NumberFieldGaloisGroup K) : matrixOf ρ (g * h) = matrixOf ρ g * matrixOf ρ h :=
  Subtype.ext (map_mul ρ g h)

theorem matrixOf_one : matrixOf ρ (1 : NumberFieldGaloisGroup K) = 1 := Subtype.ext (map_one ρ)

theorem matrixOf_pow (g : NumberFieldGaloisGroup K) (n : ℕ) : matrixOf ρ (g ^ n) = matrixOf ρ g ^ n := by
  induction n with
  | zero => simp [matrixOf_one]
  | succ n ih => rw [pow_succ, pow_succ, matrixOf_mul, ih]

theorem matrixOf_mul_inv (g : NumberFieldGaloisGroup K) : matrixOf ρ g * matrixOf ρ g⁻¹ = 1 := by
  rw [← matrixOf_mul, mul_inv_cancel, matrixOf_one]

theorem matrixOf_inv_mul (g : NumberFieldGaloisGroup K) : matrixOf ρ g⁻¹ * matrixOf ρ g = 1 := by
  rw [← matrixOf_mul, inv_mul_cancel, matrixOf_one]

theorem spanned_reg [Module.Free ℤ_[3] (Spanned ρ)] (x : Spanned ρ) (h : c3 • x = 0) : x = 0 := by
  have hc : c3 ≠ 0 := Nat.cast_ne_zero.2 (show (3 : ℕ) ≠ 0 by norm_num)
  exact (smul_eq_zero.1 h).resolve_left hc

theorem spanned_three [Nontrivial V] [Module.Finite ℤ_[3] (Spanned ρ)] (x : Spanned ρ) : c3 • x ≠ 1 := by
  intro h
  have hle : (⊤ : Submodule ℤ_[3] (Spanned ρ)) ≤ Ideal.span {c3} • ⊤ := by
    intro y _
    have e : y = c3 • (x * y) := by rw [← smul_mul_assoc, h, one_mul]
    rw [e]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  have hj : Ideal.span {c3} ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, PadicInt.maximalIdeal_eq_span_p]
    exact le_rfl
  have hb := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ Module.Finite.fg_top hle hj
  have h1 : (1 : Spanned ρ) ∈ (⊤ : Submodule ℤ_[3] (Spanned ρ)) := trivial
  rw [hb] at h1
  exact one_ne_zero ((Submodule.mem_bot _).1 h1)

/-- The exact-depth hypothesis `hG` of `ZeroHeightThmD.exists_ht_ne_zero_of_galois`, from: `toQ` surjective, a lift
`F0` of the base Frobenius at `p`, an element `G` with `ρ(G)² + 2ρ(G) + 5 = 0` that `ρ(F0)` conjugates to the other
root `-2 - ρ(G)`, and continuity of `ρ` in the form `hcont`: for every `k` an open normal subgroup `N` of `GalQ` such that
every `ν` with `toQ K ν ∈ N` has `matrixOf ρ ν - 1 ∈ mults ℤ_[3] (Spanned ρ) k`. -/
theorem hG_of_relations [Nontrivial V] [Module.Finite ℤ_[3] (Spanned ρ)] [Module.Free ℤ_[3] (Spanned ρ)]
    (p : ℕ) (hsurj : Function.Surjective (toQ K))
    (F0 G : NumberFieldGaloisGroup K) (hF0 : toQ K F0 = (AlgebraicPrime.base p).frob)
    (hquad : matrixOf ρ G ^ 2 + 2 * matrixOf ρ G + 5 = 0)
    (hanti : matrixOf ρ F0 * matrixOf ρ G = (-2 - matrixOf ρ G) * matrixOf ρ F0)
    (hcont : ∀ k : ℕ, ∃ N : Subgroup GalQ, N.Normal ∧ IsOpen (N : Set GalQ) ∧
      ∀ ν : NumberFieldGaloisGroup K, toQ K ν ∈ N → matrixOf ρ ν - 1 ∈ mults ℤ_[3] (Spanned ρ) k) :
    ∀ r : ℕ, ∃ (N : Subgroup GalQ) (g : GalQ), N.Normal ∧ IsOpen (N : Set GalQ) ∧
      ∀ (a a' : GalQ), (a * g)⁻¹ * a' ∈ N → ∀ F F' : NumberFieldGaloisGroup K,
        toQ K F = a * (AlgebraicPrime.base p).frob * a⁻¹ → toQ K F' = a' * (AlgebraicPrime.base p).frob * a'⁻¹ →
        matrixOf ρ F - matrixOf ρ F' ∈ mults ℤ_[3] (Spanned ρ) (r + 1) ∧
        matrixOf ρ F - matrixOf ρ F' ∉ mults ℤ_[3] (Spanned ρ) (r + 2) := by
  intro r
  obtain ⟨N, hNn, hNo, hN⟩ := hcont (r + 2)
  refine ⟨N, toQ K (G ^ (4 * 3 ^ r)), hNn, hNo, fun a a' hmem F F' hF hF' => ?_⟩
  obtain ⟨α, rfl⟩ := hsurj a
  obtain ⟨ν, hν⟩ := hsurj ((toQ K α * toQ K (G ^ (4 * 3 ^ r)))⁻¹ * a')
  have eF : F = α * F0 * α⁻¹ := toQ_injective (by rw [hF, map_mul, map_mul, map_inv, hF0])
  have ea : a' = toQ K (α * G ^ (4 * 3 ^ r) * ν) := by rw [map_mul, map_mul, hν]; group
  have ei : ν⁻¹ * G⁻¹ ^ (4 * 3 ^ r) * α⁻¹ = (α * G ^ (4 * 3 ^ r) * ν)⁻¹ := by rw [inv_pow]; group
  have eF' : F' = (α * G ^ (4 * 3 ^ r) * ν) * F0 * (ν⁻¹ * G⁻¹ ^ (4 * 3 ^ r) * α⁻¹) := toQ_injective (by
    rw [hF', ei, map_mul, map_mul, map_inv, ← ea, hF0])
  rw [eF, eF']
  simp only [matrixOf_mul, matrixOf_pow]
  exact exact_depth_core (spanned_reg ρ) (spanned_three ρ) _ _ _ _ _ _ _ _ (matrixOf_inv_mul ρ F0)
    (matrixOf_mul_inv ρ G) (matrixOf_inv_mul ρ G) (matrixOf_inv_mul ρ α) (matrixOf_mul_inv ρ ν) hquad hanti r
    (hN ν (by rw [hν]; exact hmem))

/-- The two relations used by `hG_of_relations`, from an endomorphism `J` with `J² = -1` (`hJ`) that anticommutes with
`ρ(F0)` (`hFJ`), when `ρ(G) = -1 + 2J` (`hH`). -/
theorem relations_of_J (J : Module.End ℚ_[3] V) (F0 G : NumberFieldGaloisGroup K) (hJ : J * J = -1)
    (hFJ : ρ F0 * J = -(J * ρ F0)) (hH : ρ G = -1 + 2 * J) :
    matrixOf ρ G ^ 2 + 2 * matrixOf ρ G + 5 = 0 ∧
    matrixOf ρ F0 * matrixOf ρ G = (-2 - matrixOf ρ G) * matrixOf ρ F0 := by
  constructor
  · refine Subtype.ext ?_
    show ρ G ^ 2 + 2 * ρ G + 5 = 0
    rw [hH]
    have e : (-1 + 2 * J) ^ 2 + 2 * (-1 + 2 * J) + 5 = 4 * (J * J) + 4 := by
      noncomm_ring
      norm_num
      rw [show (5 : Module.End ℚ_[3] V) = 1 + 4 by norm_num]
      abel
    rw [e, hJ]
    norm_num
  · refine Subtype.ext ?_
    show ρ F0 * ρ G = (-2 - ρ G) * ρ F0
    rw [hH]
    have e1 : ρ F0 * (-1 + 2 * J) = -ρ F0 + 2 * (ρ F0 * J) := by noncomm_ring
    rw [e1, hFJ]
    noncomm_ring

end Galois

end ZeroHeightHG

namespace ZeroHeightHG

section TwoDim
variable {V : Type} [AddCommGroup V] [Module ℚ_[3] V] [FiniteDimensional ℚ_[3] V]

theorem padic_three_sq_ne_neg_one (x : ℚ_[3]) : x * x ≠ -1 := by
  intro h
  have hn : ‖x‖ = 1 := by
    have : ‖x‖ * ‖x‖ = 1 := by rw [← norm_mul, h, norm_neg, norm_one]
    nlinarith [norm_nonneg x]
  let z : ℤ_[3] := ⟨x, hn.le⟩
  have hz : z * z = -1 := Subtype.ext h
  have := congrArg (PadicInt.toZMod (p := 3)) hz
  rw [map_mul, map_neg, map_one] at this
  revert this
  generalize PadicInt.toZMod z = y
  revert y
  decide

theorem eq_zero_of_commute_of_apply_eq_zero (hV : Module.finrank ℚ_[3] V = 2) (J Z : Module.End ℚ_[3] V)
    (hJ : J * J = -1) (hZ : Z * J = J * Z) (v : V) (hv : v ≠ 0) (hZv : Z v = 0) : Z = 0 := by
  have hJJ : ∀ w, J (J w) = -w := fun w => by
    have := congrArg (fun T : Module.End ℚ_[3] V => T w) hJ
    simpa using this
  have li : LinearIndependent ℚ_[3] ![v, J v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp at hst
      exact ⟨hst.resolve_right hv, rfl⟩
    · exfalso
      have e0 : t • J v = -(s • v) := eq_neg_of_add_eq_zero_right hst
      have e1 : J v = (-(s / t)) • v := by
        calc J v = t⁻¹ • (t • J v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = (-(s / t)) • v := by rw [e0, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
      have e2 : -v = ((-(s / t)) * (-(s / t))) • v := by
        rw [← hJJ v, e1, map_smul, e1, smul_smul]
      have e3 : ((-(s / t)) * (-(s / t)) + 1) • v = 0 := by rw [add_smul, one_smul, ← e2, neg_add_cancel]
      rcases smul_eq_zero.1 e3 with h | h
      · exact padic_three_sq_ne_neg_one _ (eq_neg_of_add_eq_zero_left h)
      · exact hv h
  have hs : Submodule.span ℚ_[3] (Set.range ![v, J v]) = ⊤ :=
    li.span_eq_top_of_card_eq_finrank' (by simp [hV])
  refine LinearMap.ext_on_range hs fun i => ?_
  have e : Z (J v) = J (Z v) := congrArg (fun T : Module.End ℚ_[3] V => T v) hZ
  fin_cases i
  · simpa using hZv
  · simp [e, hZv]

theorem eq_of_quadratic (hV : Module.finrank ℚ_[3] V = 2) (J H : Module.End ℚ_[3] V)
    (hJ : J * J = -1) (hHJ : H * J = J * H) (hquad : H ^ 2 + 2 * H + 5 = 0) :
    H = -1 + 2 * J ∨ H = -1 - 2 * J := by
  have hE : (H + 1) * (H + 1) = -4 := by
    have e : (H + 1) * (H + 1) = (H ^ 2 + 2 * H + 5) - 4 := by
      noncomm_ring
      norm_num
    rw [e, hquad, zero_sub]
  have hXY : (H + 1 - 2 * J) * (H + 1 + 2 * J) = 0 := by
    have e : (H + 1 - 2 * J) * (H + 1 + 2 * J) = (H + 1) * (H + 1) + 2 * (H * J - J * H) - 4 * (J * J) := by
      noncomm_ring
    rw [e, hE, hHJ, hJ]
    noncomm_ring
    norm_num
  by_cases hY : H + 1 + 2 * J = 0
  · right
    rw [← sub_eq_zero, ← hY]
    noncomm_ring
  · left
    obtain ⟨v, hv⟩ : ∃ v, (H + 1 + 2 * J) v ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hY (LinearMap.ext hne)
    have hc : (H + 1 - 2 * J) * J = J * (H + 1 - 2 * J) := by
      have e : (H + 1 - 2 * J) * J = H * J + J - 2 * (J * J) := by noncomm_ring
      rw [e, hHJ]
      noncomm_ring
    have hX : H + 1 - 2 * J = 0 := eq_zero_of_commute_of_apply_eq_zero hV J _ hJ hc _ hv
      (congrArg (fun T : Module.End ℚ_[3] V => T v) hXY)
    rw [← sub_eq_zero, ← hX]
    noncomm_ring

end TwoDim
end ZeroHeightHG

/- Combination: the zero-height statement for systems satisfying Theorem D, with the exact-depth hypothesis `hG`
of `ZeroHeightThmD.exists_ht_ne_zero_of_galois` derived above. -/
namespace ZeroHeightHG
open ShtukaTheory ShtukaTheory.Statement Filter Topology Weights.Statement
open Weights.Field (toQ)

/-- A system satisfying Theorem D does not have height zero everywhere, given a 3-adic representation meeting the
hypotheses of Theorem D with `Spanned ρ` finite free, `toQ K` surjective, a good prime `p` with a lift `F0` of its base
Frobenius, an element `G` with `ρ(G)² + 2ρ(G) + 5 = 0` such that `ρ(F0) ρ(G) = (-2 - ρ(G)) ρ(F0)`, and the
continuity hypothesis `hcont` in the form stated in `hG_of_relations`. -/
theorem exists_ht_ne_zero_of_conjugate_root [StateTheory] [ElementFunctorNoiseTheory]
    (W : HeightedPlaceSystem) (hD : RepresentationHasShtuka W)
    {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
    [Module ℚ_[3] V] [Module ℤ_[3] V] [IsScalarTower ℤ_[3] ℚ_[3] V] [FiniteDimensional ℚ_[3] V] [Nontrivial V]
    (ρ : Representation ℚ_[3] (NumberFieldGaloisGroup K) V)
    [Module.Finite ℤ_[3] (Spanned ρ)] [Module.Free ℤ_[3] (Spanned ρ)]
    (C θ : ℝ) (hρ : IsNumberFieldGaloisRepresentation ρ) (hss : ρ.IsSemisimpleRepresentation) (hθ : 0 ≤ θ)
    (hst : ∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ))
    (p : ℕ) (hp : GoodPrime ρ p) (hsurj : Function.Surjective (toQ K))
    (F0 G : NumberFieldGaloisGroup K) (hF0 : toQ K F0 = (AlgebraicPrime.base p).frob)
    (hquad : matrixOf ρ G ^ 2 + 2 * matrixOf ρ G + 5 = 0)
    (hanti : matrixOf ρ F0 * matrixOf ρ G = (-2 - matrixOf ρ G) * matrixOf ρ F0)
    (hcont : ∀ k : ℕ, ∃ N : Subgroup GalQ, N.Normal ∧ IsOpen (N : Set GalQ) ∧
      ∀ ν : NumberFieldGaloisGroup K, toQ K ν ∈ N → matrixOf ρ ν - 1 ∈ mults ℤ_[3] (Spanned ρ) k) :
    ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 :=
  ZeroHeightThmD.exists_ht_ne_zero_of_galois W hD ρ C θ hρ hss hθ hst p hp
    (fun a => by
      obtain ⟨α, rfl⟩ := hsurj a
      exact ⟨α * F0 * α⁻¹, by rw [map_mul, map_mul, map_inv, hF0]⟩)
    (hG_of_relations ρ p hsurj F0 G hF0 hquad hanti hcont)

/-- The same with the relations in the form of issue #238: a two-dimensional space, an endomorphism `J` with
`J² = -1`, `ρ(F0) J = -J ρ(F0)`, `ρ(G) J = J ρ(G)` and `ρ(G)² + 2ρ(G) + 5 = 0`. -/
theorem exists_ht_ne_zero_of_cm [StateTheory] [ElementFunctorNoiseTheory]
    (W : HeightedPlaceSystem) (hD : RepresentationHasShtuka W)
    {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
    [Module ℚ_[3] V] [Module ℤ_[3] V] [IsScalarTower ℤ_[3] ℚ_[3] V] [FiniteDimensional ℚ_[3] V] [Nontrivial V]
    (ρ : Representation ℚ_[3] (NumberFieldGaloisGroup K) V)
    [Module.Finite ℤ_[3] (Spanned ρ)] [Module.Free ℤ_[3] (Spanned ρ)]
    (C θ : ℝ) (hρ : IsNumberFieldGaloisRepresentation ρ) (hss : ρ.IsSemisimpleRepresentation) (hθ : 0 ≤ θ)
    (hst : ∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ))
    (p : ℕ) (hp : GoodPrime ρ p) (hsurj : Function.Surjective (toQ K))
    (hV : Module.finrank ℚ_[3] V = 2)
    (F0 G : NumberFieldGaloisGroup K) (hF0 : toQ K F0 = (AlgebraicPrime.base p).frob)
    (J : Module.End ℚ_[3] V) (hJ : J * J = -1) (hFJ : ρ F0 * J = -(J * ρ F0)) (hGJ : ρ G * J = J * ρ G)
    (hquad : ρ G ^ 2 + 2 * ρ G + 5 = 0)
    (hcont : ∀ k : ℕ, ∃ N : Subgroup GalQ, N.Normal ∧ IsOpen (N : Set GalQ) ∧
      ∀ ν : NumberFieldGaloisGroup K, toQ K ν ∈ N → matrixOf ρ ν - 1 ∈ mults ℤ_[3] (Spanned ρ) k) :
    ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 := by
  rcases eq_of_quadratic hV J (ρ G) hJ hGJ hquad with h | h
  · obtain ⟨h1, h2⟩ := relations_of_J ρ J F0 G hJ hFJ h
    exact exists_ht_ne_zero_of_conjugate_root W hD ρ C θ hρ hss hθ hst p hp hsurj F0 G hF0 h1 h2 hcont
  · obtain ⟨h1, h2⟩ := relations_of_J ρ (-J) F0 G (by rw [neg_mul_neg, hJ]) (by rw [mul_neg, hFJ, neg_mul])
      (by rw [h]; noncomm_ring)
    exact exists_ht_ne_zero_of_conjugate_root W hD ρ C θ hρ hss hθ hst p hp hsurj F0 G hF0 h1 h2 hcont

/-- Over `ℚ` every element of the absolute Galois group of `ℚ` lifts along `toQ`. -/
theorem toQ_surjective_rat : Function.Surjective (toQ ℚ) := fun τ =>
  MonoidHom.mem_range.1 (Weights.Field.mem_range_toQ.2 fun x => by
    rw [eq_ratCast (Weights.Field.embed ℚ) x, map_ratCast])

/-- `exists_ht_ne_zero_of_cm` for a representation of the Galois group of `ℚ`, where the lifting hypothesis holds. -/
theorem exists_ht_ne_zero_of_cm_rat [StateTheory] [ElementFunctorNoiseTheory]
    (W : HeightedPlaceSystem) (hD : RepresentationHasShtuka W)
    {V : Type} [AddCommGroup V]
    [Module ℚ_[3] V] [Module ℤ_[3] V] [IsScalarTower ℤ_[3] ℚ_[3] V] [FiniteDimensional ℚ_[3] V] [Nontrivial V]
    (ρ : Representation ℚ_[3] (NumberFieldGaloisGroup ℚ) V)
    [Module.Finite ℤ_[3] (Spanned ρ)] [Module.Free ℤ_[3] (Spanned ρ)]
    (C θ : ℝ) (hρ : IsNumberFieldGaloisRepresentation ρ) (hss : ρ.IsSemisimpleRepresentation) (hθ : 0 ≤ θ)
    (hst : ∀ᶠ u : Place ℚ in cofinite, ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ))
    (p : ℕ) (hp : GoodPrime ρ p)
    (hV : Module.finrank ℚ_[3] V = 2)
    (F0 G : NumberFieldGaloisGroup ℚ) (hF0 : toQ ℚ F0 = (AlgebraicPrime.base p).frob)
    (J : Module.End ℚ_[3] V) (hJ : J * J = -1) (hFJ : ρ F0 * J = -(J * ρ F0)) (hGJ : ρ G * J = J * ρ G)
    (hquad : ρ G ^ 2 + 2 * ρ G + 5 = 0)
    (hcont : ∀ k : ℕ, ∃ N : Subgroup GalQ, N.Normal ∧ IsOpen (N : Set GalQ) ∧
      ∀ ν : NumberFieldGaloisGroup ℚ, toQ ℚ ν ∈ N → matrixOf ρ ν - 1 ∈ mults ℤ_[3] (Spanned ρ) k) :
    ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 :=
  exists_ht_ne_zero_of_cm W hD ρ C θ hρ hss hθ hst p hp toQ_surjective_rat hV F0 G hF0 J hJ hFJ hGJ hquad hcont

end ZeroHeightHG

#print axioms ZeroHeightHG.ring_identities
#print axioms ZeroHeightHG.exact_depth_core
#print axioms ZeroHeightHG.hG_of_relations
#print axioms ZeroHeightHG.eq_of_quadratic
#print axioms ZeroHeightHG.exists_ht_ne_zero_of_conjugate_root
#print axioms ZeroHeightHG.exists_ht_ne_zero_of_cm
#print axioms ZeroHeightHG.exists_ht_ne_zero_of_cm_rat
-- END ZeroHeightCM

set_option linter.unusedSectionVars false
noncomputable section
namespace ZeroHeightRep
open ShtukaTheory ShtukaTheory.Statement Weights.Statement Filter Topology
open Weights.Field (toQ)

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
  [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
  (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V)

section Basis
variable {n : ℕ} (b : Module.Basis (Fin n) ℚ_[ℓ] V)

/-- The endomorphism `v ↦ (c-th coordinate of v) • b a`. -/
def elem (a c : Fin n) : Module.End ℚ_[ℓ] V := (b.coord c).smulRight (b a)

theorem end_eq_sum (f : Module.End ℚ_[ℓ] V) : f = ∑ a, ∑ c, b.coord a (f (b c)) • elem b a c := by
  refine b.ext fun c' => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, elem, LinearMap.smulRight_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  simp only [ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact (b.sum_repr _).symm


/-- The lattice generators: `ℓ^(-m)` times the elementary endomorphisms. -/
def gen (m : ℕ) (ac : Fin n × Fin n) : Module.End ℚ_[ℓ] V := ((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • elem b ac.1 ac.2

theorem exists_bound (hc : IsContinuous ρ) :
    ∃ m : ℕ, ∀ (σ : NumberFieldGaloisGroup K) (a c : Fin n), ‖b.coord a (ρ σ (b c))‖ ≤ (ℓ : ℝ) ^ m := by
  have h1 : ∀ ac : Fin n × Fin n, ∃ C : ℝ, ∀ σ : NumberFieldGaloisGroup K, ‖b.coord ac.1 (ρ σ (b ac.2))‖ ≤ C := by
    intro ac
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hc (b ac.2) (b.coord ac.1)).continuousOn
    exact ⟨C, fun σ => hC σ trivial⟩
  choose C hC using h1
  have hℓ : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (∑ ac, C ac) hℓ
  refine ⟨m, fun σ a c => ?_⟩
  have hnn : ∀ ac ∈ Finset.univ, 0 ≤ C ac := fun ac _ => (norm_nonneg _).trans (hC ac 1)
  exact ((hC (a, c) σ).trans (Finset.single_le_sum hnn (Finset.mem_univ (a, c)))).trans hm.le

theorem rho_mem_span (m : ℕ) (hm : ∀ (σ : NumberFieldGaloisGroup K) (a c : Fin n), ‖b.coord a (ρ σ (b c))‖ ≤ (ℓ : ℝ) ^ m)
    (σ : NumberFieldGaloisGroup K) : ρ σ ∈ Submodule.span ℤ_[ℓ] (Set.range (gen (ℓ := ℓ) b m)) := by
  rw [end_eq_sum b (ρ σ)]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun c _ => ?_
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  have hn : ‖(ℓ : ℚ_[ℓ]) ^ m * b.coord a (ρ σ (b c))‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    exact (mul_le_mul_of_nonneg_left (hm σ a c) (by positivity)).trans (by rw [inv_mul_cancel₀ (by positivity)])
  have hℓ0 : ((ℓ : ℚ_[ℓ]) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero)
  obtain ⟨y, hy⟩ : ∃ y : ℤ_[ℓ], (y : ℚ_[ℓ]) = (ℓ : ℚ_[ℓ]) ^ m * b.coord a (ρ σ (b c)) := ⟨⟨_, hn⟩, rfl⟩
  have e : b.coord a (ρ σ (b c)) • elem b a c = y • gen (ℓ := ℓ) b m (a, c) := by
    rw [← IsScalarTower.algebraMap_smul ℚ_[ℓ] y]
    show _ = (y : ℚ_[ℓ]) • (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • elem b a c)
    rw [hy, smul_smul, mul_right_comm, mul_inv_cancel₀ hℓ0, one_mul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, c), rfl⟩)

theorem spanned_le (m : ℕ) (hm : ∀ (σ : NumberFieldGaloisGroup K) (a c : Fin n), ‖b.coord a (ρ σ (b c))‖ ≤ (ℓ : ℝ) ^ m) :
    Subalgebra.toSubmodule (Spanned ρ) ≤ Submodule.span ℤ_[ℓ] (Set.range (gen (ℓ := ℓ) b m)) := by
  rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq, Submodule.span_le]
  rintro f ⟨σ, rfl⟩
  exact rho_mem_span ρ b m hm σ

end Basis

/-- A continuous representation of the Galois group on a finite-dimensional `ℚ_ℓ`-space: the `ℤ_ℓ`-algebra spanned by
its image is a finitely generated `ℤ_ℓ`-module. -/
theorem spanned_finite (hc : IsContinuous ρ) : Module.Finite ℤ_[ℓ] (Spanned ρ) := by
  obtain ⟨m, hm⟩ := exists_bound ρ (Module.finBasis ℚ_[ℓ] V) hc
  have h1 : IsNoetherian ℤ_[ℓ] (Submodule.span ℤ_[ℓ] (Set.range (gen (ℓ := ℓ) (Module.finBasis ℚ_[ℓ] V) m))) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range _))
  have h2 : IsNoetherian ℤ_[ℓ] (Subalgebra.toSubmodule (Spanned ρ)) := isNoetherian_of_le (spanned_le ρ _ m hm)
  exact (inferInstance : Module.Finite ℤ_[ℓ] (Subalgebra.toSubmodule (Spanned ρ)))

theorem spanned_torsionFree : Module.IsTorsionFree ℤ_[ℓ] (Spanned ρ) where
  isSMulRegular r hr := by
    intro x y h
    have hr0 : (r : ℚ_[ℓ]) ≠ 0 := by
      intro h0
      exact hr.ne_zero (Subtype.ext h0)
    have h' : (r : ℚ_[ℓ]) • (x : Module.End ℚ_[ℓ] V) = (r : ℚ_[ℓ]) • (y : Module.End ℚ_[ℓ] V) := by
      have := congrArg Subtype.val h
      simpa [← IsScalarTower.algebraMap_smul ℚ_[ℓ] r] using this
    exact Subtype.ext (smul_right_injective _ hr0 h')

theorem spanned_free (hc : IsContinuous ρ) : Module.Free ℤ_[ℓ] (Spanned ρ) :=
  have := spanned_finite ρ hc
  have := spanned_torsionFree ρ
  Module.free_of_finite_type_torsion_free'


theorem continuous_functional (hc : IsContinuous ρ) (lam : Module.End ℚ_[ℓ] V →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    Continuous fun σ : NumberFieldGaloisGroup K => lam (ρ σ) := by
  have e : ∀ σ, lam (ρ σ) = ∑ a, ∑ c, (Module.finBasis ℚ_[ℓ] V).coord a (ρ σ ((Module.finBasis ℚ_[ℓ] V) c)) *
      lam (elem (Module.finBasis ℚ_[ℓ] V) a c) := by
    intro σ
    conv_lhs => rw [end_eq_sum (Module.finBasis ℚ_[ℓ] V) (ρ σ)]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [e]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ =>
    (hc ((Module.finBasis ℚ_[ℓ] V) c) ((Module.finBasis ℚ_[ℓ] V).coord a)).mul continuous_const

/-- Continuity of `ρ` (`hc`) in the form used by `hG_of_relations`: for every `k` there is an open normal subgroup `N` of
`GalQ` such that every `ν` in the Galois group of `K` with `toQ K ν ∈ N` has `matrixOf ρ ν - 1 ∈ mults ℤ_[ℓ] (Spanned ρ) k`. -/
theorem exists_open_normal [Module.Finite ℤ_[ℓ] (Spanned ρ)] [Module.Free ℤ_[ℓ] (Spanned ρ)]
    (hc : IsContinuous ρ) (k : ℕ) :
    ∃ N : Subgroup GalQ, N.Normal ∧ IsOpen (N : Set GalQ) ∧
      ∀ ν : NumberFieldGaloisGroup K, toQ K ν ∈ N → matrixOf ρ ν - 1 ∈ mults ℤ_[ℓ] (Spanned ρ) k := by
  classical
  set β := Module.Free.chooseBasis ℤ_[ℓ] (Spanned ρ) with hβ
  have hli : LinearIndependent ℚ_[ℓ] (fun i => ((β i : Spanned ρ) : Module.End ℚ_[ℓ] V)) := by
    rw [← LinearIndependent.iff_fractionRing ℤ_[ℓ] ℚ_[ℓ]]
    exact β.linearIndependent.map' (Subalgebra.toSubmodule (Spanned ρ)).subtype (Submodule.ker_subtype _)
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination ℚ_[ℓ] (fun i => ((β i : Spanned ρ) : Module.End ℚ_[ℓ] V)))
    (LinearMap.ker_eq_bot'.2 fun g hg => funext (Fintype.linearIndependent_iff.1 hli g
      (by rwa [Fintype.linearCombination_apply] at hg)))
  have hcoord : ∀ (x : Spanned ρ) i, h (x : Module.End ℚ_[ℓ] V) i = ((β.repr x i : ℤ_[ℓ]) : ℚ_[ℓ]) := by
    intro x i
    have e : (x : Module.End ℚ_[ℓ] V) = Fintype.linearCombination ℚ_[ℓ]
        (fun i => ((β i : Spanned ρ) : Module.End ℚ_[ℓ] V)) (fun i => ((β.repr x i : ℤ_[ℓ]) : ℚ_[ℓ])) := by
      rw [Fintype.linearCombination_apply]
      conv_lhs => rw [← β.sum_repr x]
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (IsScalarTower.algebraMap_smul ℚ_[ℓ] (β.repr x i) ((β i : Spanned ρ) : Module.End ℚ_[ℓ] V)).symm
    rw [e]
    exact congrFun (LinearMap.congr_fun hh _) i
  let U : Set (NumberFieldGaloisGroup K) := {ν | ∀ i, ‖h (ρ ν - 1) i‖ ≤ (ℓ : ℝ) ^ (-(k : ℤ))}
  have hU : IsOpen U := by
    have : U = ⋂ i, {ν | ‖h (ρ ν - 1) i‖ < (ℓ : ℝ) ^ (-(k : ℤ) + 1)} := by
      ext ν
      simp only [U, Set.mem_ofPred_eq, Set.mem_iInter, Padic.norm_le_pow_iff_norm_lt_pow_add_one]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
    have c1 := continuous_functional ρ hc ((LinearMap.proj i : (_ → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]).comp h)
    have e : ∀ ν : NumberFieldGaloisGroup K, h (ρ ν - 1) i = h (ρ ν) i - h 1 i := fun ν => by rw [map_sub]; rfl
    simp only [e]
    exact (c1.sub continuous_const).norm
  have h1 : (1 : NumberFieldGaloisGroup K) ∈ U := by
    intro i
    rw [map_one, sub_self, map_zero]
    simp only [Pi.zero_apply, norm_zero]
    positivity
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((Weights.Field.isOpenEmbedding_toQ (K := K)).isOpenMap U hU) ⟨1, h1, map_one _⟩
  refine ⟨H.toOpenSubgroup.toSubgroup, inferInstance, H.isOpen', fun ν hν => ?_⟩
  obtain ⟨ν', hν', e⟩ := hH hν
  obtain rfl := Weights.Field.toQ_injective e
  have hd : ∀ i, ∃ d : ℤ_[ℓ], d * (ℓ : ℤ_[ℓ]) ^ k = β.repr (matrixOf ρ ν' - 1) i := by
    intro i
    have hn : ‖β.repr (matrixOf ρ ν' - 1) i‖ ≤ (ℓ : ℝ) ^ (-(k : ℤ)) := by
      rw [PadicInt.norm_def, ← hcoord]
      exact hν' i
    exact Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).1 hn)
  choose d hd using hd
  refine (mem_mults _ _).2 ⟨∑ i, d i • β i, ?_⟩
  show (ℓ : ℤ_[ℓ]) ^ k • _ = _
  conv_rhs => rw [← β.sum_repr (matrixOf ρ ν' - 1)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← hd i, mul_comm]

end ZeroHeightRep
#print axioms ZeroHeightRep.spanned_finite
#print axioms ZeroHeightRep.spanned_free
#print axioms ZeroHeightRep.exists_open_normal


noncomputable section
namespace ZeroHeightRep
open ShtukaTheory ShtukaTheory.Statement Weights.Statement Filter Topology
open Weights.Field (toQ)

section Semisimple
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module ℚ_[3] V] [FiniteDimensional ℚ_[3] V]

/-- In dimension two over `ℚ_3`, a nonzero vector and its image under a `J` with `J² = -1` span the space. -/
theorem span_pair_eq_top (hV : Module.finrank ℚ_[3] V = 2) (J : Module.End ℚ_[3] V) (hJ : J * J = -1) (v : V)
    (hv : v ≠ 0) : Submodule.span ℚ_[3] (Set.range ![v, J v]) = ⊤ := by
  have hJJ : ∀ w, J (J w) = -w := fun w => by
    have := congrArg (fun T : Module.End ℚ_[3] V => T w) hJ
    simpa using this
  have li : LinearIndependent ℚ_[3] ![v, J v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp at hst
      exact ⟨hst.resolve_right hv, rfl⟩
    · exfalso
      have e0 : t • J v = -(s • v) := eq_neg_of_add_eq_zero_right hst
      have e1 : J v = (-(s / t)) • v := by
        calc J v = t⁻¹ • (t • J v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = (-(s / t)) • v := by rw [e0, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
      have e2 : -v = ((-(s / t)) * (-(s / t))) • v := by
        rw [← hJJ v, e1, map_smul, e1, smul_smul]
      have e3 : ((-(s / t)) * (-(s / t)) + 1) • v = 0 := by rw [add_smul, one_smul, ← e2, neg_add_cancel]
      rcases smul_eq_zero.1 e3 with h | h
      · exact ZeroHeightHG.padic_three_sq_ne_neg_one _ (eq_neg_of_add_eq_zero_left h)
      · exact hv h
  exact li.span_eq_top_of_card_eq_finrank' (by simp [hV])

/-- For `V` of dimension two over `ℚ_3` (`hV`), a `J` with `J * J = -1` (`hJ`) and a `G` with `ρ G * J = J * ρ G` (`hGJ`) and
`ρ G ^ 2 + 2 * ρ G + 5 = 0` (`hquad`): `ρ` is semisimple. Proof idea: a nonzero invariant subspace contains some `w ≠ 0`,
then `ρ(G) w`, then `J w`, and `w, J w` span. -/
theorem semisimple_of_relations (ρ : Representation ℚ_[3] (NumberFieldGaloisGroup K) V)
    (hV : Module.finrank ℚ_[3] V = 2) (G : NumberFieldGaloisGroup K)
    (J : Module.End ℚ_[3] V) (hJ : J * J = -1) (hGJ : ρ G * J = J * ρ G) (hquad : ρ G ^ 2 + 2 * ρ G + 5 = 0) :
    ρ.IsSemisimpleRepresentation := by
  refine ⟨fun a => ?_⟩
  by_cases h0 : ∀ w ∈ a.toSubmodule, w = 0
  · have : a = ⊥ := Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).2 h0)
    exact ⟨⊤, this ▸ isCompl_bot_top⟩
  · push Not at h0
    obtain ⟨w, hw, hw0⟩ := h0
    have hG : ρ G w ∈ a.toSubmodule := a.apply_mem_toSubmodule G hw
    have hJw : J w ∈ a.toSubmodule := by
      rcases ZeroHeightHG.eq_of_quadratic hV J (ρ G) hJ hGJ hquad with h | h
      · have e : J w = (2 : ℚ_[3])⁻¹ • (ρ G w + w) := by
          rw [h]
          simp only [LinearMap.add_apply, LinearMap.neg_apply, Module.End.one_apply, Module.End.mul_apply,
            neg_add_cancel_comm]
          rw [show (2 : Module.End ℚ_[3] V) (J w) = (2 : ℚ_[3]) • J w by
            rw [show (2 : Module.End ℚ_[3] V) = (2 : ℚ_[3]) • (1 : Module.End ℚ_[3] V) by
              rw [two_smul, one_add_one_eq_two]]; rfl]
          rw [smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]
        rw [e]
        exact a.toSubmodule.smul_mem _ (a.toSubmodule.add_mem hG hw)
      · have e : J w = (-(2 : ℚ_[3])⁻¹) • (ρ G w + w) := by
          rw [h]
          simp only [LinearMap.sub_apply, LinearMap.neg_apply, Module.End.one_apply, Module.End.mul_apply]
          rw [show (2 : Module.End ℚ_[3] V) (J w) = (2 : ℚ_[3]) • J w by
            rw [show (2 : Module.End ℚ_[3] V) = (2 : ℚ_[3]) • (1 : Module.End ℚ_[3] V) by
              rw [two_smul, one_add_one_eq_two]]; rfl]
          rw [show -w - (2 : ℚ_[3]) • J w + w = -((2 : ℚ_[3]) • J w) by abel, smul_neg, smul_smul, neg_mul,
            inv_mul_cancel₀ (two_ne_zero), neg_smul, one_smul, neg_neg]
        rw [e]
        exact a.toSubmodule.smul_mem _ (a.toSubmodule.add_mem hG hw)
    have htop : a.toSubmodule = ⊤ := by
      rw [eq_top_iff, ← span_pair_eq_top hV J hJ w hw0, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hw
      · exact hJw
    have : a = ⊤ := Subrepresentation.toSubmodule_injective htop
    exact ⟨⊥, this ▸ isCompl_top_bot⟩

end Semisimple

/-- `ZeroHeightHG.exists_ht_ne_zero_of_cm` with the lattice hypotheses (`Spanned ρ` finite and free), the continuity
hypothesis `hcont`, semisimplicity and `Nontrivial V` all derived. What is left: Theorem D for `W` (`hD`, under
`[StateTheory] [ElementFunctorNoiseTheory]`); a Galois representation `ρ` in the library's sense (`hρ`) on a `V` of
dimension two (`hV`); the small-trace bound (`hst`) with `0 ≤ θ` (`hθ`); a good prime `p` (`hp`) with a lift `F0` of
the base Frobenius (`hF0`); surjectivity of `toQ K` (`hsurj`); and the four relations (`hJ`, `hFJ`, `hGJ`, `hquad`). -/
theorem exists_ht_ne_zero_of_cm_min [StateTheory] [ElementFunctorNoiseTheory]
    (W : HeightedPlaceSystem) (hD : RepresentationHasShtuka W)
    {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
    [Module ℚ_[3] V] [Module ℤ_[3] V] [IsScalarTower ℤ_[3] ℚ_[3] V] [FiniteDimensional ℚ_[3] V]
    (ρ : Representation ℚ_[3] (NumberFieldGaloisGroup K) V)
    (C θ : ℝ) (hρ : IsNumberFieldGaloisRepresentation ρ) (hθ : 0 ≤ θ)
    (hst : ∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ))
    (p : ℕ) (hp : GoodPrime ρ p) (hsurj : Function.Surjective (toQ K))
    (hV : Module.finrank ℚ_[3] V = 2)
    (F0 G : NumberFieldGaloisGroup K) (hF0 : toQ K F0 = (AlgebraicPrime.base p).frob)
    (J : Module.End ℚ_[3] V) (hJ : J * J = -1) (hFJ : ρ F0 * J = -(J * ρ F0)) (hGJ : ρ G * J = J * ρ G)
    (hquad : ρ G ^ 2 + 2 * ρ G + 5 = 0) :
    ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV]; norm_num)
  haveI := spanned_finite ρ hρ.continuous
  haveI := spanned_free ρ hρ.continuous
  exact ZeroHeightHG.exists_ht_ne_zero_of_cm W hD ρ C θ hρ (semisimple_of_relations ρ hV G J hJ hGJ hquad) hθ hst p hp
    hsurj hV F0 G hF0 J hJ hFJ hGJ hquad (exists_open_normal ρ hρ.continuous)

/-- Everything an outside construction has to supply, for representations of the Galois group of `ℚ`. -/
structure CMData where
  V : Type
  [addCommGroup : AddCommGroup V]
  [moduleQ : Module ℚ_[3] V]
  [moduleZ : Module ℤ_[3] V]
  [tower : IsScalarTower ℤ_[3] ℚ_[3] V]
  [finite : FiniteDimensional ℚ_[3] V]
  ρ : Representation ℚ_[3] (NumberFieldGaloisGroup ℚ) V
  galois : IsNumberFieldGaloisRepresentation ρ
  C : ℝ
  θ : ℝ
  θ_nonneg : 0 ≤ θ
  smallTrace : ∀ᶠ u : Place ℚ in cofinite, ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ)
  p : ℕ
  good : GoodPrime ρ p
  dim : Module.finrank ℚ_[3] V = 2
  F0 : NumberFieldGaloisGroup ℚ
  G : NumberFieldGaloisGroup ℚ
  frob : toQ ℚ F0 = (AlgebraicPrime.base p).frob
  J : Module.End ℚ_[3] V
  sq : J * J = -1
  anti : ρ F0 * J = -(J * ρ F0)
  comm : ρ G * J = J * ρ G
  quad : ρ G ^ 2 + 2 * ρ G + 5 = 0

attribute [instance] CMData.addCommGroup CMData.moduleQ CMData.moduleZ CMData.tower CMData.finite

/-- A system satisfying Theorem D has an element of nonzero height as soon as one `CMData` exists. -/
theorem exists_ht_ne_zero_of_cmData [StateTheory] [ElementFunctorNoiseTheory]
    (W : HeightedPlaceSystem) (hD : RepresentationHasShtuka W) (d : CMData) :
    ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 :=
  exists_ht_ne_zero_of_cm_min W hD d.ρ d.C d.θ d.galois d.θ_nonneg d.smallTrace d.p d.good
    ZeroHeightHG.toQ_surjective_rat d.dim d.F0 d.G d.frob d.J d.sq d.anti d.comm d.quad

/-- The same, read the other way: Theorem D with height zero everywhere rules out every `CMData`. -/
theorem isEmpty_cmData_of_ht_zero [StateTheory] [ElementFunctorNoiseTheory]
    (W : HeightedPlaceSystem) (hD : RepresentationHasShtuka W) (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) :
    IsEmpty CMData :=
  ⟨fun d => by
    obtain ⟨Ω, X, hX⟩ := exists_ht_ne_zero_of_cmData W hD d
    exact hX (h0 Ω X)⟩

end ZeroHeightRep

#print axioms ZeroHeightRep.semisimple_of_relations
#print axioms ZeroHeightRep.exists_ht_ne_zero_of_cm_min
#print axioms ZeroHeightRep.exists_ht_ne_zero_of_cmData
#print axioms ZeroHeightRep.isEmpty_cmData_of_ht_zero

set_option linter.unusedSectionVars false
noncomputable section
namespace ZeroHeightTate
open ShtukaTheory ShtukaTheory.Statement Weights.Statement Filter Topology NumberField
open FontaineMazurTheory.Elliptic
open Weights.Field (toQ)

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]

/-- Integer matrices to endomorphisms of `ℚ_ℓ²`. -/
def toEnd : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] →+* Module.End ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]) :=
  (Matrix.toLinAlgEquiv' (R := ℚ_[ℓ]) (n := Fin 2)).toRingEquiv.toRingHom.comp
    (RingHom.mapMatrix (PadicInt.Coe.ringHom (p := ℓ)))

/-- The rational representation attached to an integral two-dimensional one. -/
def tateRep (ρ₀ : NumberFieldGaloisGroup K →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) :
    Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin 2 → ℚ_[ℓ]) :=
  (toEnd (ℓ := ℓ)).toMonoidHom.comp ρ₀

theorem tateRep_apply (ρ₀ : NumberFieldGaloisGroup K →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) (σ : NumberFieldGaloisGroup K) :
    tateRep ρ₀ σ = toEnd (ρ₀ σ) := rfl

theorem toEnd_apply (M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) (v : Fin 2 → ℚ_[ℓ]) :
    toEnd M v = (M.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])).mulVec v := rfl

theorem trace_toEnd (M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) :
    LinearMap.trace ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]) (toEnd M) = ((M.trace : ℤ_[ℓ]) : ℚ_[ℓ]) := by
  show LinearMap.trace ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]) (Matrix.toLin' (M.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))) = _
  rw [LinearMap.trace_eq_matrix_trace ℚ_[ℓ] (Pi.basisFun ℚ_[ℓ] (Fin 2)), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']
  simp [Matrix.trace, Fin.sum_univ_two]
  rfl

/-- Two distinct primes `a ≠ b` cannot both lie in the ideal `u.asIdeal` of a place `u` of `K`. -/
theorem natCast_notMem (u : Place K) {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (ne : a ≠ b)
    (hau : (a : 𝓞 K) ∈ u.asIdeal) : (b : 𝓞 K) ∉ u.asIdeal := by
  intro hbu
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes ha hb).2 ne)
  have e' : (x : 𝓞 K) * a + y * b = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) e
  exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (e' ▸ u.asIdeal.add_mem (u.asIdeal.mul_mem_left _ hau) (u.asIdeal.mul_mem_left _ hbu)))

variable {W : WeierstrassCurve K} [W.IsElliptic] {ρ₀ : NumberFieldGaloisGroup K →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]}

theorem isMaximal_of_liesOver (u : Place K) (P : Ideal (𝓞 (AlgebraicClosure K))) [hP : P.IsPrime]
    [hl : P.LiesOver u.asIdeal] : P.IsMaximal :=
  have := u.isMaximal
  Ideal.IsMaximal.of_liesOver_isMaximal P u.asIdeal

theorem unramified_of_isGood (h : IsTateRep W ρ₀) (u : Place K) (good : IsGood W u) (away : (ℓ : 𝓞 K) ∉ u.asIdeal)
    (σ : NumberFieldGaloisGroup K) (hσ : IsInertiaAt u σ) : tateRep ρ₀ σ = 1 := by
  obtain ⟨P, hP, hl, hx⟩ := hσ
  have := isMaximal_of_liesOver u P
  rw [tateRep_apply, (h.of_isGood good away P).1 σ hx, map_one]

theorem frobenius_of_isGood (h : IsTateRep W ρ₀) (u : Place K) (good : IsGood W u) (away : (ℓ : 𝓞 K) ∉ u.asIdeal)
    (σ : NumberFieldGaloisGroup K) (hσ : IsFrobeniusAt u σ) :
    (ρ₀ σ).trace = traceAt W u ∧ (ρ₀ σ).det = Ideal.absNorm u.asIdeal := by
  obtain ⟨P, hP, hl, hx⟩ := hσ
  have := isMaximal_of_liesOver u P
  exact (h.of_isGood good away P).2 σ hx

theorem eventually_away : ∀ᶠ u : Place K in cofinite, (ℓ : 𝓞 K) ∉ u.asIdeal := by
  simpa using Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 K)}) (by simpa using NeZero.ne ℓ)

theorem isGaloisRep_tateRep [CharZero K] (h : IsTateRep W ρ₀) : IsNumberFieldGaloisRepresentation (tateRep ρ₀) where
  continuous := fun v l => by
    have c : Continuous fun σ : NumberFieldGaloisGroup K => ((ρ₀ σ).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])).mulVec v :=
      (h.continuous.matrix_map continuous_subtype_val).matrix_mulVec continuous_const
    exact (LinearMap.continuous_of_finiteDimensional l).comp c
  unramified := by
    filter_upwards [eventually_isGood W, eventually_away (ℓ := ℓ) (K := K)] with u good away σ hσ
    exact unramified_of_isGood h u good away σ hσ

theorem smallTrace_tateRep (h : IsTateRep W ρ₀) : ∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ →
    SmallTrace (tateRep ρ₀ σ) (2 * (ResidueFieldSize u : ℝ) ^ ((1 : ℝ) / 2)) := by
  filter_upwards [eventually_isGood W, eventually_away (ℓ := ℓ) (K := K)] with u good away σ hσ
  refine ⟨traceAt W u, ?_, ?_⟩
  · rw [tateRep_apply, trace_toEnd, (frobenius_of_isGood h u good away σ hσ).1]
    simp
  · have le : ((traceAt W u : ℤ) : ℝ) ^ 2 ≤ 4 * (Ideal.absNorm u.asIdeal : ℝ) := by exact_mod_cast traceAt_sq_le W u
    have h1 := Real.abs_le_sqrt le
    rw [show (4 : ℝ) * (Ideal.absNorm u.asIdeal : ℝ) = 2 ^ 2 * (Ideal.absNorm u.asIdeal : ℝ) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow] at h1
    exact h1

theorem quad_tateRep (h : IsTateRep W ρ₀) (u : Place K) (good : IsGood W u) (away : (ℓ : 𝓞 K) ∉ u.asIdeal)
    (hN : Ideal.absNorm u.asIdeal = 5) (htr : traceAt W u = -2) (G : NumberFieldGaloisGroup K)
    (hG : IsFrobeniusAt u G) : tateRep ρ₀ G ^ 2 + 2 * tateRep ρ₀ G + 5 = 0 := by
  obtain ⟨t, d⟩ := frobenius_of_isGood h u good away G hG
  rw [htr] at t
  rw [hN] at d
  have ch := Matrix.aeval_self_charpoly (ρ₀ G)
  rw [Matrix.charpoly_fin_two, t, d] at ch
  have m : ρ₀ G ^ 2 + (2 : ℤ_[ℓ]) • ρ₀ G + (5 : ℤ_[ℓ]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) = 0 := by
    simpa [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg] using ch
  rw [Algebra.smul_def, Algebra.smul_def, map_ofNat, map_ofNat, mul_one] at m
  have := congrArg (toEnd (ℓ := ℓ)) m
  rw [map_add, map_add, map_mul, map_pow, map_ofNat, map_ofNat, map_zero] at this
  exact this

theorem goodPrime_tateRep {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {ρ₀ : NumberFieldGaloisGroup ℚ →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (h : IsTateRep E ρ₀) (p : ℕ) (hp : p.Prime)
    (h3 : 3 < p) (ne : p ≠ ℓ) (good : ∀ u : Place ℚ, (p : 𝓞 ℚ) ∈ u.asIdeal → IsGood E u) :
    GoodPrime (tateRep ρ₀) p where
  prime := hp
  large := h3
  field := by rw [Rat.numberField_discr]; exact_mod_cast hp.not_dvd_one
  rep u σ hu hσ := unramified_of_isGood h u (good u hu) (natCast_notMem u hp Fact.out ne hu) σ hσ

/-- For any `ρ₀` with the library's `IsTateRep E ρ₀`, `E` an elliptic curve over `ℚ`, at `ℓ = 3` (one exists:
`FontaineMazurTheory.Elliptic.exists_isTateRep`), Theorem D for `W` gives an element of nonzero height provided:
`E` is good at every place containing a prime `p > 3` (`goodp`) and at a place `u` of norm `5` with Frobenius trace `-2`; `F0` lifts the base Frobenius
at `p`; `G` is a Frobenius at `u`; and some `J` with `J² = -1` commutes with `ρ(G)` and anticommutes with `ρ(F0)`.
Continuity, ramification, the small-trace bound (Hasse), semisimplicity, the lattice and the quadratic relation are all
proved here from library theorems. -/
theorem exists_ht_ne_zero_of_isTateRep [StateTheory] [ElementFunctorNoiseTheory]
    (W : HeightedPlaceSystem) (hD : RepresentationHasShtuka W)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (ρ₀ : NumberFieldGaloisGroup ℚ →* Matrix (Fin 2) (Fin 2) ℤ_[3])
    (h : IsTateRep E ρ₀)
    (p : ℕ) (hp : p.Prime) (h3 : 3 < p) (goodp : ∀ u : Place ℚ, (p : 𝓞 ℚ) ∈ u.asIdeal → IsGood E u)
    (u : Place ℚ) (goodu : IsGood E u) (hN : Ideal.absNorm u.asIdeal = 5) (htr : traceAt E u = -2)
    (F0 G : NumberFieldGaloisGroup ℚ) (hF0 : toQ ℚ F0 = (AlgebraicPrime.base p).frob) (hG : IsFrobeniusAt u G)
    (J : Module.End ℚ_[3] (Fin 2 → ℚ_[3])) (hJ : J * J = -1)
    (hFJ : tateRep ρ₀ F0 * J = -(J * tateRep ρ₀ F0)) (hGJ : tateRep ρ₀ G * J = J * tateRep ρ₀ G) :
    ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 := by
  have away : ((3 : ℕ) : 𝓞 ℚ) ∉ u.asIdeal := by
    have h5 : ((5 : ℕ) : 𝓞 ℚ) ∈ u.asIdeal := by rw [← hN]; exact Ideal.absNorm_mem _
    exact natCast_notMem u (by norm_num) (by norm_num) (by norm_num) h5
  exact ZeroHeightRep.exists_ht_ne_zero_of_cm_min W hD (tateRep ρ₀) 2 (1 / 2) (isGaloisRep_tateRep h) (by norm_num)
    (smallTrace_tateRep h) p (goodPrime_tateRep h p hp h3 (by omega) goodp) ZeroHeightHG.toQ_surjective_rat (by simp)
    F0 G hF0 J hJ hFJ hGJ (quad_tateRep h u goodu away hN htr G hG)

/-- `y² = x³ - x` over the integers of `ℚ`. -/
def cmModel : WeierstrassCurve (𝓞 ℚ) := ⟨0, 0, 0, -1, 0⟩

/-- `y² = x³ - x` over `ℚ`. -/
def cmCurve : WeierstrassCurve ℚ := cmModel.baseChange ℚ

theorem cmModel_Δ : cmModel.Δ = 64 := by
  simp [cmModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance : cmCurve.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.2 ?_⟩
  rw [cmCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, cmModel_Δ]
  simp

theorem Δ_notMem (u : Place ℚ) {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hu : (q : 𝓞 ℚ) ∈ u.asIdeal) :
    cmModel.Δ ∉ u.asIdeal := by
  rw [cmModel_Δ]
  intro h
  have h6 : ((2 : ℕ) : 𝓞 ℚ) ^ 6 ∈ u.asIdeal := by
    have e : ((2 : ℕ) : 𝓞 ℚ) ^ 6 = 64 := by norm_num
    rw [e]; exact h
  exact natCast_notMem u Nat.prime_two hq (Ne.symm h2) (u.isPrime.mem_of_pow_mem 6 h6) hu

theorem isGood_cmCurve (u : Place ℚ) {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hu : (q : 𝓞 ℚ) ∈ u.asIdeal) :
    IsGood cmCurve u := (isGood_of_notMem (Δ_notMem u hq h2 hu)).1

theorem traceAt_cmCurve (u : Place ℚ) (hN : Ideal.absNorm u.asIdeal = 5)
    (hcard : Nat.card (cmModel.map (Ideal.Quotient.mk u.asIdeal)).toAffine.Point = 8) : traceAt cmCurve u = -2 := by
  have h5 : ((5 : ℕ) : 𝓞 ℚ) ∈ u.asIdeal := by rw [← hN]; exact Ideal.absNorm_mem _
  have := (isGood_of_notMem (Δ_notMem u (by norm_num : (5 : ℕ).Prime) (by norm_num) h5)).2
  rw [hN, hcard] at this
  rw [cmCurve, this]; norm_num

/-- The same for `y² = x³ - x` over `ℚ`: good reduction away from `2` is proved, and the Frobenius trace at the place of
norm `5` is reduced to the reduction having `8` points (counting the point at infinity). What remains assumed: `ρ₀` is a
Tate representation of the curve at `3` (the library proves one exists), a prime `p > 3`, the point count, a lift
`F0` of the base Frobenius at `p`, a Frobenius `G` at the place of norm `5`, and a `J` with `J² = -1` commuting with
`ρ(G)` and anticommuting with `ρ(F0)`. -/
theorem exists_ht_ne_zero_of_cmCurve [StateTheory] [ElementFunctorNoiseTheory]
    (W : HeightedPlaceSystem) (hD : RepresentationHasShtuka W)
    (ρ₀ : NumberFieldGaloisGroup ℚ →* Matrix (Fin 2) (Fin 2) ℤ_[3]) (h : IsTateRep cmCurve ρ₀)
    (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (u : Place ℚ) (hN : Ideal.absNorm u.asIdeal = 5)
    (hcard : Nat.card (cmModel.map (Ideal.Quotient.mk u.asIdeal)).toAffine.Point = 8)
    (F0 G : NumberFieldGaloisGroup ℚ) (hF0 : toQ ℚ F0 = (AlgebraicPrime.base p).frob) (hG : IsFrobeniusAt u G)
    (J : Module.End ℚ_[3] (Fin 2 → ℚ_[3])) (hJ : J * J = -1)
    (hFJ : tateRep ρ₀ F0 * J = -(J * tateRep ρ₀ F0)) (hGJ : tateRep ρ₀ G * J = J * tateRep ρ₀ G) :
    ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 :=
  have h5 : ((5 : ℕ) : 𝓞 ℚ) ∈ u.asIdeal := by rw [← hN]; exact Ideal.absNorm_mem _
  exists_ht_ne_zero_of_isTateRep W hD cmCurve ρ₀ h p hp h3 (fun u' hu' => isGood_cmCurve u' hp (by omega) hu')
    u (isGood_cmCurve u (by norm_num) (by norm_num) h5) hN (traceAt_cmCurve u hN hcard) F0 G hF0 hG J hJ hFJ hGJ

end ZeroHeightTate
#print axioms ZeroHeightTate.isGaloisRep_tateRep
#print axioms ZeroHeightTate.smallTrace_tateRep
#print axioms ZeroHeightTate.quad_tateRep
#print axioms ZeroHeightTate.goodPrime_tateRep
#print axioms ZeroHeightTate.exists_ht_ne_zero_of_isTateRep
#print axioms ZeroHeightTate.isGood_cmCurve
#print axioms ZeroHeightTate.traceAt_cmCurve
#print axioms ZeroHeightTate.exists_ht_ne_zero_of_cmCurve
-- END ZeroHeightRep

set_option linter.unusedSectionVars false
noncomputable section
namespace ZeroHeightCurve
open WeierstrassCurve ZeroHeightTate

section Generic
variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F} [WeierstrassCurve.IsElliptic W]
  (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (h6 : W.a₆ = 0) (ι : F) (hι : ι * ι = -1)
include h1 h2 h3 h6 hι

theorem cm_nonsingular {x y : F} (h : W.Nonsingular x y) : W.Nonsingular (-x) (ι * y) := by
  rw [← Affine.equation_iff_nonsingular] at h ⊢
  rw [Affine.equation_iff] at h ⊢
  rw [h1, h2, h3, h6] at h ⊢
  linear_combination (ι * ι) * h + (hι) * (x ^ 3 + W.a₄ * x)

/-- `(x, y) ↦ (-x, ι y)` on the points of `y² = x³ + a₄ x`, for `ι² = -1`. -/
def cmFun : W.Point → W.Point
  | .zero => .zero
  | .some x y h => .some (-x) (ι * y) (cm_nonsingular h1 h2 h3 h6 ι hι h)

theorem cmFun_zero : cmFun h1 h2 h3 h6 ι hι (0 : W.Point) = 0 := rfl

theorem cmFun_some {x y : F} (h : W.Nonsingular x y) :
    cmFun h1 h2 h3 h6 ι hι (.some x y h) = .some (-x) (ι * y) (cm_nonsingular h1 h2 h3 h6 ι hι h) := rfl

theorem ι_ne_zero : ι ≠ 0 := by
  rintro rfl
  simp at hι

theorem cmFun_add (P Q : W.Point) :
    cmFun h1 h2 h3 h6 ι hι (P + Q) = cmFun h1 h2 h3 h6 ι hι P + cmFun h1 h2 h3 h6 ι hι Q := by
  have hι0 := ι_ne_zero h1 h2 h3 h6 ι hι
  rcases P with _ | ⟨x₁, y₁, n₁⟩
  · change cmFun h1 h2 h3 h6 ι hι (0 + Q) = 0 + _
    rw [zero_add, zero_add]
  rcases Q with _ | ⟨x₂, y₂, n₂⟩
  · change cmFun h1 h2 h3 h6 ι hι (_ + 0) = _ + 0
    rw [add_zero, add_zero]
  rw [cmFun_some, cmFun_some]
  have negY_eq : ∀ a b : F, W.negY a b = -b := fun a b => by simp [Affine.negY, h1, h3]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, Affine.Point.add_of_Y_eq (by rw [hxy.1])
      (by rw [negY_eq, hxy.2, negY_eq]; ring)]
    rfl
  · have hxy' : ¬(-x₁ = -x₂ ∧ ι * y₁ = W.negY (-x₂) (ι * y₂)) := by
      rintro ⟨a, b⟩
      refine hxy ⟨neg_injective a, ?_⟩
      rw [negY_eq] at b ⊢
      exact mul_left_cancel₀ hι0 (by rw [b]; ring)
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy', cmFun_some]
    have slope_eq : W.slope (-x₁) (-x₂) (ι * y₁) (ι * y₂) = -ι * W.slope x₁ x₂ y₁ y₂ := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ W.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
        have hy' : ι * y₁ ≠ W.negY (-x₂) (ι * y₂) := fun hy' => hxy' ⟨by rw [hx], hy'⟩
        rw [Affine.slope_of_Y_ne hx hy, Affine.slope_of_Y_ne (by rw [hx]) hy', negY_eq, negY_eq, h1, h2]
        subst hx
        have e : y₁ = y₂ := by
          have e1 := (Affine.equation_iff _ _).1 n₁.1
          have e2 := (Affine.equation_iff _ _).1 n₂.1
          rw [h1, h2, h3, h6] at e1 e2
          have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination e1 - e2
          rcases mul_eq_zero.1 this with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (by rw [negY_eq]; linear_combination h) hy
        subst e
        have y0 : y₁ ≠ 0 := by
          intro y0
          exact hy (by rw [negY_eq, y0, neg_zero])
        have y2 : y₁ - -y₁ ≠ 0 := by
          intro h
          have : (2 : F) * y₁ = 0 := by linear_combination h
          rcases mul_eq_zero.1 this with h | h
          · have e1 := (Affine.equation_iff _ _).1 n₁.1
            rw [h1, h2, h3, h6] at e1
            -- characteristic two: excluded by ellipticity
            have hΔ := (WeierstrassCurve.IsElliptic.isUnit (W := W)).ne_zero
            apply hΔ
            simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
              WeierstrassCurve.b₈, h1, h2, h3, h6]
            linear_combination (-32 * W.a₄ ^ 3) * h
          · exact y0 h
        have y2' : ι * y₁ - -(ι * y₁) ≠ 0 := by
          intro h
          exact y2 (mul_left_cancel₀ hι0 (by linear_combination h))
        field_simp
        linear_combination ((3 * x₁ ^ 2 + W.a₄) * 2⁻¹) * hι
      · have hx' : -x₁ ≠ -x₂ := fun h => hx (neg_injective h)
        rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx']
        have d : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
        have d' : -x₁ - -x₂ ≠ 0 := sub_ne_zero.2 hx'
        field_simp
        ring
    refine (Affine.Point.some.injEq ..).mpr ⟨?_, ?_⟩
    · rw [slope_eq]
      simp only [Affine.addX, h1, h2]
      linear_combination (-(W.slope x₁ x₂ y₁ y₂) ^ 2) * hι
    · rw [slope_eq]
      simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, h1, h2, h3]
      linear_combination (-(W.slope x₁ x₂ y₁ y₂ ^ 3 * ι)) * hι

/-- The map as an additive homomorphism. -/
def cmHom : W.Point →+ W.Point where
  toFun := cmFun h1 h2 h3 h6 ι hι
  map_zero' := rfl
  map_add' := cmFun_add h1 h2 h3 h6 ι hι

theorem cmHom_apply (P : W.Point) : cmHom h1 h2 h3 h6 ι hι P = cmFun h1 h2 h3 h6 ι hι P := rfl

theorem cmHom_cmHom (P : W.Point) : cmHom h1 h2 h3 h6 ι hι (cmHom h1 h2 h3 h6 ι hι P) = -P := by
  rcases P with _ | ⟨x, y, n⟩
  · rfl
  · rw [cmHom_apply, cmHom_apply, cmFun_some, cmFun_some, Affine.Point.neg_some]
    refine (Affine.Point.some.injEq ..).mpr ⟨neg_neg x, ?_⟩
    simp only [Affine.negY, h1, h3]
    linear_combination y * hι

end Generic

section Curve
open FontaineMazurTheory.Elliptic Map NumberField Matrix
open scoped Classical

local notation "Qbar" => AlgebraicClosure ℚ


theorem bc_a₁ : (cmCurve.baseChange Qbar).toAffine.a₁ = 0 := by simp [cmCurve, cmModel, WeierstrassCurve.baseChange]
theorem bc_a₂ : (cmCurve.baseChange Qbar).toAffine.a₂ = 0 := by simp [cmCurve, cmModel, WeierstrassCurve.baseChange]
theorem bc_a₃ : (cmCurve.baseChange Qbar).toAffine.a₃ = 0 := by simp [cmCurve, cmModel, WeierstrassCurve.baseChange]
theorem bc_a₆ : (cmCurve.baseChange Qbar).toAffine.a₆ = 0 := by simp [cmCurve, cmModel, WeierstrassCurve.baseChange]

variable (ι : Qbar) (hι : ι * ι = -1)

/-- Complex multiplication by `ι`, for `ι * ι = -1` (`hι`), on the points of `y² = x³ - x` over the algebraic closure. -/
def cmPt : Pt cmCurve Qbar →+ Pt cmCurve Qbar := cmHom bc_a₁ bc_a₂ bc_a₃ bc_a₆ ι hι

theorem cmPt_cmPt (P : Pt cmCurve Qbar) : cmPt ι hι (cmPt ι hι P) = -P := cmHom_cmHom _ _ _ _ ι hι P

theorem ptMap_cmPt_of_fix (σ : Gal(Qbar/ℚ)) (h : σ ι = ι) (P : Pt cmCurve Qbar) :
    ptMap cmCurve (σ : Qbar →ₐ[ℚ] Qbar) (cmPt ι hι P) = cmPt ι hι (ptMap cmCurve (σ : Qbar →ₐ[ℚ] Qbar) P) := by
  rcases P with _ | ⟨x, y, n⟩
  · exact (map_zero _).trans (map_zero _).symm
  · simp only [cmPt, cmHom_apply, cmFun_some, ptMap]
    rw [Affine.Point.map_some, Affine.Point.map_some, cmFun_some]
    refine (Affine.Point.some.injEq ..).mpr ⟨map_neg _ _, ?_⟩
    rw [map_mul]
    exact congrArg (· * _) h

theorem ptMap_cmPt_of_neg (σ : Gal(Qbar/ℚ)) (h : σ ι = -ι) (P : Pt cmCurve Qbar) :
    ptMap cmCurve (σ : Qbar →ₐ[ℚ] Qbar) (cmPt ι hι P) = -cmPt ι hι (ptMap cmCurve (σ : Qbar →ₐ[ℚ] Qbar) P) := by
  rcases P with _ | ⟨x, y, n⟩
  · change ptMap cmCurve (σ : Qbar →ₐ[ℚ] Qbar) (cmPt ι hι 0) = -cmPt ι hι (ptMap cmCurve (σ : Qbar →ₐ[ℚ] Qbar) 0)
    rw [map_zero, map_zero, map_zero, neg_zero]
  · simp only [cmPt, cmHom_apply, cmFun_some, ptMap]
    rw [Affine.Point.map_some, Affine.Point.map_some, cmFun_some, Affine.Point.neg_some]
    refine (Affine.Point.some.injEq ..).mpr ⟨map_neg _ _, ?_⟩
    rw [map_mul]
    simp only [Affine.negY, bc_a₁, bc_a₃]
    have : (σ : Qbar →ₐ[ℚ] Qbar) ι = -ι := h
    rw [this]; ring

variable {ℓ : ℕ} [Fact ℓ.Prime] {ρ₀ : Gal(Qbar/ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]}

include hι in
/-- Given `ι : Qbar` with `ι * ι = -1` (`hι`) and `IsTateRep cmCurve ρ₀` (`h`), there is an integral matrix `A` (from complex multiplication on the Tate module of
`y² = x³ - x`) with `A * A = -1` such that `ρ₀ σ` commutes with `A` for every `σ` fixing `ι` and anticommutes with `A` for
every `σ` sending `ι` to `-ι`. -/
theorem exists_cm_matrix (h : IsTateRep cmCurve ρ₀) : ∃ A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ], A * A = -1 ∧
    ∀ σ : Gal(Qbar/ℚ), (σ ι = ι → ρ₀ σ * A = A * ρ₀ σ) ∧ (σ ι = -ι → ρ₀ σ * A = -(A * ρ₀ σ)) := by
  obtain ⟨b, hb, acts⟩ := h
  obtain ⟨A, hA⟩ := hb.exists_matrix (card_torsion_pow ℓ cmCurve) (cmPt ι hι)
  refine ⟨A, hb.matrix_ext fun n v => ?_, fun σ => ⟨fun hσ => hb.matrix_ext fun n v => ?_,
    fun hσ => hb.matrix_ext fun n v => ?_⟩⟩
  · rw [← Matrix.mulVec_mulVec, ← hA, ← hA, cmPt_cmPt, Matrix.neg_mulVec, Matrix.one_mulVec, map_neg]
  · rw [← Matrix.mulVec_mulVec, ← acts, ← hA, ptMap_cmPt_of_fix ι hι σ hσ, acts, hA, Matrix.mulVec_mulVec]
  · rw [← Matrix.mulVec_mulVec, ← acts, ← hA, ptMap_cmPt_of_neg ι hι σ hσ, acts, hA, Matrix.mulVec_mulVec,
      Matrix.neg_mulVec, map_neg]

end Curve
section Count
open NumberField Weights.Statement

/-- Solutions of `y² = x³ - x` over `ZMod 5`. -/
theorem card_solutions_five :
    (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => p.2 ^ 2 = p.1 ^ 3 - p.1).card = 7 := by decide

theorem card_solutions_seven :
    (Finset.univ.filter fun p : ZMod 7 × ZMod 7 => p.2 ^ 2 = p.1 ^ 3 - p.1).card = 7 := by decide

section
variable {R : Type} [Field R] (W : WeierstrassCurve R) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
  (h4 : W.a₄ = -1) (h6 : W.a₆ = 0) (hΔ : W.Δ ≠ 0)
include h1 h2 h3 h4 h6 hΔ

/-- For a Weierstrass curve `W` over a field `R` with `q` elements, `q` prime, with `a₁ = a₂ = a₃ = a₆ = 0` and
`a₄ = -1` (so `y² = x³ - x`) and with `W.Δ ≠ 0` (`hΔ`): the number of points is one more than the number of solutions
over `ZMod q`. -/
theorem card_point_of_card {q : ℕ} [hqf : Fact q.Prime] (hR : Nat.card R = q) :
    Nat.card W.toAffine.Point = Nat.card {p : ZMod q × ZMod q // p.2 ^ 2 = p.1 ^ 3 - p.1} + 1 := by
  classical
  have hq := hqf.out
  have : Finite R := Nat.finite_of_card_ne_zero (hR ▸ hq.ne_zero)
  have := Fintype.ofFinite R
  let e : ZMod q ≃+* R := ZMod.ringEquivOfPrime R hq (by rw [← Nat.card_eq_fintype_card, hR])
  let E : W.toAffine.Point ≃ Option {p : R × R // W.toAffine.Equation p.1 p.2} :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨(x, y), h.1⟩
      invFun := fun o => match o with
        | none => .zero
        | some p => .some p.1.1 p.1.2 ((W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp p.2)
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | ⟨⟨_, _⟩, _⟩) <;> rfl }
  let S : {p : ZMod q × ZMod q // p.2 ^ 2 = p.1 ^ 3 - p.1} ≃ {p : R × R // W.toAffine.Equation p.1 p.2} :=
    (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun p => by
      rw [Affine.equation_iff, h1, h2, h3, h4, h6]
      simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
      constructor
      · intro h
        have := congrArg e h
        simp only [map_pow, map_sub] at this
        linear_combination this
      · intro h
        apply e.injective
        simp only [map_pow, map_sub]
        linear_combination h
  rw [Nat.card_congr (E.trans (Equiv.optionCongr S.symm)), Finite.card_option]

theorem card_point_five (hR : Nat.card R = 5) : Nat.card W.toAffine.Point = 8 := by
  have := Fact.mk (by norm_num : Nat.Prime 5)
  rw [card_point_of_card W h1 h2 h3 h4 h6 hΔ hR, Nat.card_eq_fintype_card, Fintype.card_subtype, card_solutions_five]

theorem card_point_seven (hR : Nat.card R = 7) : Nat.card W.toAffine.Point = 8 := by
  have := Fact.mk (by norm_num : Nat.Prime 7)
  rw [card_point_of_card W h1 h2 h3 h4 h6 hΔ hR, Nat.card_eq_fintype_card, Fintype.card_subtype, card_solutions_seven]
end

end Count

section Frob
open FontaineMazurTheory.Elliptic NumberField Matrix Weights.Statement
open Weights.Field (toQ closureEquiv toQ_apply exists_below below placeNorm_rat_eq_below exists_isFrobeniusAt)
open ShtukaTheory (AlgebraicPrime)
open scoped Classical

local notation "Qbar" => AlgebraicClosure ℚ


/-- The reduction of `y² = x³ - x` at a place of norm `5` has `8` points. -/
theorem card_point_cmModel (u : Place ℚ) (hN : Ideal.absNorm u.asIdeal = 5) :
    Nat.card (cmModel.map (Ideal.Quotient.mk u.asIdeal)).toAffine.Point = 8 := by
  have h5 : ((5 : ℕ) : 𝓞 ℚ) ∈ u.asIdeal := by rw [← hN]; exact Ideal.absNorm_mem _
  have := u.isMaximal
  letI := Ideal.Quotient.field u.asIdeal
  refine card_point_five (cmModel.map (Ideal.Quotient.mk u.asIdeal)) (by simp [cmModel]) (by simp [cmModel])
    (by simp [cmModel]) (by simp [cmModel]) (by simp [cmModel]) ?_ ?_
  · rw [WeierstrassCurve.map_Δ, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact Δ_notMem u (by norm_num) (by norm_num) h5
  · rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hN]

theorem sq_cases {ι j : Qbar} (hι : ι * ι = -1) (hj : j * j = -1) : j = ι ∨ j = -ι := by
  have : (j - ι) * (j + ι) = 0 := by linear_combination hj - hι
  rcases mul_eq_zero.1 this with h | h
  · exact .inl (sub_eq_zero.1 h)
  · exact .inr (eq_neg_of_add_eq_zero_left h)

theorem two_notMem (P : Ideal (𝓞 Qbar)) [hP : P.IsPrime] {q : ℕ} (hq : q % 2 = 1) (h : (q : 𝓞 Qbar) ∈ P) :
    (2 : 𝓞 Qbar) ∉ P := by
  intro h2
  have e : (q : 𝓞 Qbar) = 2 * ((q / 2 : ℕ) : 𝓞 Qbar) + 1 := by
    have := Nat.div_add_mod q 2
    rw [hq] at this
    exact_mod_cast congrArg (Nat.cast : ℕ → 𝓞 Qbar) this.symm
  have : (1 : 𝓞 Qbar) ∈ P := by
    have := P.sub_mem h (P.mul_mem_right ((q / 2 : ℕ) : 𝓞 Qbar) h2)
    rwa [e, add_sub_cancel_left] at this
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)

/-- A Galois element acting as the `q`-th power modulo a prime of odd residue characteristic fixes a square root of
`-1` when `q ≡ 1 mod 4` and negates it when `q ≡ 3 mod 4`. -/
theorem gal_ι_of_pow {ι : Qbar} (hι : ι * ι = -1) (σ : Gal(Qbar/ℚ)) (P : Ideal (𝓞 Qbar)) [hP : P.IsPrime] (q : ℕ)
    (two : (2 : 𝓞 Qbar) ∉ P) (hσ : ∀ x : 𝓞 Qbar, σ • x - x ^ q ∈ P) :
    (q % 4 = 1 → σ ι = ι) ∧ (q % 4 = 3 → σ ι = -ι) := by
  have int : IsIntegral ℤ ι := IsIntegral.of_pow (n := 2) (by norm_num) (by rw [pow_two, hι]; exact isIntegral_one.neg)
  let z : 𝓞 Qbar := ⟨ι, int⟩
  have hz : z * z = -1 := RingOfIntegers.ext hι
  have z4 : z ^ 4 = 1 := by
    have : z ^ 4 = (z * z) * (z * z) := by ring
    rw [this, hz]; ring
  have zP : z ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 (by
    have := P.neg_mem (P.mul_mem_left z h)
    rwa [hz, neg_neg] at this))
  have two_z : 2 * z ∉ P := fun h => (hP.mem_or_mem h).elim two zP
  have smul_coe : ((σ • z : 𝓞 Qbar) : Qbar) = σ ι := rfl
  have cases := sq_cases hι (by rw [← map_mul, hι, map_neg, map_one] : σ ι * σ ι = -1)
  have hq := hσ z
  have pow_eq : z ^ q = z ^ (q % 4) := by
    conv_lhs => rw [← Nat.div_add_mod q 4, pow_add, pow_mul, z4, one_pow, one_mul]
  rw [pow_eq] at hq
  constructor
  · intro h1
    rcases cases with c | c
    · exact c
    · exfalso
      rw [h1, pow_one] at hq
      have e : σ • z = -z := RingOfIntegers.ext (by rw [smul_coe, c]; rfl)
      rw [e] at hq
      exact two_z (by have := P.neg_mem hq; convert this using 1; ring)
  · intro h3
    rcases cases with c | c
    · exfalso
      have z3 : z ^ 3 = -z := by
        have : z ^ 3 = (z * z) * z := by ring
        rw [this, hz]; ring
      rw [h3, z3] at hq
      have e : σ • z = z := RingOfIntegers.ext (by rw [smul_coe, c]; rfl)
      rw [e] at hq
      exact two_z (by convert hq using 1; ring)
    · exact c

/-- A Frobenius at a place of `ℚ` of norm `5` fixes a square root of `-1`. -/
theorem frobeniusAt_five_ι {ι : Qbar} (hι : ι * ι = -1) (u : Place ℚ) (hN : Ideal.absNorm u.asIdeal = 5)
    (G : NumberFieldGaloisGroup ℚ) (hG : IsFrobeniusAt u G) : G ι = ι := by
  obtain ⟨P, hP, hl, hx⟩ := hG
  have h5 : ((5 : ℕ) : 𝓞 ℚ) ∈ u.asIdeal := by rw [← hN]; exact Ideal.absNorm_mem _
  have h5' : ((5 : ℕ) : 𝓞 Qbar) ∈ P := by
    have := Ideal.mem_comap.1 (hl.1.le h5)
    rwa [map_natCast] at this
  have hx' : ∀ x : 𝓞 Qbar, G • x - x ^ 5 ∈ P := by
    intro x
    have := hx x
    rwa [show ResidueFieldSize u = 5 from hN] at this
  exact (gal_ι_of_pow hι G P 5 (two_notMem P (by norm_num) h5') hx').1 (by norm_num)

/-- A lift of the base Frobenius at a prime `p ≡ 3 mod 4` negates a square root of `-1`. -/
theorem frob_ι {ι : Qbar} (hι : ι * ι = -1) {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3)
    (F0 : NumberFieldGaloisGroup ℚ) (hF0 : toQ ℚ F0 = (AlgebraicPrime.base p).frob) : F0 ι = -ι := by
  have hbp : (AlgebraicPrime.base p).p = p := AlgebraicPrime.base_p (.inr hp)
  have hbp' : (AlgebraicPrime.base p).p.Prime := by rw [hbp]; exact hp
  have fr := (AlgebraicPrime.isFrob_frob (v := AlgebraicPrime.base p) hbp').isFrobenius
  rw [hbp, ← hF0] at fr
  obtain ⟨P, hP, hpP, hx⟩ := fr
  have odd : p % 2 = 1 := by omega
  set c := closureEquiv ℚ
  have hι' : c ι * c ι = -1 := by rw [← map_mul, hι, map_neg, map_one]
  have key := (gal_ι_of_pow hι' (toQ ℚ F0) P p (two_notMem P odd hpP) hx).2 h4
  rw [toQ_apply] at key
  exact c.injective (by rw [key, map_neg])

/-- All the data for `y² = x³ - x` at `ℓ = 3`: a Tate representation, a place of norm `5` whose reduction has `8`
points, a lift of the base Frobenius at `7`, a Frobenius at the place of norm `5`, and an integral matrix of square
`-1` anticommuting with the first and commuting with the second. -/
theorem exists_cm_data : ∃ (ρ₀ : NumberFieldGaloisGroup ℚ →* Matrix (Fin 2) (Fin 2) ℤ_[3]) (u : Place ℚ)
    (F0 G : NumberFieldGaloisGroup ℚ) (A : Matrix (Fin 2) (Fin 2) ℤ_[3]),
    IsTateRep cmCurve ρ₀ ∧ Ideal.absNorm u.asIdeal = 5 ∧
    Nat.card (cmModel.map (Ideal.Quotient.mk u.asIdeal)).toAffine.Point = 8 ∧
    toQ ℚ F0 = (AlgebraicPrime.base 7).frob ∧ IsFrobeniusAt u G ∧
    A * A = -1 ∧ ρ₀ F0 * A = -(A * ρ₀ F0) ∧ ρ₀ G * A = A * ρ₀ G := by
  obtain ⟨ρ₀, h⟩ := exists_isTateRep 3 cmCurve
  obtain ⟨u, hu⟩ := exists_below ℚ (by norm_num : Nat.Prime 5)
  have hN : Ideal.absNorm u.asIdeal = 5 := (placeNorm_rat_eq_below u).trans hu
  obtain ⟨G, hG⟩ := exists_isFrobeniusAt u
  obtain ⟨F0, hF0⟩ := ZeroHeightHG.toQ_surjective_rat (AlgebraicPrime.base 7).frob
  obtain ⟨ι, hι⟩ : ∃ ι : Qbar, ι * ι = -1 := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) (by norm_num : 0 < 2)
    exact ⟨z, by rw [← pow_two, hz]⟩
  obtain ⟨A, hA, hA'⟩ := exists_cm_matrix ι hι h
  exact ⟨ρ₀, u, F0, G, A, h, hN, card_point_cmModel u hN, hF0, hG, hA,
    (hA' F0).2 (frob_ι hι (by norm_num) (by norm_num) F0 hF0),
    (hA' G).1 (frobeniusAt_five_ι hι u hN G hG)⟩

end Frob

section Main
open ShtukaTheory ShtukaTheory.Statement Weights.Statement

/-- **Theorem D excludes height zero.** If `W` satisfies the conclusion of Theorem D (`RepresentationHasShtuka W`), then
some element has nonzero height. No hypothesis on a representation remains: the proof applies Theorem D to the
library's Tate representation of `y² = x³ - x` at `ℓ = 3` (`FontaineMazurTheory.Elliptic.exists_isTateRep`), with the
base Frobenius at `7`, a Frobenius at the place of norm `5`, and complex multiplication `(x, y) ↦ (-x, ι y)` on the Tate
module, all constructed above (`exists_cm_data`). -/
theorem exists_ht_ne_zero_of_theoremD [StateTheory] [ElementFunctorNoiseTheory]
    (W : HeightedPlaceSystem) (hD : RepresentationHasShtuka W) : ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 := by
  obtain ⟨ρ₀, u, F0, G, A, h, hN, hcard, hF0, hG, hA, hFA, hGA⟩ := exists_cm_data
  refine exists_ht_ne_zero_of_cmCurve W hD ρ₀ h 7 (by norm_num) (by norm_num) u hN hcard F0 G hF0 hG
    (toEnd A) ?_ ?_ ?_
  · rw [← map_mul, hA, map_neg, map_one]
  · rw [tateRep_apply, ← map_mul, hFA, map_neg, map_mul]
  · rw [tateRep_apply, ← map_mul, hGA, map_mul]

/-- The same, read the other way: a system of height zero everywhere does not satisfy Theorem D. -/
theorem not_theoremD_of_ht_zero [StateTheory] [ElementFunctorNoiseTheory]
    (W : HeightedPlaceSystem) (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) : ¬RepresentationHasShtuka W := fun hD =>
  let ⟨Ω, X, hX⟩ := exists_ht_ne_zero_of_theoremD W hD
  hX (h0 Ω X)

end Main

section Corollaries
open ShtukaTheory ShtukaTheory.Statement

/-- Under the hypotheses of the library's `ShtukaTheory.Shtuka.theoremD`, some element has nonzero height. -/
theorem exists_ht_ne_zero_of_hasShtukas [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws]
    (W : HeightedPlaceSystem) [W.HasShtukas] : ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 :=
  exists_ht_ne_zero_of_theoremD W (ShtukaTheory.Shtuka.theoremD W)

/-- Every `W` with `HasScaling` has an element of nonzero height. The theory classes and `W.HasShtukas` come from
the library's instances and from its `elementFunctorNoiseTheory_holds`. -/
theorem exists_ht_ne_zero_of_hasScaling (W : HeightedPlaceSystem) [W.HasScaling] :
    ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 :=
  haveI := ShtukaTheory.elementFunctorNoiseTheory_holds
  exists_ht_ne_zero_of_hasShtukas W

/-- For every `Base` there are sites `S` and a system `W` with an `In` structure over `S` and an element of nonzero
height: the system given by the library's `Base.exists_placeSystem_scaling_counts` has `HasScaling`. -/
theorem exists_in_ht_ne_zero (B : AbelianMotives.Base) :
    ∃ (S : ShtukaTheory.ModelOverPrimes.Sites B.zones.D) (W : HeightedPlaceSystem),
      Nonempty (W.In S) ∧ ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 := by
  obtain ⟨S, W, I, -, sc, -, -⟩ :=
    B.exists_placeSystem_scaling_counts (P := fun _ => True) (.of_forall fun _ => trivial)
  have := sc
  exact ⟨S, W, ⟨I⟩, exists_ht_ne_zero_of_hasScaling W⟩

end Corollaries
end ZeroHeightCurve
#print axioms ZeroHeightCurve.cmFun_add
#print axioms ZeroHeightCurve.cmHom_cmHom
#print axioms ZeroHeightCurve.exists_cm_matrix
#print axioms ZeroHeightCurve.card_point_of_card
#print axioms ZeroHeightCurve.card_point_cmModel
#print axioms ZeroHeightCurve.gal_ι_of_pow
#print axioms ZeroHeightCurve.frobeniusAt_five_ι
#print axioms ZeroHeightCurve.frob_ι
#print axioms ZeroHeightCurve.exists_cm_data
#print axioms ZeroHeightCurve.exists_ht_ne_zero_of_theoremD
#print axioms ZeroHeightCurve.not_theoremD_of_ht_zero
#print axioms ZeroHeightCurve.exists_ht_ne_zero_of_hasShtukas
#print axioms ZeroHeightCurve.exists_ht_ne_zero_of_hasScaling
#print axioms ZeroHeightCurve.exists_in_ht_ne_zero
