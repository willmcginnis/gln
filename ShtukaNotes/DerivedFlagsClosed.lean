import Motives.AbelianVarieties.Shtukas.Statement.RepresentationHasShtuka
import Motives.AbelianVarieties.Shtukas.Chart.BetaFlags
import Motives.AbelianVarieties.Shtukas.Chart.ReadingPartitions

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

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[Finite Ω]` `[Nonempty Ω]` `[∀ i, AddCommGroup (X i)]` `[∀ i, AddCommGroup (X' i)]`
`[∀ i, Finite (X i)]` `[∀ i, Finite (X' i)]` `[CommRing R]` `[Adic R]` `[AddCommGroup M]` `[Module R M]`
`[AddCommGroup M']` `[Module R M']` `[∀ n, Finite (Res R M n)]` `[∀ n, Finite (Res R M' n)]` `[Module.Finite R M]`
`[Module.Finite R M']`.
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
