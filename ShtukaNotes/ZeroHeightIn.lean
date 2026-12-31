import Motives.AbelianVarieties.Shtukas.Model.Defs
import Motives.AbelianVarieties.Model.Matrix.AverageStep

/-!
Zero height under `HeightedPlaceSystem.In`: what `ht ≡ 0` is equivalent to, and what it forces.
Notes only (not a Lake target), checked with `lake env lean` at commit 9924a353 (Lean 4.34.1).
Written by an AI model (Claude); not by, and not endorsed by, the author of the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[GaussianFoundations.World L]` `[Sheaves L]` `[Places L]`.
-/

open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false

noncomputable section
namespace ZeroHeightIn
open ShtukaTheory
open GaussianFoundations (Lin Sheaves Places On Neutral)
open GaussianFoundations.Flag (extendedHeight eheight_eq_zero)
open GaussianFoundations.Motives (Aut)

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Z : ModelOverPrimes.Zones L}
  {S : ModelOverPrimes.Sites Z.D} {W : HeightedPlaceSystem}

/-- Under `In`, height zero of `X` is neutrality of its image in the arithmetic model. -/
theorem ht_eq_zero_iff (I : W.In S) {Ω : Type} (X : W.L Ω) : W.ht X = 0 ↔ Neutral (I.sub X) := by
  rw [I.ht_eq, eheight_eq_zero]

/-- `ht ≡ 0` iff the whole image of `sub` is neutral. -/
theorem ht_zero_iff (I : W.In S) :
    (∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) ↔ ∀ (Ω : Type) (X : W.L Ω), Neutral (I.sub X) :=
  forall_congr' fun _ => forall_congr' fun X => ht_eq_zero_iff I X

/-- Some element has nonzero height iff the image of `sub` contains a non-neutral element. -/
theorem exists_ht_ne_zero_iff (I : W.In S) :
    (∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0) ↔ ∃ (Ω : Type) (X : W.L Ω), ¬Neutral (I.sub X) :=
  exists_congr fun _ => exists_congr fun X => not_congr (ht_eq_zero_iff I X)

/-- `full`, in usable form: any construction on families of subobjects that commutes with every
automorphism of the model and does not enlarge countable site supports, applied to `sub` itself,
lands in the image of `sub`. -/
theorem exists_sub_eq_of_natural {T : System} (I : T.In L) (Ω : Type) (F : (T.L Ω → L.Sub Unit) → L.Sub Unit)
    (smul : ∀ (τ : Aut L) (U : T.L Ω → L.Sub Unit), F (fun a => τ • U a) = τ • F U)
    (on : ∀ (U' : Set GaussianFoundations.Site) (U : T.L Ω → L.Sub Unit), U'.Countable → (∀ a, On U' (U a)) → On U' (F U)) :
    ∃ Q : T.L Ω, I.sub Q = F fun a => I.sub a :=
  I.full Ω (fun σ τ e => by rw [← smul σ, ← smul τ, funext e]) fun τ U' c o => by
    rw [← smul τ]; exact on U' _ c o

/-- An element of the model fixed by every automorphism and supported on no site lies in the image of `sub`. -/
theorem exists_sub_eq_of_fixed {T : System} (I : T.In L) (Ω : Type) {Y : L.Sub Unit}
    (fix : ∀ τ : Aut L, τ • Y = Y) (on : On (∅ : Set GaussianFoundations.Site) Y) : ∃ X : T.L Ω, I.sub X = Y :=
  exists_sub_eq_of_natural I Ω (fun _ => Y) (fun τ _ => (fix τ).symm) fun U' _ _ _ => GaussianFoundations.On.mono on (Set.empty_subset U')

/-- The library's own arithmetic construction (`Model/Matrix/Average.lean:130`): the saturated
Harder–Narasimhan step `core` of the sheaf `⨅ a ∈ A, sheaf (sub a) ⊔ ideal (V a)` lies in the image of `sub`,
for every finite family `A` of elements of `T.L Ω`, all divisors `V a` and every threshold `u`. -/
theorem exists_sub_eq_core {T : System} (I : T.In L) {Ω : Type} (A : Finset (T.L Ω)) (V : T.L Ω → L.Div) (u : ℝ) :
    ∃ Q : T.L Ω, I.sub Q = Theta.Mx.Avg.core A V u fun a => I.sub a :=
  exists_sub_eq_of_natural I Ω (fun U => Theta.Mx.Avg.core A V u U) (fun τ U => Theta.Mx.Avg.core_smul A V u U τ)
    fun _ _ _ o => Theta.Mx.Avg.on_core A V u o

/-- Exact characterisation: some element has nonzero height iff some automorphism-natural,
support-preserving construction applied to `sub` gives a non-neutral element of the model. -/
theorem exists_ht_ne_zero_iff_natural (I : W.In S) :
    (∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0) ↔
      ∃ (Ω : Type) (F : (W.L Ω → L.Sub Unit) → L.Sub Unit),
        (∀ (τ : Aut L) (U : W.L Ω → L.Sub Unit), F (fun a => τ • U a) = τ • F U) ∧
        (∀ (U' : Set GaussianFoundations.Site) (U : W.L Ω → L.Sub Unit), U'.Countable → (∀ a, On U' (U a)) → On U' (F U)) ∧
        ¬Neutral (F fun a => I.sub a) := by
  constructor
  · rintro ⟨Ω, X, h⟩
    exact ⟨Ω, fun U => U X, fun _ _ => rfl, fun _ U _ o => o X, fun n => h ((ht_eq_zero_iff I X).2 n)⟩
  · rintro ⟨Ω, F, smul, on, n⟩
    obtain ⟨Q, e⟩ := exists_sub_eq_of_natural I.toIn Ω F smul on
    exact ⟨Ω, Q, fun h => n (e ▸ (ht_eq_zero_iff I Q).1 h)⟩

/-- So if `ht ≡ 0` then every automorphism-fixed, site-free element of the model is neutral. -/
theorem neutral_of_fixed (I : W.In S) (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) {Y : L.Sub Unit}
    (fix : ∀ τ : Aut L, τ • Y = Y) (on : On (∅ : Set GaussianFoundations.Site) Y) : Neutral Y := by
  obtain ⟨X, rfl⟩ := exists_sub_eq_of_fixed I.toIn Unit fix on
  exact (ht_eq_zero_iff I X).1 (h0 _ X)

/-- If `ht ≡ 0` then every `core` of every finite family of elements of `W` and divisors is neutral. -/
theorem neutral_core (I : W.In S) (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) {Ω : Type} (A : Finset (W.L Ω))
    (V : W.L Ω → L.Div) (u : ℝ) : Neutral (Theta.Mx.Avg.core A V u fun a => I.sub a) := by
  obtain ⟨Q, e⟩ := exists_sub_eq_core I.toIn A V u
  exact e ▸ (ht_eq_zero_iff I Q).1 (h0 _ Q)

/-- Conversely a single non-neutral `core` gives an element of `W` of nonzero height. -/
theorem exists_ht_ne_zero_of_core (I : W.In S) {Ω : Type} (A : Finset (W.L Ω)) (V : W.L Ω → L.Div) (u : ℝ)
    (ne : ¬Neutral (Theta.Mx.Avg.core A V u fun a => I.sub a)) :
    ∃ Q : W.L Ω, I.sub Q = (Theta.Mx.Avg.core A V u fun a => I.sub a) ∧ W.ht Q ≠ 0 := by
  obtain ⟨Q, e⟩ := exists_sub_eq_core I.toIn A V u
  exact ⟨Q, e, fun h => ne (e ▸ (ht_eq_zero_iff I Q).1 h)⟩

/-- `hn_eq`: if `ht ≡ 0` then every step of every arithmetic average `Z.hn` of image flags is neutral. -/
theorem neutral_hn (I : W.In S) (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) {Ω : Type}
    {C : AlgebraicPrime → GaussianFoundations.Flag (W.L Ω)} (hC : AlgebraicPrime.Simple C) (t : ℝ) :
    Neutral ((Z.hn fun v => GaussianFoundations.Flag.map (C v) I.sub) t) := by
  rw [← I.hn_eq hC]
  exact (ht_eq_zero_iff I _).1 (h0 _ (W.hn C t))

/-- Explicit witness: a non-neutral step of an arithmetic average of image flags gives the element
`W.hn C t` of nonzero height. -/
theorem ht_hn_ne_zero (I : W.In S) {Ω : Type} {C : AlgebraicPrime → GaussianFoundations.Flag (W.L Ω)}
    (hC : AlgebraicPrime.Simple C) (t : ℝ)
    (ne : ¬Neutral ((Z.hn fun v => GaussianFoundations.Flag.map (C v) I.sub) t)) : W.ht (W.hn C t) ≠ 0 := by
  rw [← I.hn_eq hC] at ne
  exact fun h => ne ((ht_eq_zero_iff I _).1 h)

/-- If `ht ≡ 0`, every reduction of `W` at every place and depth preserves the rank of every meet. -/
theorem meet_eq_of_ht_zero (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) {Ω : Type} [Finite Ω] [Nonempty Ω]
    (ω : W.Place) (Δ : ℝ) (X Y : W.L Ω) : W.meet ω Δ X Y = GaussianFoundations.rk (X ⊓ Y) :=
  W.meet_neutral ω Δ (h0 _ X) (h0 _ Y)

/-- Under `In` and `ht ≡ 0`: at every site and depth, the arithmetic share of a meet of two image elements
is the generic rank of the meet. -/
theorem share_inf_eq_of_ht_zero (I : W.In S) (h0 : ∀ (Ω : Type) (X : W.L Ω), W.ht X = 0) {Ω : Type}
    [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) (X Y : W.L Ω) :
    (I.site ω).share Δ (.inf (.var (I.sub X)) (.var (I.sub Y))) = GaussianFoundations.rk (I.sub X ⊓ I.sub Y) := by
  have h := I.len_eval ω Δ (Formula.inf (.var X) (.var Y))
  rw [← (I.embed Ω).inf, (I.embed Ω).rk_eq, ← meet_eq_of_ht_zero h0 ω Δ X Y]
  exact h.symm

end ZeroHeightIn

#print axioms ZeroHeightIn.ht_eq_zero_iff
#print axioms ZeroHeightIn.ht_zero_iff
#print axioms ZeroHeightIn.exists_ht_ne_zero_iff
#print axioms ZeroHeightIn.exists_sub_eq_of_natural
#print axioms ZeroHeightIn.exists_sub_eq_of_fixed
#print axioms ZeroHeightIn.exists_sub_eq_core
#print axioms ZeroHeightIn.exists_ht_ne_zero_iff_natural
#print axioms ZeroHeightIn.neutral_core
#print axioms ZeroHeightIn.exists_ht_ne_zero_of_core
#print axioms ZeroHeightIn.neutral_of_fixed
#print axioms ZeroHeightIn.neutral_hn
#print axioms ZeroHeightIn.ht_hn_ne_zero
#print axioms ZeroHeightIn.meet_eq_of_ht_zero
#print axioms ZeroHeightIn.share_inf_eq_of_ht_zero
