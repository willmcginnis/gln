import GaussianModel.FormsAsCovers.ShtukaSquare.Density.Square

/-!
The library's square object `SquareField L n` (the square of the two-legged field `Grand.Sht` over
the functions fixed by the global points), read against Definition 2.5 of Scholze, "Shtukas over
Spec(Z): Ein Jugendtraum" (legs; a bundle on the product; a Frobenius identification away from the
graphs of the legs).

What this file does, using only the library's `SquareField.exists_lift`, `SquareField.hom_ext`,
`IsSquare.flow`, `IsSquare.act` and the leg lemmas:

* builds the total Frobenius flow `frobSquare ξ` on the square (it acts as `Sht.flow ξ` on both factors),
  shows it is unique, additive in `ξ`, the identity at `ξ = 0`, and not the identity for some `ξ`;
* shows that for a pair `g`, `g'` with equal determinant some endomorphism of the square acts by one
  group element on each factor (`exists_actSquare`, an existence statement; no such map is named);
* shows that the two legs give the same two maps through either factor (the legs lie in the base of the
  square), and that those two maps are different;
* shows that for some real `u` no endomorphism of the square is the identity on the first factor and
  `Sht.flow u` on the second (`not_exists_partial_frobSquare`; at `u = 0` the identity is one), and more
  generally that in any model an endomorphism that is `Sht.flow ξ` on a copy of `Sht` and fixes the image
  of the first leg forces `frob L ξ` to fix the leg field: `frob_fixed_of_partial`.

`SquareShtukaData` is our own packaging of the part of Definition 2.5 that can be stated on the square.
It is not the library's and not Scholze's. It has no bundle and no Frobenius identification: the square
carries no `Degrees` instance in the library, so "a bundle" (`Bdl`) and "away from the graphs" (`distAt`)
cannot be stated on it. `SquareCompletion` records that missing data. No term of it is constructed.

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[World L]` `[Arith L]` `[HasField n]` `[NeZero n]` `[Finite ι]`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace SquareShtukaNotes
open FormsAsCovers.Blur.Dense Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far
open scoped NumberField
open RamanujanBound.Cusp (GA global)

variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n]

/-! ### The total Frobenius flow on the square -/

theorem exists_frobSquare (ξ : ℝ) : ∃ φ : SitedFieldEmbedding (SquareField L n) (SquareField L n),
    φ.comp (SquareField.fst L n) = (SquareField.fst L n).comp (Sht.flow _ n ξ) ∧
    φ.comp (SquareField.snd L n) = (SquareField.snd L n).comp (Sht.flow _ n ξ) :=
  SquareField.exists_lift (SquareField.isSquare.flow ξ)

/-- The Frobenius flow on the square: `Sht.flow ξ` on both factors. Built from the library's universal property. -/
def frobSquare (ξ : ℝ) : SitedFieldEmbedding (SquareField L n) (SquareField L n) := (exists_frobSquare L n ξ).choose

variable {L n} {ι : Type} [Finite ι]

@[simp] theorem frobSquare_fst (ξ : ℝ) (X : (Sht (matrices L) n).Sub ι) :
    frobSquare L n ξ (SquareField.fst L n X) = SquareField.fst L n (Sht.flow _ n ξ X) :=
  congr($((exists_frobSquare L n ξ).choose_spec.1) X)

@[simp] theorem frobSquare_snd (ξ : ℝ) (X : (Sht (matrices L) n).Sub ι) :
    frobSquare L n ξ (SquareField.snd L n X) = SquareField.snd L n (Sht.flow _ n ξ X) :=
  congr($((exists_frobSquare L n ξ).choose_spec.2) X)

/-- Uniqueness: an endomorphism of the square that is `Sht.flow ξ` on both factors is `frobSquare ξ`. -/
theorem frobSquare_unique {ξ : ℝ} {φ : SitedFieldEmbedding (SquareField L n) (SquareField L n)}
    (a : φ.comp (SquareField.fst L n) = (SquareField.fst L n).comp (Sht.flow _ n ξ))
    (b : φ.comp (SquareField.snd L n) = (SquareField.snd L n).comp (Sht.flow _ n ξ)) : φ = frobSquare L n ξ :=
  SquareField.hom_ext (a.trans (exists_frobSquare L n ξ).choose_spec.1.symm) (b.trans (exists_frobSquare L n ξ).choose_spec.2.symm)

/-- The flow law on the square. -/
theorem frobSquare_add (a b : ℝ) : (frobSquare L n a).comp (frobSquare L n b) = frobSquare L n (a + b) :=
  frobSquare_unique (SitedFieldEmbedding.ext fun _ _ X => by simp [Sht.flow_flow])
    (SitedFieldEmbedding.ext fun _ _ X => by simp [Sht.flow_flow])

theorem frobSquare_zero : frobSquare L n 0 = .id _ :=
  (frobSquare_unique (φ := .id _) (SitedFieldEmbedding.ext fun _ _ X => by simp) (SitedFieldEmbedding.ext fun _ _ X => by simp)).symm

/-! ### One group element per factor, with equal determinant -/

theorem exists_actSquare {g g' : GA (frank n) (Fld n)} (d : g.det = g'.det) :
    ∃ φ : SitedFieldEmbedding (SquareField L n) (SquareField L n),
      φ.comp (SquareField.fst L n) = (SquareField.fst L n).comp (Sht.act _ (resGL n g)) ∧
      φ.comp (SquareField.snd L n) = (SquareField.snd L n).comp (Sht.act _ (resGL n g')) :=
  SquareField.exists_lift (SquareField.isSquare.act d)

/-! ### The legs on the square -/

variable {Z : L.Sub ι}

/-- For `Z` in the leg field (`z`), the first leg gives the same element of the square through either factor (`fst_leg₂`:
the second leg). -/
theorem fst_leg₁ (z : legField L n Z) : SquareField.fst L n (Sht.leg₁ L n Z) = SquareField.snd L n (Sht.leg₁ L n Z) :=
  SquareField.isSquare.same (legFunctions_legs z).1

theorem fst_leg₂ (z : legField L n Z) : SquareField.fst L n (Sht.leg₂ L n Z) = SquareField.snd L n (Sht.leg₂ L n Z) :=
  SquareField.isSquare.same (legFunctions_legs z).2

theorem frobSquare_leg₁ (z : legField L n Z) (ξ : ℝ) :
    frobSquare L n ξ (SquareField.fst L n (Sht.leg₁ L n Z)) = SquareField.fst L n (Sht.leg₁ L n (frob L ξ Z)) := by
  rw [frobSquare_fst, Sht.flow_leg₁ z]

theorem frobSquare_leg₂ (z : legField L n Z) (ξ : ℝ) :
    frobSquare L n ξ (SquareField.fst L n (Sht.leg₂ L n Z)) = SquareField.fst L n (Sht.leg₂ L n (frob L ξ Z)) := by
  rw [frobSquare_fst, Sht.flow_leg₂ z]

theorem leg₁_inj {Z' : L.Sub ι} (h : legField L n Z) (h' : legField L n Z') : Sht.leg₁ L n Z = Sht.leg₁ L n Z' ↔ Z = Z' :=
  (Sht.leg₁ L n).toPartialRankEmbedding.eq_iff h h'

theorem leg₂_inj {Z' : L.Sub ι} (h : legField L n Z) (h' : legField L n Z') : Sht.leg₂ L n Z = Sht.leg₂ L n Z' ↔ Z = Z' :=
  (Sht.leg₂ L n).toPartialRankEmbedding.eq_iff h h'

/-! ### No Frobenius on one factor only, for some time `u` -/

/-- In any model `Ω` receiving `Sht` by `p`, for one given time `ξ`: if an endomorphism `F` acts as
`Sht.flow ξ` on the image of `p` and fixes the image of the first leg `leg₁` on the leg field, then
`frob L ξ` fixes every element of the leg field. At `ξ = 0` the identity meets both hypotheses and the
conclusion says nothing. -/
theorem frob_fixed_of_partial {Ω : Lin} [Tensor Ω] (p : SitedFieldEmbedding (Sht (matrices L) n) Ω)
    (F : SitedFieldEmbedding Ω Ω) (ξ : ℝ)
    (hF : ∀ {ι : Type} [Finite ι] (Y : (Sht (matrices L) n).Sub ι), F (p Y) = p (Sht.flow _ n ξ Y))
    (fix : ∀ {ι : Type} [Finite ι] {Z : L.Sub ι}, legField L n Z → F (p (Sht.leg₁ L n Z)) = p (Sht.leg₁ L n Z))
    (z : legField L n Z) : frob L ξ Z = Z := by
  have e := (hF (Sht.leg₁ L n Z)).symm.trans (fix z)
  rw [Sht.flow_leg₁ z] at e
  exact (leg₁_inj (legField_frob z ξ) z).1 (p.eq_iff.1 e)

/-- For a given real `ξ`: a map of the square that is the identity on the first factor and `Sht.flow ξ` on
the second forces `frob L ξ` to fix the leg field. At `ξ = 0` this says nothing. -/
theorem frob_fixed_of_partial_square (ξ : ℝ) (φ : SitedFieldEmbedding (SquareField L n) (SquareField L n))
    (a : φ.comp (SquareField.fst L n) = SquareField.fst L n)
    (b : φ.comp (SquareField.snd L n) = (SquareField.snd L n).comp (Sht.flow _ n ξ))
    (z : legField L n Z) : frob L ξ Z = Z :=
  frob_fixed_of_partial (SquareField.snd L n) φ ξ (fun Y => congr($b Y))
    (fun {_ _ Z} z => by rw [← fst_leg₁ z]; exact congr($a (Sht.leg₁ L n Z))) z

/-- For some `s`, `u`, `frob L u` does not fix the member `(thetaCode L).A s` of the theta family (proof: the flow translates
the family and the family is not constant, as in `LegsDiffer.lean`). -/
theorem exists_frob_theta_ne : ∃ s u : ℝ, frob L u ((thetaCode L).A s) ≠ (thetaCode L).A s := by
  obtain ⟨s, t, ne⟩ := (thetaCode L).exists_ne
  exact ⟨s, t - s, by rw [(closedFlow L).theta, add_sub_cancel]; exact fun e => ne e.symm⟩

omit [NeZero n] in
theorem theta_mem_legField (s : ℝ) : legField L n ((thetaCode L).A s) :=
  intField_le_legField L n (Integers.fieldOf_self (thetaCode L).A s)

variable (L n) in
/-- **No partial Frobenius on the square**: for some time `u`, no endomorphism of the square is the identity
on the first factor and `Sht.flow u` on the second. -/
theorem not_exists_partial_frobSquare : ∃ u : ℝ, ¬∃ φ : SitedFieldEmbedding (SquareField L n) (SquareField L n),
    φ.comp (SquareField.fst L n) = SquareField.fst L n ∧
    φ.comp (SquareField.snd L n) = (SquareField.snd L n).comp (Sht.flow _ n u) := by
  obtain ⟨s, u, ne⟩ := exists_frob_theta_ne (L := L)
  exact ⟨u, fun ⟨φ, a, b⟩ => ne (frob_fixed_of_partial_square u φ a b (theta_mem_legField s))⟩

/-! ### Non-degeneracy -/

variable (L n) in
/-- For some `u`, the Frobenius flow on the square is not the identity (it is the identity at `u = 0`,
`frobSquare_zero`). -/
theorem exists_frobSquare_ne_id : ∃ u : ℝ, frobSquare L n u ≠ .id _ := by
  obtain ⟨s, u, ne⟩ := exists_frob_theta_ne (L := L)
  refine ⟨u, fun e => ne ?_⟩
  have h := frobSquare_leg₁ (theta_mem_legField (L := L) (n := n) s) u
  rw [e, SitedFieldEmbedding.id_apply] at h
  exact ((leg₁_inj (theta_mem_legField (n := n) s) (legField_frob (theta_mem_legField (n := n) s) u)).1 ((SquareField.fst L n).eq_iff.1 h)).symm

variable (L n) in
/-- If the two legs differ at some `Z` of the leg field (`two`), they give different elements of the square there, through
`fst`. -/
theorem exists_squareLeg_ne (two : ∃ Z : L.Sub Unit, legField L n Z ∧ Sht.leg₁ L n Z ≠ Sht.leg₂ L n Z) :
    ∃ Z : L.Sub Unit, legField L n Z ∧ SquareField.fst L n (Sht.leg₁ L n Z) ≠ SquareField.fst L n (Sht.leg₂ L n Z) :=
  let ⟨Z, z, ne⟩ := two; ⟨Z, z, fun e => ne ((SquareField.fst L n).eq_iff.1 e)⟩

omit [NeZero n] in
/-- Every real number is `log |det g|` for some `g ∈ linearGL n` (as in `LegsDiffer.lean`). -/
theorem exists_linearGL_log_absDet [NeZero n] (u : ℝ) : ∃ g ∈ linearGL n, (absDet g).log = u := by
  refine ⟨joinGL (Matrix.GeneralLinearGroup.scalar (Fin n) (.mk0 _ (Real.exp_ne_zero (u / n)))) 1,
    joinGL_mem_linearGL.2 ⟨scalar_mem_linearIn _, one_mem _⟩, ?_⟩
  rw [absDet_joinGL _ (one_mem _)]
  simp [← Real.exp_nat_mul, mul_div_cancel₀, NeZero.ne]

variable (L n) in
/-- **The two legs are different maps into the square**: for some `Z` in the leg field their images through `fst` differ.
No hypothesis beyond the file's instance arguments. -/
theorem exists_squareLeg_ne' :
    ∃ Z : L.Sub Unit, legField L n Z ∧ SquareField.fst L n (Sht.leg₁ L n Z) ≠ SquareField.fst L n (Sht.leg₂ L n Z) := by
  obtain ⟨s, u, ne⟩ := exists_frob_theta_ne (L := L)
  refine exists_squareLeg_ne L n ⟨_, theta_mem_legField (n := n) s, fun e => ne ?_⟩
  obtain ⟨g, m, rfl⟩ := exists_linearGL_log_absDet (n := n) u
  have z := theta_mem_legField (L := L) (n := n) s
  have a := Sht.act_leg₂ z m
  rw [← e, Sht.act_leg₁ z g, e] at a
  exact ((leg₂_inj z (legField_frob z _)).1 a).symm

/-- If the two projections of the square are equal (`e`), every `g` of determinant one (`d`) fixes every element of `Sht`
under `Sht.act (resGL n g)`. (Whether they are equal is not settled in this file.) -/
theorem act_eq_of_fst_eq_snd (e : SquareField.fst L n = SquareField.snd L n) {g : GA (frank n) (Fld n)} (d : g.det = 1)
    (X : (Sht (matrices L) n).Sub ι) : Sht.act _ (resGL n g) X = X := by
  obtain ⟨φ, a, b⟩ := exists_actSquare (L := L) (g := g) (g' := 1) (by rw [d, map_one])
  have h₁ := congr($a X)
  have h₂ := congr($b X)
  simp only [SitedFieldEmbedding.comp_apply] at h₁ h₂
  rw [e] at h₁
  have h₃ : SquareField.snd L n (Sht.act _ (resGL n g) X) = SquareField.snd L n (Sht.act _ (resGL n (1 : GA (frank n) (Fld n))) X) := h₁.symm.trans h₂
  have h₄ := (SquareField.snd L n).eq_iff.1 h₃
  rw [h₄, map_one, Sht.act_one]

/-! ### Our packaging -/

variable (L n) in
/-- **Ours**, not the library's and not Scholze's. The part of Definition 2.5 that the square supports:
clause (i) (two legs, as maps from the leg field into an object `XS`, the same through either of two embeddings
`pr₁`, `pr₂` of `Sht`) and a flow `F` on `XS`, additive in time, that acts on the image of each leg (through `pr₁`)
as `frob` on the argument. `XS` is any `Lin` with `Tensor`: no product property is required of it. No bundle, no
clause (iii). -/
structure SquareShtukaData where
  /-- the receiving object; no product property is assumed -/
  XS : Lin
  [tensor : Tensor XS]
  pr₁ : SitedFieldEmbedding (Sht (matrices L) n) XS
  pr₂ : SitedFieldEmbedding (Sht (matrices L) n) XS
  /-- each leg gives the same element through `pr₁` and through `pr₂` -/
  leg_base : ∀ {ι : Type} [Finite ι] {Z : L.Sub ι}, legField L n Z →
    pr₁ (Sht.leg₁ L n Z) = pr₂ (Sht.leg₁ L n Z) ∧ pr₁ (Sht.leg₂ L n Z) = pr₂ (Sht.leg₂ L n Z)
  /-- the Frobenius flow -/
  F : ℝ → SitedFieldEmbedding XS XS
  F_add : ∀ a b, (F a).comp (F b) = F (a + b)
  F_leg₁ : ∀ {ι : Type} [Finite ι] {Z : L.Sub ι}, legField L n Z → ∀ ξ, F ξ (pr₁ (Sht.leg₁ L n Z)) = pr₁ (Sht.leg₁ L n (frob L ξ Z))
  F_leg₂ : ∀ {ι : Type} [Finite ι] {Z : L.Sub ι}, legField L n Z → ∀ ξ, F ξ (pr₁ (Sht.leg₂ L n Z)) = pr₁ (Sht.leg₂ L n (frob L ξ Z))

variable (L n) in
/-- The library's square, as `SquareShtukaData`. Every field is a library fact or one of the lemmas above. -/
def grandSquare : SquareShtukaData L n where
  XS := SquareField L n
  pr₁ := SquareField.fst L n
  pr₂ := SquareField.snd L n
  leg_base z := ⟨fst_leg₁ z, fst_leg₂ z⟩
  F := frobSquare L n
  F_add := frobSquare_add
  F_leg₁ z ξ := frobSquare_leg₁ z ξ
  F_leg₂ z ξ := frobSquare_leg₂ z ξ

variable (L n) in
/-- **Ours.** What would have to be added to the square for clauses (ii) and (iii) of Definition 2.5 to be
statable in the library's language: a `Degrees` structure on `SquareField L n` (divisors, `Bdl`, heights),
two divisors `Γ : Fin 2 → Div` meant for the graphs of the two legs (the graph-compatibility condition, field
`graph` of `AbsoluteShtukaCandidate` in `Candidate.lean`, is not imposed here), a bundle, and a nonzero time at
which Frobenius pullback agrees with the bundle at every divisor disjoint from those two. The library has no `Degrees (SquareField L n)` instance.
No term of this structure is constructed here. -/
structure SquareCompletion where
  degrees : Degrees (SquareField L n)
  Γ : Fin 2 → (SquareField L n).Div
  rank : ℕ
  E : (SquareField L n).Sub (Fin rank)
  bdl : Bdl E
  rk_E : rk E = rank
  ξ₀ : ℝ
  ξ₀_ne : ξ₀ ≠ 0
  phi : ∀ V : (SquareField L n).Div, (∀ i, V ⊓ Γ i = 0) → distAt V (frobSquare L n ξ₀ E) E = 0

/-- For each real `s`, a one-site element (`.Sub Unit`) of the square: the theta family, through the first leg.
`frobSquare u` sends `thetaSquare s` to `thetaSquare (s + u)` (`frobSquare_thetaSquare`), and for some `s`, `u` it
does not fix it (`exists_thetaSquare_moved`). -/
def thetaSquare (s : ℝ) : (SquareField L n).Sub Unit := SquareField.fst L n (Sht.leg₁ L n ((thetaCode L).A s))

theorem frobSquare_thetaSquare (u s : ℝ) : frobSquare L n u (thetaSquare (n := n) s) = thetaSquare (L := L) (n := n) (s + u) := by
  unfold thetaSquare
  rw [frobSquare_leg₁ (theta_mem_legField s), (closedFlow L).theta]

variable (L n) in
theorem exists_thetaSquare_moved : ∃ s u : ℝ, frobSquare L n u (thetaSquare (n := n) s) ≠ thetaSquare (L := L) (n := n) s := by
  obtain ⟨s, u, ne⟩ := exists_frob_theta_ne (L := L)
  refine ⟨s, u, fun e => ne ?_⟩
  rw [frobSquare_thetaSquare] at e
  have := (leg₁_inj (theta_mem_legField (n := n) (s + u)) (theta_mem_legField s)).1 ((SquareField.fst L n).eq_iff.1 e)
  rw [(closedFlow L).theta]; exact this

end SquareShtukaNotes

#print axioms SquareShtukaNotes.frobSquare
#print axioms SquareShtukaNotes.frobSquare_unique
#print axioms SquareShtukaNotes.frobSquare_add
#print axioms SquareShtukaNotes.frobSquare_zero
#print axioms SquareShtukaNotes.exists_actSquare
#print axioms SquareShtukaNotes.fst_leg₁
#print axioms SquareShtukaNotes.fst_leg₂
#print axioms SquareShtukaNotes.frob_fixed_of_partial
#print axioms SquareShtukaNotes.frob_fixed_of_partial_square
#print axioms SquareShtukaNotes.not_exists_partial_frobSquare
#print axioms SquareShtukaNotes.exists_frobSquare_ne_id
#print axioms SquareShtukaNotes.exists_squareLeg_ne
#print axioms SquareShtukaNotes.exists_squareLeg_ne'
#print axioms SquareShtukaNotes.act_eq_of_fst_eq_snd
#print axioms SquareShtukaNotes.grandSquare
#print axioms SquareShtukaNotes.frobSquare_thetaSquare
#print axioms SquareShtukaNotes.exists_thetaSquare_moved
