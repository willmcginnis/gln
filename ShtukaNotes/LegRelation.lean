import GaussianModel.AllRanks.ShtukaField.Legs

/-!
How the two legs of `Grand.Sht` are related: at every generic far point the second leg is the first
leg followed by the flow `frob` at time `log (density g)`; the Hecke action fixes the first leg and
moves the second by `frob (log |det g|)`; the legs agree on constants and can agree on `Z` only if
`Z` is fixed by `frob (log |det g|)` for all `g ∈ linearGL n`; `Sht.const` and both legs are injective.

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[World L]` `[Arith L]` `[HasField n]` `[NeZero n]` `[Finite ι]`.
-/

noncomputable section
namespace ShtukaLegNotes
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far
open GaussianFoundations.Integers (constants)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι] {Z Z' : L.Sub ι}

/-- (a) First leg at a generic far point: the diagonal copy of `Z`. -/
theorem emb_leg₁ (h : legField L n Z) (x : GenericPoint (matrices L) n) :
    x.emb (Sht.leg₁ L n Z) = udiag x.𝒰 L Z := by
  rw [(Sht.hasValues_leg₁ n h).emb_eq, ulim_const_eq_ultrapowerDiagonal]

/-- (a) Second leg at a generic far point: the ultralimit of `frob (log (density gᵢ)) Z`. -/
theorem emb_leg₂ (h : legField L n Z) (x : GenericPoint (matrices L) n) :
    x.emb (Sht.leg₂ L n Z) = ulim x.𝒰 fun i => frob L (density (x.pt i).g).log Z :=
  (Sht.hasValues_leg₂ n h).emb_eq x

/-- (b) Hecke fixes the first leg (any `g`). -/
theorem act_leg₁ (h : legField L n Z) (g : GL (Fin n) 𝔸) :
    Sht.act _ g (Sht.leg₁ L n Z) = Sht.leg₁ L n Z := Sht.act_leg₁ h g

/-- (b) Hecke moves the second leg by `frob (log |det g|)`, for `g ∈ linearGL n`. -/
theorem act_leg₂ (h : legField L n Z) {g : GL (Fin n) 𝔸} (m : g ∈ linearGL n) :
    Sht.act _ g (Sht.leg₂ L n Z) = Sht.leg₂ L n (frob L (absDet g).log Z) := Sht.act_leg₂ h m

/-- The second leg is invariant under Hecke twisted back by the flow. -/
theorem flow_act_leg₂ (h : legField L n Z) {g : GL (Fin n) 𝔸} (m : g ∈ linearGL n) :
    Sht.flow _ n (-(absDet g).log) (Sht.act _ g (Sht.leg₂ L n Z)) = Sht.leg₂ L n Z := by
  rw [Sht.act_leg₂ h m, Sht.flow_leg₂ (legField_frob h _), ← (closedFlow L).add _ _ (legField_le_closure L n h)]
  simp [(closedFlow L).zero (legField_le_closure L n h)]

theorem leg₁_inj (h : legField L n Z) (h' : legField L n Z') : Sht.leg₁ L n Z = Sht.leg₁ L n Z' ↔ Z = Z' :=
  (Sht.leg₁ L n).toPartialRankEmbedding.eq_iff h h'

theorem leg₂_inj (h : legField L n Z) (h' : legField L n Z') : Sht.leg₂ L n Z = Sht.leg₂ L n Z' ↔ Z = Z' :=
  (Sht.leg₂ L n).toPartialRankEmbedding.eq_iff h h'

/-- The legs agree on constants. -/
theorem leg₁_eq_leg₂_const (C : (Const L).Sub ι) :
    Sht.leg₁ L n ((constants L).incl C) = Sht.leg₂ L n ((constants L).incl C) := by
  rw [Sht.leg₁_const, Sht.leg₂_const]

/-- If the legs agree at `Z`, then `Z` is fixed by `frob (log |det g|)` for every `g ∈ linearGL n`. -/
theorem frob_eq_of_leg₁_eq_leg₂ (h : legField L n Z) (e : Sht.leg₁ L n Z = Sht.leg₂ L n Z)
    {g : GL (Fin n) 𝔸} (m : g ∈ linearGL n) : frob L (absDet g).log Z = Z := by
  have a := Sht.act_leg₂ h m
  rw [← e, Sht.act_leg₁ h g, e] at a
  exact ((leg₂_inj h (legField_frob h _)).1 a).symm

/-- A first leg is a constant only when `Z` is a constant. -/
theorem eq_const_of_leg₁_eq_const (h : legField L n Z) (C : (Const L).Sub ι)
    (e : Sht.leg₁ L n Z = Sht.const _ n C) : Z = (constants L).incl C :=
  (leg₁_inj h (legField_const C)).1 (e.trans (Sht.leg₁_const C).symm)

end ShtukaLegNotes

section
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix Far
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] {ι : Type} [Finite ι]
/-- `Sht.const` is injective. -/
theorem ShtukaLegNotes.const_inj (C C' : (Const L).Sub ι) : Sht.const W n C = Sht.const W n C' ↔ C = C' :=
  (Sht.const W n).isometry.injective.eq_iff
end

#print axioms ShtukaLegNotes.emb_leg₁
#print axioms ShtukaLegNotes.emb_leg₂
#print axioms ShtukaLegNotes.act_leg₁
#print axioms ShtukaLegNotes.act_leg₂
#print axioms ShtukaLegNotes.flow_act_leg₂
#print axioms ShtukaLegNotes.leg₁_inj
#print axioms ShtukaLegNotes.leg₂_inj
#print axioms ShtukaLegNotes.leg₁_eq_leg₂_const
#print axioms ShtukaLegNotes.frob_eq_of_leg₁_eq_leg₂
#print axioms ShtukaLegNotes.eq_const_of_leg₁_eq_const
#print axioms ShtukaLegNotes.const_inj
