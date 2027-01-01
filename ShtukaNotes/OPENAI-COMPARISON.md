# The synthetic product in OpenAI's Lean release beside `Grand.Sht`

Compared by reading only. Both trees pin Lean v4.34.1, but they are separate projects with separate
libraries; nothing here was built together and no statement below is Lean-checked.

- OpenAI: `openai/math` at commit `0364b3e06d1c` (the commit on Sutherland's page
  https://math.mit.edu/~drew/full-bsd, "All 88 checks passed", page dated 2026-12-29 06:46 UTC).
  Paths below are under `lean/OAI/NumberTheory/BirchSwinnertonDyer/`.
- gln: `constantterm/gln` at `9924a353`. Paths below are under `GaussianModel/AllRanks/`.

A later OpenAI release is read on another page: the last sections of `COMPARISON.md` are about the "arithmetic tensor
curve" series at commit `a2bbc6fd`, with Lean under `lean/OAI/NumberTheory/Langlands/`, for which Sutherland has a
separate page, https://math.mit.edu/~drew/arithmetic-tensor-curve . This page is only about the release at
`0364b3e06d1c` (the family with Lean under `lean/OAI/NumberTheory/BirchSwinnertonDyer/`, on Sutherland's `full-bsd`
page). Whether the product family of the later release continues the "synthetic product" described here was not
checked.

| | OpenAI (`BSDSpec/SAC/`) | gln (`Grand`) |
|---|---|---|
| Base (one factor) | Labels of one axis: `Label := Place Qbar ⊕ Time`, with `Time := ℝ × Gal(Qbar/ℚ)` (`Poles.lean:55-57`). A factor is never a space: it is a functor `W : Pole ⥤ C` of "sections with pole bound B" into an abelian monoidal category with a real-valued length (`StatementsSACSections.lean:22, 92-109`). | A field-like object `L : Lin` with `[World L] [Arith L]`, and the leg field `legField L n` (`ShtukaField/Cone/Cover.lean:99`). |
| Product | Not an object. A divisor on n axes is `Divisor n := (Fin n → Pole) × (Edge n → Seam)` (`StatementsSACRiemannRoch.lean:18`); the product appears only as tensor products `W.obj A ⊗ W.obj B` and complexes `R n : Divisor n ⥤ CochainComplex (Ind C) ℤ` (`StatementsSACRiemannRoch.lean:58-70`). | One object: `Sht W n := (universal W n).lin`, whose inclusion has range the invariants of a generic point's ultrapower field (`ShtukaField/Defs.lean:95-108`). |
| Frobenius | No Frobenius map. Its place is taken by the time coordinate: a seam is a thickness function on `Time`, i.e. on translates `t₁ − t₂ = t` of the diagonal, labelled by a Galois element (`Poles.lean:105-119`). | A real one-parameter flow `frob L ξ` on subobjects, with `flow_leg₁ : flow _ n ξ (leg₁ L n Z) = leg₁ L n (frob L ξ Z)` (`ShtukaField/Legs.lean:37`). |
| Graph / legs | Vanishing along a translated diagonal is a joint kernel in `W.obj A ⊗ W.obj B`, cut out by tests whose time difference is `t = u.1 − v.1` and Galois label `u.2 * v.2⁻¹` (`StatementsSACSections.lean:120-131`). No legs, no bundle. | Two partial field embeddings `leg₁`, `leg₂ : PartialFieldEmb (legField L n) (Sht (matrices L) n)` (`ShtukaField/Legs.lean:21-23`); `leg₂` has values `frob L (density x.g).log Z` (`Legs.lean:29`). |
| Group action | `Gal(Qbar/ℚ)` enters as the label on time and on bands (`Poles.lean:62-70`); no adelic group acts. | `act g` for `g ∈ linearGL n ⊂ GL (Fin n) 𝔸` (`ShtukaField/Defs.lean:225`, `RestrictionOfScalars/Defs.lean:137`); it fixes `leg₁` and moves `leg₂` by `frob L (absDet g).log` (`Legs.lean:43-47`). |

## Could a map between them be stated?

Not directly. The two sides do not live in the same kind of universe: OpenAI's side is a functor from
pole bounds to an abstract abelian category, quantified over all such categories satisfying its rules;
gln's side is a single field-like object with embeddings. What the two share is a real parameter playing
the part of Frobenius: OpenAI's translate `t` of the diagonal, and gln's `ξ` in `frob L ξ` (with
`ξ = log density` on the second leg). A statement relating them would have to produce, from `Sht` and its
two legs, a section functor `Pole ⥤ C` and show that "second leg = first leg moved by `frob ξ`"
corresponds to vanishing on the translate `t = ξ`. Neither release contains such a construction.

## The one file in the OpenAI tree that names a shtuka

`BSD/P3/Timepiece/Recognition/Tangent/Lang.lean` ("One-dimensional shtuka in formal series"): power
series over a characteristic-p field with the coefficientwise q-Frobenius `wind := map (tau p m)`
(lines 52-58). It is a local function-field object and is not the synthetic product. A search of all
20,813 Lean files under `BirchSwinnertonDyer/` found no other occurrence of the word.

`OAI/AlgebraicGeometry/FunctionFieldBSD/FrobeniusGraphDetection/` (29 files) is, by its path, about
function fields; it was not read.

This page was written by AI models (Claude). No number theorist has read it. It is not by, and not
endorsed by, the authors of either library.
