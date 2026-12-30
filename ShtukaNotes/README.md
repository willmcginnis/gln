# Notes on the shtuka-named objects in this library

Lean files of notes, written against commit 9924a353 (Lean 4.34.1), and pages about them. The Lean files
are not Lake targets. `SimpleDatum.lean` and `ShtukaConditionGeneral.lean` import
`Results.Clauses.Shtukas.SlidingLegs` (pull requests 174 and 175), so that file has to be present. From
the repository root, build the modules the notes import, then check a file:

    lake build GaussianModel.AllRanks.Defs.Shtukas GaussianModel.AllRanks.Limit.ToricClasses.TubeGreenFunction GaussianModel.AllRanks.ShtukaField.Legs GaussianModel.Arakelov.Statement.Hodge GaussianModel.Arakelov.Statement.ZerosAndHeights GaussianModel.ArthurParameters.AmbientVariety.Defs GaussianModel.ArthurParameters.AmbientVariety.Display.Defs GaussianModel.FormsAsCovers.Statement GaussianModel.Foundations.Main GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.Main GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodes GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.FundamentalExactSequence GaussianModel.Varieties.Statement Motives.AbelianVarieties.Model.Matrix.AverageStep Motives.AbelianVarieties.Shtukas.Chart.BetaFlags Motives.AbelianVarieties.Shtukas.Chart.ReadingPartitions Motives.AbelianVarieties.Shtukas.Model.Defs Motives.AbelianVarieties.Shtukas.Scaling.Defs Motives.AbelianVarieties.Shtukas.Statement.RepresentationHasShtuka Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement Results.Clauses.Defs.Shtuka Results.Clauses.RuledForms.PairingOfGraphs Results.Clauses.Shtukas.OverIntegers Results.Clauses.Shtukas.SlidingLegs
    lake env lean ShtukaNotes/<file>.lean

On 2026-12-30 that build line completed and every Lean file here then compiled with `lake env lean`.
Each file that proves something ends with `#print axioms` lines. No theorem uses an axiom other than
`propext`, `Classical.choice`, `Quot.sound`, and there is no `sorry`. Four files only check that
declarations exist under the cited names: `AnalogueRows.lean`, `Row08_ShtukaDefinitions.lean`,
`Row09_TwoLeggedField.lean`, `Row15_LocalLanglands.lean`.

The Lean and its comments were written by AI models (Claude). No number theorist has read them.
They are not by, and not endorsed by, the author of the library. Some file headers use working labels
("round 2", "direction (A)", "item 4") from the order in which the files were written; the tables below
say what each file proves. `DerivedFlagsClosed.lean` mentions an earlier draft, `DerivedFlags.lean`,
which is not in this folder and is not needed.

## The leg scaffold, the intersection numbers, and one remark on the lattice statement

| File | What is proved |
| --- | --- |
| `SimpleDatum.lean` | For `α ≠ 0` and `b < a`: `FramedDatum.simple g α b a` satisfies `IsSimple`, and its bar satisfies `ShtukaCondition` for every dense subgroup, with legs `![b, a]`. |
| `ShtukaConditionGeneral.lean` | Every band function satisfies `ShtukaCondition`, for every dense subgroup, when its legs are listed in strictly increasing order with their own nonzero types. For subgroup `⊤`, the zero function satisfies it with no legs, whereas a bar with `α ≠ 0` and `b < a` fails with no legs. |
| `NonzeroShtukaNumbers.lean` | No chain in the tube has value zero. For every `Y : Grand.Shtukas n`, `Y.numbers.num ≠ 0`. |
| `ModuleStructureForced.lean` | Any two `ℤ_[ℓ]`-module structures on `V` compatible with its `ℚ_[ℓ]`-structure act identically, so that argument of `RepresentationHasShtuka` carries no lattice. |

## The two legs of `Grand.Sht`

Both files assume `[World L] [Arith L] [HasField n] [NeZero n]`.

| File | What is proved |
| --- | --- |
| `LegRelation.lean` | For `Z` in `legField L n` and a generic point `x`: `x.emb (leg₁ Z)` is the diagonal `udiag x.𝒰 L Z`, and `x.emb (leg₂ Z)` is the ultralimit over the point's coordinates of `frob L (log (density g)) Z`. `Sht.act g` fixes `leg₁ Z` for every `g`; for `g ∈ linearGL n` it sends `leg₂ Z` to `leg₂ (frob L (log |det g|) Z)`, and flowing by `-log |det g|` afterwards returns `leg₂ Z`. Each leg is injective on `legField L n`. The legs agree on constants. If `leg₁ Z = leg₂ Z`, then `frob L (log |det g|) Z = Z` for every `g ∈ linearGL n`. If `leg₁ Z` is a constant, so is `Z`. `Sht.const` is injective. |
| `LegsDiffer.lean` | Some `Z : L.Sub Unit` in `legField L n` has `leg₁ Z ≠ leg₂ Z`. Some `Z : L.Sub Unit` in `legField L n` is not a constant, and its `leg₁ Z` is not `Sht.const C` for any `C`. The witness is a member of the library's theta family, which `frob L u` translates by `u`. |

## The lattice statement at zero height

These files are about a `HeightedPlaceSystem W`. None of them shows that a `W` satisfying `In` with
`W.ht` identically zero exists, or that it does not. See item 1 of `OPEN-ITEMS.md`.

| File | What is proved |
| --- | --- |
| `ZeroHeight.lean` | For flags on finite nonempty domains whose steps all have height zero, fibre `Same` and `pairing` agree with their generic counterparts for every choice of places and depths. If `ht ≡ 0`, `W.Low y s` holds for every such flag family and every `s`. |
| `DerivedFlagsClosed.lean` | For flags on finite nonempty domains: having every step of height zero is preserved by `move` and `oplus`, and holds for chart flags, `whole`, `0`, the quotient flags `W.quot D` (`D` an additive subgroup of a finite group) and the coefficient flags `W.β R n t` (when `Res R R n` is finite). For finitely generated modules `M`, `M'` over an adic ring `R`, and box families all of whose flags are zero-height: fibre and generic `IsLattice`, `Bdd` and `Vec` agree, and `W.LowLattice Y s` gives `(W.fibre I ω Δ).IsLattice Y`. If `W.ht` is zero on every element, those hold for all boxes (`comparisons_of_ht_zero`, `value_of_low_of_ht_zero`). |
| `ZeroHeightIn.lean` | For `I : W.In S`: `W.ht X = 0` iff `Neutral (I.sub X)`, so `W.ht` is identically zero iff every `I.sub X` is neutral. The image of `sub` contains `Theta.Mx.Avg.core A V u (fun a => I.sub a)` for every finite `A`, divisors `V` and real `u`. If `W.ht` is identically zero, every such core is neutral; one non-neutral core gives a `Q` with `W.ht Q ≠ 0`. The same two statements for the steps of `Z.hn` on a simple family of flags. |
| `ZeroHeightObstruction.lean` | Replacing `ht` by 0 in `W` and keeping every other field gives a `HeightedPlaceSystem` exactly when three conditions named in the file hold (`exists_zeroed_iff`); they hold when `W.ht` is already identically zero. Given `I : W.In S`, the zeroed system has an `In` structure with the same `sub` iff `W.ht` was already identically zero (`zeroed_in_iff`); in the proof every field of `In` is reused except `ht_eq`. If `W.ht` is identically zero: every reduction is injective on the elements and on the flags of a finite nonempty domain, and under `Scaling.TheoremC W`, with the hypotheses listed in `theoremC_global`, `Scaling.horizontal W w C (p * s) ((W.frob ω)⁻¹ * σ) = Scaling.horizontal W w C s σ`. Three contrapositive criteria, each giving `∃ Ω X, W.ht X ≠ 0`. |
| `ZeroHeightRound3.lean` | About `Theta.Mx.Avg.core A V u U` with nonnegative, pairwise disjoint divisors `V a`. Put `phi Y := u * rk Y - ∑ a ∈ A, (rk Y - rk (U a ⊓ Y)) * ddeg (V a)`. `phi` is supermodular. If the marks `U a` and the core are neutral, the core maximises `phi` over all neutral `Y` (`core_maximizes`). For neutral marks, if some sheaf `G ≤ marked A V U` has `phi Y < u * rk (sat G) - height G` for every neutral `Y`, the core is not neutral (`not_neutral_core_of_gain`); for marks `I.sub a` with `I : W.In S` this gives `∃ Ω' X, W.ht X ≠ 0` (`exists_ht_ne_zero_of_gain`). For neutral marks, a sheaf `G ≤ marked A V U` whose saturation is independent of every mark has `u * rk (sat G) - height G ≤ max 0 (u - ∑ a ∈ A, (1 - rk (U a)) * ddeg (V a))` (`no_gain_of_indep'`); `no_gain_off_sites` is the case of a saturation supported off the sites of an embedding. An element of the image of `sub` supported off the sites is `⊥` or `⊤`. The core is fixed by every automorphism fixing the marks. Forms of the three criteria that name the pair or flag carrying the nonzero height. A comment in the file says the library's kernel and code objects are supported off the sites; that is by reading and is not proved there. |

## An attempt to put Definition 2.5 on one object

`CANDIDATE.md` describes these three files. Every structure they define is this folder's own, not the
library's and not Scholze's. No term of `AbsoluteShtukaCandidate` is constructed.

| File | What it contains |
| --- | --- |
| `Candidate.lean` | Our structures `PartialShtuka`, `AbsoluteShtukaCandidate`, `GrandCompletion`, `LatticeShtuka`. `grandPartial`: the two legs of `Grand.Sht` with the library's flows form a `PartialShtuka`. `latticeCandidate`: a `LatticeShtuka` from a hypothesis `RepresentationHasShtuka W` and that statement's hypotheses on `ρ`. `LatticeShtuka.frobenius_iso`: the `frobenius` field of `ShtukaOf`, restated. `LatticeShtuka.tr_ne_zero`: for `V` finite-dimensional and nontrivial, the trace form is not zero. |
| `LocalGlue.lean` | For the library's local `Ambient.Shtuka`: with `T = ∅` the Frobenius condition has no modification; the central matrix `wt` of the modification has determinant the uniformiser to the power `T.card`, and `incl T A A'` has determinant `det A * ϖ ^ T.card * det A'`; a term `standard` exists for every `T` with `T.card ≤ m`. Our container `GlobalFamily`, with three assumed compatibility fields, and its two constructors. |
| `FlowBundles.lean` | Our `LegBundle`, `twist`, `defect`, `IsFixed` on the base of `Grand.Sht`. The twist multiplies height by `exp ξ`; a bundle is fixed iff it is neutral; some theta bundle is not fixed; `theta_defect_le` restates the library's `Theta.congruent` as a bound at the primes. |

## Files for the wish-list page

`WISHLIST.md` lists these ten files and what each establishes: `Row01_FrobeniusFlow.lean`,
`Row01_AllPrimes.lean`, `Row07_ClassFieldTheoryOverQ.lean`, `Row07_NumberFieldReciprocity.lean`,
`Row07_Closed.lean`, `Row08_ShtukaDefinitions.lean`, `Row09_TwoLeggedField.lean`,
`Row15_LocalLanglands.lean`, `Row16_18_FormsAndLabelGroups.lean`, `AnalogueRows.lean`.

## Pages

By reading and by measurement, not by proof, except where a page cites a Lean file:

- `DEPENDENCIES.md` and `dependencies.tsv`: for each of the 29 `Results.*` theorems, which of these
  objects one pass over the kernel export detected in its dependency closure.
- `COMPARISON.md`: the four shtuka-named objects set against the ingredients of Scholze's Definition 2.5.
- `CANDIDATE.md`: the attempt to put the clauses of Definition 2.5 on one object.
- `WISHLIST.md`: the properties Scholze's notes ask of shtukas over Spec(Z), each set against the
  nearest statement of this library.
- `OPENAI-COMPARISON.md`: the synthetic product in OpenAI's Lean release beside `Grand.Sht`, by reading only.
- `OPEN-ITEMS.md`: the questions these notes have asked and where each stands.

Not proved: whether a `HeightedPlaceSystem` satisfying `In` can have zero height. Nothing here says
any statement of the library is vacuous, nothing here is a definition of absolute shtukas, and
nothing here bears on whether the main results are correct.
