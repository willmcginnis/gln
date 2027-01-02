# Notes on the shtuka-named objects in this library

Lean files of notes, written against commit 9924a353 (Lean 4.34.1), and pages about them. The Lean files
are not Lake targets. `SimpleDatum.lean` and `ShtukaConditionGeneral.lean` import
`Results.Clauses.Shtukas.SlidingLegs` (pull requests 174 and 175), so that file has to be present. From
the repository root, build the modules the notes import, then check a file:

    lake build GaussianModel.AllRanks.Defs.Shtukas GaussianModel.AllRanks.Descent.GenericLine GaussianModel.AllRanks.Limit.ToricClasses.TubeGreenFunction GaussianModel.AllRanks.ShtukaField.Legs GaussianModel.Arakelov.Statement.Hodge GaussianModel.Arakelov.Statement.ZerosAndHeights GaussianModel.ArthurParameters.AmbientVariety.Defs GaussianModel.ArthurParameters.AmbientVariety.Display.Defs GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.Defs GaussianModel.FormsAsCovers.ShtukaSquare.Density.Square GaussianModel.FormsAsCovers.ShtukaSquare.Density.FarCycles GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Main GaussianModel.AllRanks.ShtukaLowerBound.Main GaussianModel.FormsAsCovers.Statement GaussianModel.Foundations.Main GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.Main GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodes GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.FundamentalExactSequence GaussianModel.Varieties.Statement Motives.AbelianVarieties.Model.Matrix.AverageStep Motives.AbelianVarieties.Shtukas.Basic.Places Motives.AbelianVarieties.Shtukas.Chart.BetaFlags Motives.AbelianVarieties.Shtukas.Chart.ReadingPartitions Motives.AbelianVarieties.Shtukas.Model.Defs Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps Motives.AbelianVarieties.Shtukas.Scaling.Defs Motives.AbelianVarieties.Shtukas.Statement.RepresentationHasShtuka Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement Results.Clauses.Defs.Shtuka Results.Clauses.RuledForms.PairingOfGraphs Results.Clauses.Shtukas.OverIntegers Results.Clauses.Shtukas.SlidingLegs GaussianModel.AllRanks.Growth.DensePoints GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Involution GaussianModel.MaassForms.RichFields.CompositumEmbedding Motives.AbelianVarieties.Model.Main Motives.AbelianVarieties.Shtukas.Average.Main Motives.AbelianVarieties.Shtukas.Chart.Nakayama Motives.AbelianVarieties.Shtukas.Chart.ShortAverage Motives.AbelianVarieties.Shtukas.Galois.Frobenius Motives.AbelianVarieties.Shtukas.Galois.Main Motives.AbelianVarieties.Shtukas.Noise.Main Motives.AbelianVarieties.Shtukas.Shtuka.Main Motives.AbelianVarieties.Shtukas.State.Main Motives.AbelianVarieties.Weights.NumberField.GaloisGroup Reciprocity.FontaineMazur.EllipticCurves.GoodReduction Reciprocity.FontaineMazur.EllipticCurves.TateModule
    lake env lean ShtukaNotes/<file>.lean

**Convention.** Prose here summarises; the Lean statement is authoritative. Each summary names the non-instance
hypotheses of the theorem it describes. Instance arguments (`[World L]`, `[Arith L]`, `[HasField n]`, `[NeZero n]`,
`[Tensor Ω]`, `[Complete Ω]`, …) are listed once per file in its header or `variable` line and are not repeated in
every sentence.

On 2026-12-31 that build line completed and every Lean file here then compiled with `lake env lean`.
Each file that proves something ends with `#print axioms` lines. No theorem uses an axiom other than
`propext`, `Classical.choice`, `Quot.sound`, and there is no `sorry`. Four files only check that
declarations exist under the cited names: `AnalogueRows.lean`, `Row08_ShtukaDefinitions.lean`,
`Row09_TwoLeggedField.lean`, `Row15_LocalLanglands.lean`.

Added 2027-01-01: nine top-level files (`LegHeightNoGo.lean`, `LegHeightFar.lean`, `LegHeightBoth.lean`,
`LegHeightDegrees.lean`, `FrobeniusAgreementRigid.lean`, `LegsAgreeOnConstants.lean`, `LegsRankOne.lean`,
`LegsToOne.lean`, `LegsBase.lean`) and `Contributed/ours-on-top/TwoFlows.lean`. They were not compiled through the
build line above. Most library modules they import are covered by that build line. Three are not, and with the modules
those need were compiled here unmodified, one at a time with `lean -o`:
`GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Faithful`, `GaussianModel.FormsAsCovers.Cover.ClassField.Abelian`,
`GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Legs.Defs`. Unlike the earlier files, some of the new ones import
other files of this folder under the names `ShtukaNotes.<file>` (`LegHeightNoGo`, `LegHeightFar`, `FlowBundles`,
`LegsProduct`, `RankOne`, `LegsRankOne`): compile the imported file first with `lean -o`, so that Lean finds
`ShtukaNotes/<file>.olean` on `LEAN_PATH`. Here `FlowBundles`, `LegsProduct` and `RankOne` were compiled for that purpose
with `-DsynthInstance.maxHeartbeats=400000`, and the nine new files with no option. Each new file ends with
`#print axioms` lines; every report lists only the three axioms above, and there is no `sorry`. Who compiled them: each
was compiled here in an automated run when it was written and once more when this version of the folder was assembled;
the eight that are posted upstream (all but `LegsBase.lean`) were also compiled by us from the text of
the posts. `LegsProduct.lean` differs from the previous version of this folder in two sentences of its header comment
that said "not decided"; it was recompiled.

Added later on 2027-01-01: `SiteLawSaturated.lean`, the 33-line file posted in our reply on upstream issue 238
(https://github.com/constantterm/gln/issues/238#issuecomment-8275914399 ). It is byte-identical to the posted text, imports one library
module (`GaussianModel.Foundations.Sheaves.Basic`), was compiled here with no option, and ends with three
`#print axioms` lines; each report lists only the three axioms above, and there is no `sorry`.

Added later still on 2027-01-01, after replies on upstream issues 277, 289 and 290: `Contributed/itzikgolo-GLN-ATC-Bridges/`
(13 Lean modules of itzikgolo, unmodified) and three files of ours in `Contributed/ours-on-top/` (`ThetaReturn.lean`,
`MarkedLegs.lean`, `GapConj.lean`), each byte-identical to the Lean block in our reply on the matching issue.
`CONTRIBUTED.md` and `Contributed/ours-on-top/README.md` say what was compiled, by which runs and with which options.

Added after that on 2027-01-01, in `Contributed/ours-on-top/`: `OnePrime.lean` and `LocalCompare.lean` (joint tests
with OpenAI's Lean; `COMPARISON.md`), and `Galois277.lean`: for Galois base fields with any number of infinite places,
in every rank, `legGen L n X ↔ NormOneFixed L n X` (`legGen_iff_normOneFixed_galois`), compiled here following
itzikgolo's written proof step by step; we found no error in it. `LegsToOne.lean` below is the one-place case, and
skippyssk's proof (added 2027-01-02, below) covers every number field.

Added last on 2027-01-01: `SqTwoFactor.lean` at the top level (the library's square of a cover field is a `TwoFactor`
in the sense of upstream issue 290, over that cover field; with no hypothesis for cover fields that have the
library's `IsCover`, and with one field taken as a hypothesis in general; it imports two library modules,
`GaussianModel.FormsAsCovers.FibrePowers.Cover.Heights` and
`GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.OneLeg`, which the build line below does not
cover, and was compiled here twice in this form with `-DautoImplicit=false -DsynthInstance.maxHeartbeats=400000`: no
errors, five axiom reports, the three axioms above), and in `Contributed/ours-on-top/` two files not written by us,
`WittCompare.lean` and `WittRound2.lean` (GPT-6 Astra through the Codex CLI, at our request; a comparison of the
library's local Witt vectors with Mathlib's in residue degree one). `COMPARISON.md` describes all three, with the
reading guides by M. O. Rubinstein's project that pointed us to the square. The same page now states precisely what
`Grand.Sht` has by way of Frobenius: the library's `Sht.frobenius` is the flow sampled at the multiples of one time.

Added in a further batch on 2027-01-01, after a comment by jaradfor on upstream issue 238, in
`Contributed/ours-on-top/`: `ZeroHeightReductions.lean` and `AgreeThenSeparate.lean`, on when two objects have equal
reductions. `CONTRIBUTED.md` states what they prove and whose argument it is, `Contributed/ours-on-top/README.md` how
they were compiled, and item 17 of `OPEN-ITEMS.md` what is left open. The same batch records that manuel-84 has
put the seven carried modules under Apache-2.0.

Added on 2027-01-02 (UTC), after a comment by skippyssk on upstream issue 277: `Contributed/skippyssk-GLN-277/`, two Lean
files, unmodified, which prove `legGen L n X ↔ NormOneFixed L n X` for every number field in every rank, so item 15 of
`OPEN-ITEMS.md` is answered. At the top level, `PositivityOne.lean`, on the positivity clause of the shtuka headline
(three axiom reports, the three axioms above; compiled here with `-DautoImplicit=false`; it imports
`Motives.AbelianVarieties.MainTheorems`, which the build line above does not cover: add that module to it). Three files of other people that these pages had as untested or not
compiled, or did not have, were compiled here: itzikgolo's library test with its `headline_image` theorem,
Anuja-Khatri's `FrameAuditHeadline.lean` and RygtmproAI's `Reconstruction.lean` (`CONTRIBUTED.md`, which also has new
entries for work that is linked and not carried). In `COMPARISON.md` and `WISHLIST.md` several verdicts changed: where
something of another kind stands in for a leg, a bundle, a Frobenius or a local system, the verdict is now "analogue";
the legs of the local objects and the local moduli spaces are rated "partly".

Added later on 2027-01-02, by reading only: in `COMPARISON.md`, which clauses of `ShtukaOf` the library's proof takes from
`IsShtuka`, and what the library's condition `AreFrobenius` asks of elements at the places of a number field; in `CONTRIBUTED.md`, Przemyslaw Chojecki's arithmetic Frobenius
modules against Definition 2.5. Compiled here on the same day: the 17 Lean modules of jaradfor's local chart (`CONTRIBUTED.md`).

**Read again by other programs.** Each of the 58 Lean files at the top level of this folder and in
`Contributed/ours-on-top/` was replayed in Lean's own kernel with `leanchecker`, without an error. For the 30 files named
below, the theorems of the file were also exported with `lean4export`, together with every declaration that they use, and
read by three other checkers: nanoda, con-leche, and con-ron. All three accepted every export. The other 28 files were
only replayed. An acceptance concerns the proofs; it does not say that a statement means what its summary here says. The
30 files are
`AgreeThenSeparate`, `BaseNonzero`, `DerivedFlagsClosed`, `FrobeniusAgreementRigid`, `Galois277`, `LegHeightDegrees`,
`LegHeightFar`, `LegHeightNoGo`, `LegRelation`, `LegsAgreeOnConstants`, `LegsDiffer`, `LegsProduct`, `LegsRankOne`,
`LegsToOne`, `MarkedLegs`, `ModuleStructureForced`, `Moved`, `NonzeroShtukaNumbers`, `PartialFrobenius`,
`PositivityOne`, `RankOne`, `ShtukaConditionGeneral`, `SiteLawSaturated`, `SqTwoFactor`, `ThetaReturn`, `TwoFlows`,
`ZeroHeight`, `ZeroHeightCurve`, `ZeroHeightM84`, and `ZeroHeightReductions`.

The Lean and its comments were written by AI models (Claude). No number theorist has read them.
Will McGinnis, whose folder this is, does not claim to be an expert. Expert opinion, direction, bug reports, and pointers
are very welcome, for example as an issue at https://github.com/willmcginnis/shtukas-over-z/issues , and are worked in as
soon as possible.
These paragraphs are about the files at the top level of this folder. `Contributed/` holds other people's files, each
folder with its author, source and licence. Two of those files are also carried with one line changed by us, in `patched-by-us/`, and
`ours-on-top/` holds twelve Lean files of ours and two written by another AI model at our request; `CONTRIBUTED.md` records the contributed-file checks, and
`Contributed/ours-on-top/README.md` also records the `OnePrime.lean` and `LocalCompare.lean` joint compiles.
The notes are not by, and not endorsed by, the author of the library. Some file headers use working labels
("round 2", "direction (A)", "item 4") from the order in which the files were written; the tables below
say what each file proves. `DerivedFlagsClosed.lean` mentions an earlier draft, `DerivedFlags.lean`,
which is not in this folder and is not needed.

## The leg scaffold, the intersection numbers, and one remark on the lattice statement

| File | What is proved |
| --- | --- |
| `SimpleDatum.lean` | For `α ≠ 0` and `b < a`: `FramedDatum.simple g α b a` satisfies `IsSimple`, and its bar satisfies `ShtukaCondition` for every dense subgroup, with legs `![b, a]`. |
| `ShtukaConditionGeneral.lean` | Every band function satisfies `ShtukaCondition`, for every dense subgroup, when its legs are listed in strictly increasing order with their own nonzero types. For subgroup `⊤`, the zero function satisfies it with no legs, whereas a bar with `α ≠ 0` and `b < a` fails with no legs. |
| `NonzeroShtukaNumbers.lean` | No chain in the tube has value zero. For every `Y : Grand.Shtukas n`, `Y.numbers.num ≠ 0`. |
| `ModuleStructureForced.lean` | Any two `ℤ_[ℓ]`-module structures on `V` compatible with its `ℚ_[ℓ]`-structure act identically, so that argument of `RepresentationHasShtuka` carries no lattice. The question and the reading that the statement allows the same witnesses for two lattices in one `V` are jaradfor's (upstream issue 167); the Lean is ours. |

## The two legs of `Grand.Sht`

Both files assume `[World L] [Arith L] [HasField n] [NeZero n]`.

| File | What is proved |
| --- | --- |
| `LegRelation.lean` | For `Z` in `legField L n` and a generic point `x`: `x.emb (leg₁ Z)` is the diagonal `udiag x.𝒰 L Z`, and `x.emb (leg₂ Z)` is the ultralimit over the point's coordinates of `frob L (log (density g)) Z`. `Sht.act g` fixes `leg₁ Z` for every `g`; for `g ∈ linearGL n` it sends `leg₂ Z` to `leg₂ (frob L (log |det g|) Z)`, and flowing by `-log |det g|` afterwards returns `leg₂ Z`. Each leg is injective on `legField L n`. The legs agree on constants. If `leg₁ Z = leg₂ Z`, then `frob L (log |det g|) Z = Z` for every `g ∈ linearGL n`. If `leg₁ Z` is a constant, so is `Z`. `Sht.const` is injective. |
| `LegsDiffer.lean` | Some `Z : L.Sub Unit` in `legField L n` has `leg₁ Z ≠ leg₂ Z`. Some `Z : L.Sub Unit` in `legField L n` is not a constant, and its `leg₁ Z` is not `Sht.const C` for any `C`. The witness is a member of the library's theta family, which `frob L u` translates by `u`. |

## More on the two legs (added 2027-01-01)

All nine files assume `[World L] [Arith L] [HasField n]`, and all but `LegsBase.lean` also `[NeZero n]`. `Sht` is
`Sht (matrices L) n`. `legGen`, `LegObj`, `legFst`, `legSnd`, `legFrob` are from `LegsProduct.lean`; `LegBundle`, `twist`,
`defect`, `IsFixed` from `FlowBundles.lean`. `Bdl` is the library's boundedness property.

| File | What is proved |
| --- | --- |
| `LegHeightNoGo.lean` | Some `Z : L.Sub Unit` in the leg field has `Bdl Z` and positive height (`exists_leg_bundle_pos`). No function `H` from the one-site subobjects of `Sht` to the reals has both `H (leg₂ Z) = ht Z` for every `Z` in the leg field with `Bdl Z` and `H (Sht.act g X) = H X` for every `g ∈ linearGL n` and every `X` (`no_act_invariant_leg₂`). The same with `leg₁` and invariance under `Sht.flow` at every time (`no_flow_invariant_leg₁`). In particular no `World` structure on `Sht` has a height with those two properties along the second leg (`no_world_act_invariant_leg₂`). Posted in upstream issue 288. |
| `LegHeightFar.lean` | About the library's `FarHeight (matrices L) n`, an embedding `H.emb` of `Sht` in an object with a `World` structure. If the excess of `H` is a constant `c`: for `Z` in the leg field with `Bdl Z`, `H.emb (leg₂ Z)` is bounded of height `ht Z / c` (`ht_emb_leg₂`), and `X ↦ ht (H.emb X)` is not invariant under `Sht.act g` for `g ∈ linearGL n` (`far_height_not_invariant`). `exists_far_height`: there are such an `H` and a `c ≥ 1` with, for every `Z : L.Sub Unit` in the leg field, `H.emb (leg₁ Z)` neutral and, if `Bdl Z`, `H.emb (leg₂ Z)` bounded of height `ht Z / c`. Posted in upstream issue 288. |
| `LegHeightBoth.lean` | Two real-valued functions on the one-site subobjects of `Sht`; they are bare functions, not `World` structures. `exists_second_leg_height`: some `F` has, for every `Z : L.Sub Unit` in the leg field, `F (leg₁ Z) = 0` and, if `Bdl Z`, `F (leg₂ Z) = ht Z`. `exists_both_legs_height`: some `F` has `F (leg₁ Z) = ht Z` and `F (leg₂ Z) = ht Z` for every `Z` in the leg field with `Bdl Z`; it is built with the library's `mirror`. Posted in upstream issue 288. |
| `LegHeightDegrees.lean` | `farDegrees H`: for a library far height `H`, a `Degrees` structure on `Sht`, pulled back along `H.emb` by the library's `Roots.induced` and `Sht.dense_tame`. Its height is `ht (H.emb X)` (`farDegrees_ht`). For every finite nonempty `ι` some packing `Φ` of `Sht` has `H.emb Φ` bounded of height zero (`farDegrees_exists_packing`). The library's `Invariant` holds for `farDegrees H` (`farDegrees_invariant`). Not proved: the remaining fields of `World` for this structure (`deg_tens`, `slopes_tens`). Posted in upstream issue 288. |
| `FrobeniusAgreementRigid.lean` | In the encoding of `FlowBundles.lean`. A leg bundle `E` with `(E.twist ξ).Z = E.Z` for one `ξ ≠ 0` is fixed (`isFixed_of_twist_eq`). If for one `ξ ≠ 0` the defect `E.defect V ξ` is zero for every divisor `V` outside a finite set, `E` is fixed (`isFixed_of_defect_zero_off_finset`; `not_exists_exact_off_finset` is the same as a non-existence statement). For `c : Nat.Primes → ℝ` with every `c p ≥ 0` and `c` not summable: if for one `ξ ≠ 0` the defect at `c p • div p` is zero for all but finitely many primes `p`, `E` is fixed (`isFixed_of_defect_zero_cofinite`). Posted as upstream issue 289. |
| `LegsAgreeOnConstants.lean` | A member of the library's `intClosure L` that `frob L u` fixes for every `u` is neutral (`neutral_of_frob_fixed`). An `X` of the leg object with `legFrob L n u X = X` for every `u` is the image of a constant (`fixed_is_constant`). `legFst L n X = legSnd L n X` iff `X` is the image of a constant (`agree_iff_constant`). This decides what `LegsProduct.lean` left open about where the two legs agree. Posted in a comment on upstream issue 277. |
| `LegsRankOne.lean` | Every `g ∈ linearGL n` with `log \|det g\| = 0` fixes every element of `legGen L n` (`act_eq_of_legGen`). `NormOneFixed L n X`, ours: `X` is a leg function and every such `g` fixes it; `legGen L n X` implies it (`normOneFixed_of_legGen`). If `frank n = 1`, `legGen L n ≠ legFunctions (matrices L) n` (`legGen_ne_legFunctions`): the element that is `-1` at the real place and `1` at the finite places has `\|det\| = 1` and is not the identity, so the library's `Trivial.eq_one` gives something it moves, and for `frank n = 1` everything is a leg function (`RankOne.lean`). Posted in a comment on upstream issue 277. |
| `LegsToOne.lean` | The library's `toOne` carries an `X` with `NormOneFixed L n X` into `radial L n`, with no hypothesis on the places (`radial_toOne`). If `Fld n` has a single infinite place (`[Subsingleton (NumberField.InfinitePlace (Fld n))]`): `legGen L n X ↔ NormOneFixed L n X`, in every rank (`legGen_iff_normOneFixed`); the hypothesis is used through the library's `radial_le`. The file does not treat more than one infinite place; `Contributed/skippyssk-GLN-277/NonGalois277.lean` proves the same for every number field. Posted in a comment on upstream issue 277. |
| `LegsBase.lean` | The case `base n` of the previous row by a second route (`radial_of_fixed`, then `radial_le`): if `Fld n` has a single infinite place, `legGen L (base n) X ↔ NormOneFixed L (base n) X` for `X` in the rank-one shtuka (`legGen_iff_normOneFixed` in the namespace `LegsBase`). Not posted upstream. |

## The lattice statement at zero height

Except for `SiteLawSaturated.lean`, which concerns the ambient sheaf lattice, and `PositivityOne.lean`, which concerns the
positivity clause, these files are about a
`HeightedPlaceSystem W`. `ZeroHeightCurve.lean` shows that `W.ht` is not identically zero when
`RepresentationHasShtuka W` holds (under `[StateTheory] [ElementFunctorNoiseTheory]`), or when `W` has `HasScaling`
(there neither class is a hypothesis). None of them decides whether a `W`
satisfying `In` alone can have `W.ht` identically zero. Third-party files compiled here and carried under `Contributed/` do:
it cannot for sites over a `Base`, and it can in general (item 1 of `OPEN-ITEMS.md`, `CONTRIBUTED.md`).

| File | What is proved |
| --- | --- |
| `ZeroHeight.lean` | For flags on finite nonempty domains whose steps all have height zero, fibre `Same` and `pairing` agree with their generic counterparts for every choice of places and depths. If `ht ≡ 0`, `W.Low y s` holds for every such flag family and every `s`. |
| `DerivedFlagsClosed.lean` | For flags on finite nonempty domains: having every step of height zero is preserved by `move` and `oplus`, and holds for chart flags, `whole`, `0`, the quotient flags `W.quot D` (`D` an additive subgroup of a finite group) and the coefficient flags `W.β R n t` (when `Res R R n` is finite). For finitely generated modules `M`, `M'` over an adic ring `R`, and box families all of whose flags are zero-height: fibre and generic `IsLattice`, `Bdd` and `Vec` agree, and `W.LowLattice Y s` gives `(W.fibre I ω Δ).IsLattice Y`. If `W.ht` is zero on every element, those hold for all boxes (`comparisons_of_ht_zero`, `value_of_low_of_ht_zero`). |
| `ZeroHeightIn.lean` | For `I : W.In S`: `W.ht X = 0` iff `Neutral (I.sub X)`, so `W.ht` is identically zero iff every `I.sub X` is neutral. The image of `sub` contains `Theta.Mx.Avg.core A V u (fun a => I.sub a)` for every finite `A`, divisors `V` and real `u`. If `W.ht` is identically zero, every such core is neutral; one non-neutral core gives a `Q` with `W.ht Q ≠ 0`. The same two statements for the steps of `Z.hn` on a simple family of flags. |
| `ZeroHeightObstruction.lean` | Replacing `ht` by 0 in `W` and keeping every other field gives a `HeightedPlaceSystem` exactly when three conditions named in the file hold (`exists_zeroed_iff`); they hold when `W.ht` is already identically zero. Given `I : W.In S`, the zeroed system has an `In` structure with the same `sub` iff `W.ht` was already identically zero (`zeroed_in_iff`); in the proof every field of `In` is reused except `ht_eq`. If `W.ht` is identically zero: every reduction is injective on the elements and on the flags of a finite nonempty domain, and under `Scaling.TheoremC W`, with the hypotheses listed in `theoremC_global`, `Scaling.horizontal W w C (p * s) ((W.frob ω)⁻¹ * σ) = Scaling.horizontal W w C s σ`. Three contrapositive criteria, each giving `∃ Ω X, W.ht X ≠ 0`. |
| `ZeroHeightCurve.lean` | `exists_ht_ne_zero_of_theoremD`: under `[StateTheory] [ElementFunctorNoiseTheory]`, every `HeightedPlaceSystem` `W` with `RepresentationHasShtuka W` has an element of nonzero height (`not_theoremD_of_ht_zero`: a `W` whose height is zero everywhere does not satisfy `RepresentationHasShtuka W`). There is no hypothesis on a representation: the file constructs what it needs for the library's Tate representation of y² = x³ − x at ℓ = 3 (`exists_cm_data`), namely the base Frobenius at 7, a Frobenius at the place of norm 5, the point count there (`card_point_cmModel`, by `decide` over `ZMod 5`) and complex multiplication (x, y) ↦ (−x, ιy) (`cmFun_add`, `exists_cm_matrix`). Corollaries: `exists_ht_ne_zero_of_hasShtukas` (`[StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws]`, `[W.HasShtukas]`); `exists_ht_ne_zero_of_hasScaling` (`[W.HasScaling]` only, the theory classes being instances of the library); `exists_in_ht_ne_zero` (for every `B : AbelianMotives.Base`, some sites `S` and some `W` with `Nonempty (W.In S)` and an element of nonzero height). Intermediate statements kept in the file, each with hypotheses on a representation that the later ones discharge: `exists_ht_ne_zero_of_galois`, `exists_ht_ne_zero_of_cm_rat`, `exists_ht_ne_zero_of_cm_min`, `exists_ht_ne_zero_of_isTateRep`, `exists_ht_ne_zero_of_cmCurve`. The relations used are those listed in the second reply to upstream issue 238. A later comment by the same person attaches an archive, compiled here (`OPEN-ITEMS.md` item 1(b), `CONTRIBUTED.md`); this file does not use it. The file repeats `DerivedFlagsClosed.lean` so that it stands alone. Nothing here treats a `W` with `In` alone. |
| `ZeroHeightRound3.lean` | About `Theta.Mx.Avg.core A V u U` with nonnegative, pairwise disjoint divisors `V a`. Put `phi Y := u * rk Y - ∑ a ∈ A, (rk Y - rk (U a ⊓ Y)) * ddeg (V a)`. `phi` is supermodular. If the marks `U a` and the core are neutral, the core maximises `phi` over all neutral `Y` (`core_maximizes`). For neutral marks, if some sheaf `G ≤ marked A V U` has `phi Y < u * rk (sat G) - height G` for every neutral `Y`, the core is not neutral (`not_neutral_core_of_gain`); for marks `I.sub a` with `I : W.In S` this gives `∃ Ω' X, W.ht X ≠ 0` (`exists_ht_ne_zero_of_gain`). For neutral marks, a sheaf `G ≤ marked A V U` whose saturation is independent of every mark has `u * rk (sat G) - height G ≤ max 0 (u - ∑ a ∈ A, (1 - rk (U a)) * ddeg (V a))` (`no_gain_of_indep'`); `no_gain_off_sites` is the case of a saturation supported off the sites of an embedding. An element of the image of `sub` supported off the sites is `⊥` or `⊤`. The core is fixed by every automorphism fixing the marks. Forms of the three criteria that name the pair or flag carrying the nonzero height. A comment in the file says the library's kernel and code objects are supported off the sites; that is by reading and is not proved there. |
| `SiteLawSaturated.lean` | About the library's sheaf lattice, under `[World L] [Core L]` and a finite index type. A sheaf `F` with `sheaf (sat F) = F` has `height F = ht (sat F)` (`height_eq_ht_sat`). For such `F` and every divisor `V ≥ 0`: `height (F ⊓ (ideal V).pow ι) = height F + rk (sat F) * ddeg V` (`height_inf_ideal_of_saturated`), by the library's `height_inf_ideal`. `sheaf (sat F) = F` holds iff `F = sheaf X` for some `X` with `Bdl X` (`saturated_iff`). Written for the site law asked about in the Yamaguchi entry of `CONTRIBUTED.md`; it does not instantiate that entry's `Geometry`. Posted in a comment on upstream issue 238. |
| `PositivityOne.lean` | About the last clause of the shtuka headline, `∀ m : Positive.Motive, m.IsPositive W`. For every motive `m` and every `W` with `HasScaling`, the constant vector `x = 1` with `q = N`, where `m.tr 1 = N`, satisfies `Motive.Fixed` at every spot above a prime outside `m.V.S` whose Frobenius lies in `m.V.G` (`Motive.fixed_one_of_scaling`); the field `vec` is the library's `Shtuka.Z_one` carried to the fibres (`Motive.vec_one`). It does not say which other vectors satisfy `vec`. The text of the headline does not list `HasScaling`; the `W` of its proof has it (read). |

## An attempt to put Definition 2.5 on one object

`CANDIDATE.md` describes these ten files. Every structure they define is this folder's own, not the
library's and not Scholze's. No term of `AbsoluteShtukaCandidate` or of `SquareCompletion` is constructed.

| File | What it contains |
| --- | --- |
| `Candidate.lean` | Our structures `PartialShtuka`, `AbsoluteShtukaCandidate`, `GrandCompletion`, `LatticeShtuka`. `grandPartial`: the two legs of `Grand.Sht` with the library's flows form a `PartialShtuka`. `latticeCandidate`: a `LatticeShtuka` from a hypothesis `RepresentationHasShtuka W` and that statement's hypotheses on `ρ`. `LatticeShtuka.frobenius_iso`: the `frobenius` field of `ShtukaOf`, restated. `LatticeShtuka.tr_ne_zero`: for `V` finite-dimensional and nontrivial, the trace form is not zero. |
| `LocalGlue.lean` | For the library's local `Ambient.Shtuka`: with `T = ∅` the Frobenius condition has no modification; the central matrix `wt` of the modification has determinant the uniformiser to the power `T.card`, and `incl T A A'` has determinant `det A * ϖ ^ T.card * det A'`; a term `standard` exists for every `T` with `T.card ≤ m`. Our container `GlobalFamily`, with three assumed compatibility fields, and its two constructors. |
| `FlowBundles.lean` | Our `LegBundle`, `twist`, `defect`, `IsFixed` on the base of `Grand.Sht`. The twist multiplies height by `exp ξ`; a bundle is fixed iff it is neutral; some theta bundle is not fixed; `theta_defect_le` restates the library's `Theta.congruent` as a bound at the primes. |
| `SquareCandidate.lean` | On the library's `SquareField`, the square of `Grand.Sht` over the functions fixed by the global points. Our `frobSquare`: the endomorphism that is the flow on both factors; it is unique and additive. Each leg gives the same element through either factor, and for some `Z` in the leg field the two legs give different elements (`exists_squareLeg_ne'`). `not_exists_partial_frobSquare` (proved from `frob_fixed_of_partial`): for some time `u`, no endomorphism is the identity on the first factor and the flow on the second; at `u = 0` the identity is both. Our structures `SquareShtukaData`, with the term `grandSquare`, and `SquareCompletion`, with no term. Assumes `[World L] [Arith L] [HasField n] [NeZero n]`. |
| `PartialFrobenius.lean` | For every model `Ω` with `Tensor` and every embedding `p` of `Grand.Sht` in it, there is a time `u` for which no endomorphism of `Ω` is the flow on the image of `p` and fixes the image of `leg₁` on the leg field (`not_exists_partial_of_leg₁`); the same for `leg₂`. For every `J : Joined L n`, there is a time `u` for which no endomorphism of `J.Ω` is the flow through `J.left` and the identity through `J.right` (`Joined.not_exists_partial_left`). The flow is the identity on the constants (`flow_comp_const`). Assumes `[World L] [Arith L] [HasField n] [NeZero n]`. |
| `SquareProjections.lean` | The two projections of `SquareField` are equal iff every element of `Grand.Sht` is fixed by every global point (`fst_eq_snd_iff`); one element moved by one global point, or by one adelic element of determinant one, makes them different. Neither side is proved in that file; see `RankOne.lean` and `Moved.lean`. Assumes `[World L] [Arith L] [HasField n] [NeZero n]`. |
| `RankOne.lean` | If `frank n = 1`, every element of `Grand.Sht` is fixed by every global point (`legFunctions_of_frank_eq_one`), so the two projections of `SquareField` are the same map (`fst_eq_snd_of_frank_eq_one`). For `frank n = 1` the square is therefore degenerate, and `not_exists_partial_frobSquare` says nothing there about a second factor; for `2 ≤ frank n` the projections are different maps (`Moved.lean`). Assumes `[World L] [Arith L] [HasField n] [NeZero n]`. |
| `Moved.lean` | For every `n`: the two projections of `SquareField` are equal iff every generator `Sht.model w l` of the library's model is fixed by every global point (`fst_eq_snd_iff_atoms`), and they differ iff `AtomMoved L n`, this folder's name for "some global point moves some generator" (`fst_ne_snd_iff_atomMoved`). If `2 ≤ frank n`: not every element of `Grand.Sht` is fixed by every global point (`not_forall_legFunctions`), `AtomMoved L n` holds (`atomMoved`), and the two projections are different maps (`fst_ne_snd`). The proof is by contradiction, from the library's `Shtuka.Base.exists_independent'` and `emb_mem_base`; it names no generator and no global point. Whether an adelic element of determinant one moves anything is not treated, and `frank n = 0` cannot occur: `HasField` carries `fieldRank_pos : 0 < frank` (`GaussianModel/AllRanks/RestrictionOfScalars/NumberFieldDatum.lean`, line 10) (the file's own header still says "not examined"). Same instance assumptions. |
| `LegsProduct.lean` | With the two legs as two factors (`[World L] [Arith L] [HasField n] [NeZero n]`). `LegProd L n`, ours, is the object generated inside `Grand.Sht` by the images of the leg field under `leg₁` and `leg₂`. On it `φ₂ u` fixes the first leg and moves the second by the leg flow at time `u`, and `φ₁ u` does the reverse; both are additive in `u` (`φ₁_add`, `φ₂_add`), they commute (`φ₁_comm_φ₂`), and their composite at equal times is the flow of `Grand.Sht` restricted to `LegProd` (`φ₁_comp_φ₂`). The library's mirror involution exchanges the legs and the two families (`swap_φ₂`). The leg images meet only in the image of the elements the leg flow fixes at all times (`agree_iff_fixed`, `legProdSpec_meet`). `LegProd` is not a coproduct of the two legs (`not_lift_same`), consists of leg functions (`legGen_le_legFunctions`), and for `2 ≤ frank n` is not all of `Grand.Sht` (`legGen_ne_top`). `LegsProductShtukaData`, ours, collects the clauses and `grandLegsProduct` fills it; its Frobenius-at-`p` clause holds by definition. No divisor and no bundle. |
| `OneSidedGeneric.lean` | `OneSidedFrobeniusSpec`, ours: two copies of a field object in an object and a family that fixes the first copy and is the flow on the second. An ultrapower object meets it for `Grand.Sht` (`spec₀`, under `[World L] [Arith L] [HasField n]`), but by a construction that works for any field objects `S`, `K` with `Tensor` and `Complete`, a copy of `K` in `S`, a family `flow` on `S` fixing that copy, and an embedding of `S` in an ultrapower of `K` that is the diagonal on that copy (`PointData`, `genericSpec₀`; its action law `genericSpec₀_isAction` also assumes `flow 0 = id` and `flow u ∘ flow v = flow (u + v)`), so it carries no information about `Grand.Sht` beyond the library facts fed to it: `Sht.exists_points` and `Sht.flow_const`, and `Sht.flow_zero`, `Sht.flow_flow` for the action law. In any object meeting the specification the two copies differ and the family is not the identity as soon as the flow moves something (`fst_ne_snd_of_moved`, `φ_ne_id_of_moved`). Under `[NeZero n]` as well: the ultrapower object is not a coproduct over the constants (`spec₀_not_lift_id`); and `exists_four_legs`: in any object meeting the specification over `Grand.Sht`, for some `u` and `Z` the four legs are pairwise different and the family fixes the two legs of the first copy and moves the two of the second. |

## Files for the wish-list page

`WISHLIST.md` lists these ten files and what each establishes: `Row01_FrobeniusFlow.lean`,
`Row01_AllPrimes.lean`, `Row07_ClassFieldTheoryOverQ.lean`, `Row07_NumberFieldReciprocity.lean`,
`Row07_Closed.lean`, `Row08_ShtukaDefinitions.lean`, `Row09_TwoLeggedField.lean`,
`Row15_LocalLanglands.lean`, `Row16_18_FormsAndLabelGroups.lean`, `AnalogueRows.lean`.

## Pages

By reading and by measurement, not by proof, except where a page cites a Lean file:

- `DEPENDENCIES.md` and `dependencies.tsv`: for each of the 29 `Results.*` theorems, which of these
  objects one pass over the kernel export detected in its dependency closure.
- `COMPARISON.md`: the shtuka-named objects in its four columns set against the ingredients of Scholze's Definition 2.5
  (`MainClauses.Defs.Shtuka` is not among them; `OPEN-ITEMS.md` item 9). Its last sections read
  OpenAI's "arithmetic tensor curve" series and one shtuka-named object of its Lean, and report two joint compiles
  and a comparison of Witt-vector rings. It also reads the library's square of a cover field, its fibre powers of
  `Grand.Sht`, and further shtuka-named declarations, and reports two measurements on the import graph.
- `CANDIDATE.md`: the attempt to put the clauses of Definition 2.5 on one object.
- `WISHLIST.md`: the properties Scholze's notes ask of shtukas over Spec(Z), each set against the
  nearest statement of this library.
- `OPENAI-COMPARISON.md`: the synthetic product in an earlier OpenAI Lean release (commit `0364b3e06d1c`) beside
  `Grand.Sht`, by reading only. The later "arithmetic tensor curve" release is read in `COMPARISON.md`.
- `OPEN-ITEMS.md`: the questions these notes have asked and where each stands.
- `CONTRIBUTED.md`: results other people posted on upstream issues 235, 238, 277, 289 and 290, what was compiled here, and which of
  their files are carried under `Contributed/`. It records that the question `OneSidedGeneric.lean` leaves undecided
  (a family on the first copy alone of `spec₀`) is answered yes by one of those files. The docstrings of
  `OneSidedGeneric.lean` still say "Not decided here": that file is unchanged since the version of 2026-12-31, and
  `CONTRIBUTED.md` supersedes that sentence. The page also lists the upstream threads these notes opened and
  proofs that are linked and not carried.
- `VERIFICATION-STATUS.md`: where the machine checks of the library stand, by reading only.

## Scholze's notes

The notes these pages compare against: Peter Scholze, "Shtukas over Spec(Z): Ein Jugendtraum", lecture notes for a
course in winter 2026/27, https://people.mpim-bonn.mpg.de/scholze/Jugendtraum.pdf . The version read here was last
modified 2026-12-29 and has SHA-256 `6d7e95abfee8d1224ce0c8243555dfe02827fadfaea371e49f58841913e226a0`; the file served
on 2027-01-01 has the same SHA-256. The notes are
for an ongoing course and may change. Internet Archive snapshot of 2026-12-29 (snapshot not byte-compared by us):
https://web.archive.org/web/20261229194954/https://people.mpim-bonn.mpg.de/scholze/Jugendtraum.pdf

Not proved by the top-level files of these notes: whether a `HeightedPlaceSystem` satisfying `In` alone, with neither
`RepresentationHasShtuka` nor `HasScaling`, can have zero height. Third-party files compiled here answer it: no for sites
over a `Base`, yes in general (`OPEN-ITEMS.md` item 1). Nothing here says
any statement of the library is vacuous, nothing here is a definition of absolute shtukas, and
nothing here bears on whether the main results are correct.
