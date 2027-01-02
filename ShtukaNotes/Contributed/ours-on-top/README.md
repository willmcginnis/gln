# Ours, on top of contributed files

Fourteen files. Twelve are short files of ours: eight import contributed modules unchanged; `GapConj.lean` and
`ZeroHeightReductions.lean` import only the library; `OnePrime.lean` and `LocalCompare.lean` import the library and a Lean development that is not this library and
is not carried here (`OnePrime.lean` also imports `ShtukaNotes/FlowBundles.lean`). The other two, `WittCompare.lean` and
`WittRound2.lean` (added 2027-01-01), were written by GPT-6 Astra (OpenAI, through
the Codex CLI) at our request and compiled again by us; they are described after the list.

- `BaseNonzero.lean`: `ours_in_base_ne_zero`. For every `B : AbelianMotives.Base`, zones `Z'` of `B.L`, sites `S` over
  `Z'.D`, system `W` and `I : W.In S`, some element of `W` has nonzero height. It is the case `q = 1/2`, `t = 1` of
  `Height238.base_original` in `../itzikgolo-GLN-238-Spectrum/ProjectNative238.lean`. Compiled here, by us only: no errors; the axiom
  report lists `propext`, `Classical.choice`, `Quot.sound`.
- `ZeroHeightM84.lean`: `exists_ht_ne_zero_of_theoremD_m84`, a second proof of `exists_ht_ne_zero_of_theoremD`
  (`../../ZeroHeightCurve.lean`) through the arithmetic input of `../manuel-84-Finite-Height-Arithmetic-Witness/proof/`.
  It imports six of the seven modules (all but `Anchors`). Compiled here: no errors; four axiom reports, the same three
  axioms.
- `ZeroExampleBridge.lean`: `ours_zero_lacks_both`. There are sites `S` and a `W` with `Nonempty (W.In S)` and height
  zero on every element for which both `W.HasScaling` and `RepresentationHasShtuka W` fail. It imports
  `Flat/Example.lean` of `../asystemoffields-gln-height-geometry/proof/` and `../../ZeroHeightCurve.lean` together.
  Compiled here, by us only as a file: no errors; the axiom report lists the same three axioms.
- `TwoFlows.lean` (added 2027-01-01): `spec₀_two_flows`. On the two-copy object `Prod₀ L n` of `OneSidedGeneric.lean`
  there is a family indexed by `ℝ × ℝ` that is the flow at time `p.1` through the first copy and at time `p.2` through
  the second, with `Φ 0 = id`, `Φ p ∘ Φ q = Φ (p + q)` and `Φ (0, b) = (spec₀ L n).φ b`. It imports `OtherSide277.lean`
  of `../itzikgolo-GLN-277-Research/native/` and uses its `Mixed277.commuting_action` and `sht_otherSide`; the result
  rests on that contributed file. Compiled here in two automated runs and once more when this version was assembled
  (with `-DsynthInstance.maxHeartbeats=400000`): no errors; the axiom report lists the same three axioms.
- `ThetaReturn.lean` (added 2027-01-01): `LegBundle.theta_defect_tendsto_iff` and `LegBundle.theta_defect_ge`, in the
  `LegBundle.defect` of `../../FlowBundles.lean`, under `[World L] [Arith L] [HasField n] [NeZero n]`. The first: for a
  fixed `t`, an eventually bounded `δ`, natural `j p` and thicknesses `0 < r p ≤ 1`, the defect of `theta L n t` at
  `r p • div p` and time `δ p + j p * log p` tends to zero along the primes exactly when `δ` does. The second: at each
  fixed nonzero time there is a positive constant that, for all but finitely many primes `p`, bounds the defect at
  `r • div p` from below for every `t` and every thickness `r > 0`. It imports `Canonical.lean` of
  `../itzikgolo-GLN-ATC-Bridges/` and uses its `PrimeReturn.GLN.canonical` and `canonical_fixed_time`; both results rest
  on that contributed file. Posted in our reply https://github.com/constantterm/gln/issues/289#issuecomment-8285729971 .
- `MarkedLegs.lean` (added 2027-01-01): `marked_on_second_legs`. For any `PrimeReturn.GLN.TwoFactor` `T` over
  `Sht (matrices L) n` and any pair of times `a`, the rays given by `T.fst` and `T.snd` of the second-leg images of the
  library's theta orbit are moved by `T.Φ u` for every `u ≠ 0` and satisfy the contributed `PairedAgreement` at `a`. It
  supplies the hypotheses `m` and `shifted` of `PrimeReturn.GLN.answer290_marked` (same folder as above): `m` by the
  membership field of `LegBundle.theta`, `shifted` by `flow_leg₂` and `theta_twist`. Posted in our reply
  https://github.com/constantterm/gln/issues/290#issuecomment-8285732141 .
- `GapConj.lean` (added 2027-01-01): `exists_conjugate_gap`, under `[IsGalois ℚ (Fld (base n))]`. It is the library's
  `exists_conjugate` (`GaussianModel/FormsAsCovers/Cover/ClassField/Abelian.lean`) with its gap identity kept for every
  test formula: it returns `γ`, `Y`, a coordinate map `c` and `κ` with `c (M_b v) = b * c v`, `c (γ v) = κ (c v)`, the
  library's equation for `emb Y`, and `Sht.gap Y (e.act (ratGL γ)) = Sht.gap X e` for every `e`. The proof repeats about
  twenty lines of the library's proof of `exists_conjugate` with the formula left arbitrary; the library is Apache-2.0.
  It imports one library module and no contributed file. Posted in our reply
  https://github.com/constantterm/gln/issues/277#issuecomment-8285731087 .
- `Galois277.lean` (added 2027-01-01): the Galois case of issue 277, following itzikgolo's written proof
  `../itzikgolo-GLN-ATC-Bridges/277-Galois.md` step by step; the proof idea is itzikgolo's. Main statement,
  `legGen_iff_normOneFixed_galois`: under `[World L] [Arith L] [HasField n] [NeZero n] [Finite ι]` and
  `[IsGalois ℚ (Fld (base n))]`, for every `X : (Sht (matrices L) n).Sub ι`, `legGen L n X ↔ NormOneFixed L n X`; there
  is no hypothesis on the number of infinite places. `legGen_iff_normOneFixed_of_isGalois` is the same with the
  hypothesis written `[IsGalois ℚ (Fld n)]`. Along the way: diagonal translates of radial objects are radial
  (`Receives.exists_diag_radial`); the library's square is an instance of itzikgolo's `Orbit277.Square` (`sq277`) with
  a `Pack` (`pack277`) and the single-object test from the library's `Stage.chebotarev` (`single277`); and the
  library's `second_bar`, `radial_le` and `radial_eq` have versions (`second_bar_galois`, `radial_le_galois`,
  `radial_eq_galois`) with the Galois hypothesis in place of the one-place hypothesis. The library's own three lemmas
  are unchanged and still carry the one-place hypothesis. We found no error in the written proof. The same statement
  without the Galois hypothesis is skippyssk's (`../skippyssk-GLN-277/NonGalois277.lean`). `Galois277.lean` imports
  itzikgolo's `Pack277.lean` and, through it, `Orbit277.lean` (both unmodified), our `GapConj.lean` and
  `../../LegsToOne.lean`. Byte-identical to the Lean block in our reply
  https://github.com/constantterm/gln/issues/277#issuecomment-8287070163 .
- `LocalCompare.lean` (added 2027-01-01): the library's local `ArthurParameters.Carrier.Path` beside the
  `Shtuka.Raw` of OpenAI's Lean (the development `OnePrime.lean` imports; see below). `path_rel`: for a
  `Carrier.Path`, the relative position at the end of the word is `(σ g)⁻¹ * g`. `raw_matrix`: for a raw shtuka of
  that development with identity clutch, the matrix in a frame `b` is `(F b)⁻¹ * b`. `toRaw` and `toRaw_matrix` are
  conditional, with both inputs as hypotheses and neither constructed: a homomorphism `φ` from the library's frames
  to that development's gauges carrying the library's `σ` to its Frobenius, and a chain of its modifications from the
  lattices of `σ g` to the lattices of `g`; then a library path gives a raw shtuka with identity clutch whose matrix
  in the frame `φ g` is the image under `φ` of the library's relative position. See `../../COMPARISON.md`.
- `ZeroHeightReductions.lean` (added 2027-01-01): for any `HeightedPlaceSystem` and any finite nonempty `Ω`.
  `eq_of_red_eq`: two objects of height zero with equal reductions at one place and depth are equal.
  `positive_of_agree_of_separate`: agreement at one place and depth with separation at some place and depth forces nonzero
  height on one of the two, and an object of finite positive height on the same `Ω`. `depth_lt`: at one place a separating
  depth is larger than every depth of agreement. `exists_separation`: distinct objects of equal rank and finite height
  have different reductions at some place of any given measurable set of places of nonzero measure, at some positive depth.
  The argument of the first two is jaradfor's (https://github.com/constantterm/gln/issues/238#issuecomment-8291841195 ).
- `AgreeThenSeparate.lean` (added 2027-01-01): `base_agreeThenSeparate`. For every `B : AbelianMotives.Base`, sites `S`
  over `B.zones.D`, system `W` and `I : W.In S`, some finite nonempty `Ω` has two objects of finite height whose reductions
  at one place are equal at depth 0 and different at some positive depth. Depth 0 is the library's own: ranks of meets of
  two reductions there are the limits of their values at depths tending to 0 from above (`tendsto_meet`). Existence only.
  `agreeThenSeparate_of_tables` is the same for any zones with the library's `HasTables`, and
  `agreeThenSeparate_of_scaling` for any `W` with `HasScaling` and `Scaling.TheoremC W`. It imports
  `ZeroHeightReductions.lean` and `ProjectNative238.lean` of `../itzikgolo-GLN-238-Spectrum/`, and uses the latter's
  `canonical_windows` and `arithmetic_closed`; the result rests on that contributed file.

`ThetaReturn.lean`, `MarkedLegs.lean` and `GapConj.lean` were compiled here in one automated run and once more by us, each with
`-DsynthInstance.maxHeartbeats=400000`: no errors; every axiom report lists the same three axioms. For `ThetaReturn.lean`
and `MarkedLegs.lean`, `LEAN_PATH` needs, in this order before the library's own entries, the folder holding
`ShtukaNotes/FlowBundles.olean` and the folder holding the 13 compiled GLN-ATC-Bridges modules (compile those first, in
the order given in `../../CONTRIBUTED.md`, each with `lean -o <File>.olean <File>.lean` and no option). `GapConj.lean`
needs only the library module it imports, `GaussianModel.FormsAsCovers.Cover.ClassField.Square`; the build line in
`../../README.md` does not cover that module, so compile it first.

`Galois277.lean` was compiled here in one automated run and once more by us, from the text of the posted comment, with
`-DsynthInstance.maxHeartbeats=400000`: no errors; seven axiom reports, the same three axioms. `LEAN_PATH` needs, in
this order before the library's own entries: the folder holding the compiled `GapConj`, `Orbit277` and `Pack277`
(compile `Orbit277.lean` and `Pack277.lean` of `../itzikgolo-GLN-ATC-Bridges/` and `GapConj.lean` first, each with
`-o`), then the folders holding the compiled `ShtukaNotes` modules (`ShtukaNotes/LegsToOne.olean` and the modules it
imports); library modules outside the build line of `../../README.md` must be compiled first, as for `GapConj.lean`.

`LocalCompare.lean`: compiled in one automated run and once more by us, with
`-DautoImplicit=false -DsynthInstance.maxHeartbeats=400000`: no errors; four axiom reports, the same three axioms.
`LEAN_PATH` needs the folder holding the 61 compiled modules of the other development (as for `OnePrime.lean`) before
the library's own entries; it imports `GaussianModel.ArthurParameters.ShtukaModuli.ShtukaFamilies` from the library.

`ZeroHeightReductions.lean` and `AgreeThenSeparate.lean`: the first compiled in three automated runs, the last from this
folder, the second in its present form in two, both from this folder (it differs from the version compiled before only in
comments), with `-DautoImplicit=false -DsynthInstance.maxHeartbeats=400000`: no errors; four axiom reports each, the same three
axioms; the first file gives one deprecation warning. `LEAN_PATH` needs, before the library's own entries, the folder
holding the compiled `ZeroHeightReductions` and the folder holding the compiled `ProjectNative238` (compile the carried
file first, unmodified, with the option given at the end of this page).

`OnePrime.lean` (added 2027-01-01) is a joint test with OpenAI's Lean (https://github.com/openai/math at commit
`a2bbc6fd`, folder `lean/`; Lean 4.34.1 and the same Mathlib revision as this library). It imports
`OAI.NumberTheory.Langlands.ArithmeticShtukas.ArithmeticShtuka`, whose import closure inside that repository is 61
modules; we compiled those 61 unmodified and put their folder on `LEAN_PATH` beside the folder holding
`ShtukaNotes/FlowBundles.olean`. None of that Lean is carried here. Compiled in one automated run and once more by us,
with `-DautoImplicit=false -DsynthInstance.maxHeartbeats=400000`: no errors, and the five axiom reports list the same
three axioms. What it contains: `embOfPrime`, which sends a degree-one prime `FPrime (Fld n)` of the library to one of
that development's factors `ReturnEmb (Fld n) p`; `returnPerm_embOfHom`, that such a factor is fixed by its Frobenius
permutation of the factors; `laurent_nontrivial`, a fact about its ring that the first needs; a structure `AtPrime`
whose fields are what a map from leg bundles to its `Shtuka.Raw` would need (a tuple of Witt-vector lattices for each
leg bundle, a gauge, and the equation that the library's flow at time `log p` is its Frobenius pullback up to that
gauge), none of them constructed; `AtPrime.toRaw`, that given such data every chain of modifications from the lattice
of the flowed bundle to the lattice of the bundle is a `Shtuka.Raw`; and `AtPrime.trivial`, that the constant standard
lattice with trivial gauge satisfies `AtPrime`, so the structure does not by itself require dependence on the bundle. We found no candidate in the library for a
lattice that depends on the bundle.

`WittCompare.lean` and `WittRound2.lean` (added 2027-01-01). Written by GPT-6 Astra (OpenAI, through the Codex CLI) in
two runs that we started, under these rules: no `sorry`, no new axiom, and anything unproved stated as a named
hypothesis. We did not write or edit them; the files here are byte-identical to the runs' final outputs. Each was
compiled by its author's run, then by us from that run's folder, then twice more by us from this folder, with
`-DautoImplicit=false -DsynthInstance.maxHeartbeats=400000`: no errors; `WittCompare.lean` prints 12 axiom reports and
`WittRound2.lean` 22, each listing only `propext`, `Classical.choice`, `Quot.sound`. `WittRound2.lean` gives one
linter warning. `WittCompare.lean` imports `GaussianModel.ArthurParameters.ShtukaModuli.ShtukaFamilies` and the other
development's `OAI.NumberTheory.Langlands.ArithmeticShtukas.ArithmeticShtuka` (`LEAN_PATH` as for `OnePrime.lean`);
`WittRound2.lean` imports `GaussianModel.Ramanujan.Tube.WittVectors.Perfect` and two Mathlib modules, and nothing from
the other development. What they prove, with every hypothesis, is in `../../COMPARISON.md` ("The two Witt-vector
rings"); what they leave open is in `../../OPEN-ITEMS.md`. In short: in residue degree one the library's
`RamanujanBound.Witt ι` is isomorphic to Mathlib's `WittVector F.p R`, compatibly with Frobenius, in two
complementary cases (`WittCompare.exists_comparison`, `ResidueComparison.prime_field_comparison`), and the library's
`Carrier.Setup` excludes residue degree one (`WittCompare.no_setup_degree_one`).

To check one, compile the imported files first so that Lean can find them (`lean -o <File>.olean <File>.lean` with the
folder on `LEAN_PATH`, inside `lake env` at the repository root), then the file itself. `ProjectNative238.lean` needs
`-DsynthInstance.maxHeartbeats=400000`; the asystemoffields modules were compiled with `-DautoImplicit=false
--tstack=400000`.
