# Contributed results

Results that other people posted on upstream issues 238, 277, 289 and 290, all opened from these notes, with what was
checked here. One entry is about issue 235, which was not opened from these notes. Some entries are repositories, papers
or pages that were not posted on an upstream issue. Nothing on this page is ours unless it
says so.

Upstream threads opened from these notes, all on https://github.com/constantterm/gln : issue 238 (zero height under
`In`), issue 277 (one-leg flows and independent factors), issue 288 (opened 2027-01-01 07:08 UTC: a height along a leg;
files `LegHeightNoGo.lean`, `LegHeightFar.lean`, `LegHeightBoth.lean`, `LegHeightDegrees.lean`), and a comment on issue
277 (2027-01-01 07:08 UTC, https://github.com/constantterm/gln/issues/277#issuecomment-8275595562 : what the two legs
generate; files `LegsAgreeOnConstants.lean`, `LegsRankOne.lean`, `LegsToOne.lean`). Issue 289 (opened 2027-01-01 07:22 UTC, https://github.com/constantterm/gln/issues/289 ) is on `FrobeniusAgreementRigid.lean`. Those files are
ours and are described in `README.md`, not on this page. Issue 290 (opened 2027-01-01 07:35 UTC,
https://github.com/constantterm/gln/issues/290 ) asks what an object with two independent factors and a partial
Frobenius on each should satisfy (item 16 of `OPEN-ITEMS.md`). A comment of ours on issue 291, which we did not open
(2027-01-01 12:18 UTC, https://github.com/constantterm/gln/issues/291#issuecomment-8280821038 ), points to
`COMPARISON.md`, to issues 288 to 290 and to the frame results of the issue 235 entry below. Four further comments of ours
(all 2027-01-01 16:36 UTC) answer replies on those threads: on issues 277, 289 and 290 (links in the GLN-ATC-Bridges
section below) and on issue 291 (https://github.com/constantterm/gln/issues/291#issuecomment-8285733236 , answering
https://github.com/constantterm/gln/issues/291#issuecomment-8281083075 : the `ShtukasOverIntegers` row of
`DEPENDENCIES.md` is a name pattern that matched nothing, and the table does not show that the headline's objects are
unused). A further comment of ours on issue 290 (2027-01-01 17:05 UTC,
https://github.com/constantterm/gln/issues/290#issuecomment-8286282891 ) describes, by reading only, the shtuka-named
object and the single-axis action in OpenAI's Lean and asks two questions (see `COMPARISON.md`). Two more comments of
ours followed: on issue 290 (2027-01-01 17:42 UTC, https://github.com/constantterm/gln/issues/290#issuecomment-8287040063 :
the product family and the pairing in that Lean against the issue's `TwoFactor`, and `OnePrime.lean`) and on issue 277
(2027-01-01 17:44 UTC, https://github.com/constantterm/gln/issues/277#issuecomment-8287070163 : the Galois case,
`Contributed/ours-on-top/Galois277.lean`). A licence question of ours is open on the repository of the liuboyangaa
entry below (2027-01-01 17:44 UTC, https://github.com/liuboyangaa/arithmetic-return-comparison/issues/1 ).
Two later comments of ours: on issue 288 (2027-01-01 17:58 UTC,
https://github.com/constantterm/gln/issues/288#issuecomment-8287336902 : the two public statements by the author of the
lecture notes, and where issues 277, 289 and 290 stand), and on upstream pull request 300, which we did not open
(2027-01-01 18:03 UTC, https://github.com/constantterm/gln/pull/300#issuecomment-8287429709 : a pointer to
`COMPARISON.md` for the open board item T9 of the project in the RygtmproAI entry below). A later comment on issue 277
(2027-01-02 00:55 UTC, https://github.com/constantterm/gln/issues/277#issuecomment-8295163963 ) answers skippyssk.

Each statement is marked:

- **compiled here**: compiled on our machine, with the axiom reports read; against the library at 9924a353 (Lean 4.34.1)
  unless the entry says the modules compile on their own or use only Mathlib. "Who ran what" below says which runs
  were ours;
- **read**: we read the source or the text and did not compile it;
- **their claim**: stated by the author and not checked here.

"Standard axioms" means that every axiom report printed lists only `propext`, `Classical.choice`, `Quot.sound`.
Command shape for the files that use the library: at the repository root, inside `lake env`,
`lean -DsynthInstance.maxHeartbeats=400000 <file>` (500000 for `AreaSquare.lean`, as in its author's script), with the
folder holding the file's own imports on `LEAN_PATH`. asystemoffields' modules were compiled with their repository's
options, `-DautoImplicit=false --tstack=400000`, and no raised limit.
Before compiling any archive we read its Lean files for commands that run code; programs marked `unsafe` that perform
IO were left out and never run, and no script from any archive was run. One linked repository's own script was run, after
reading it: jaradfor's `tate-chart/check.py` (section below).

Who ran what. A "reviewer run" is a separate automated run on the same machine. Compiled in a
reviewer run and then again by us, with the same result: the native tests of the three follow-up archives (`Bridge238`,
`Dichotomy238`, `ProjectNative238`, `OtherSide277`, `SLCheck`, `SLNative`, `AreaSquare`), asystemoffields' 18 modules,
and every other file named on this page that uses the library except `PositivityOne.lean`, `BaseNonzero.lean` and
`ZeroExampleBridge.lean` (next sentence), the files of the
GLN-ATC-Bridges section, the files named in the liuboyangaa section (read, not compiled), the test with `headline_image` (one run, by us), the files of the skippyssk and RygtmproAI sections and the files of the issue 235 section, whose checks are stated in those sections; manuel-84's seven modules
were also compiled by us. Compiled by us only: `BaseNonzero.lean`, `PositivityOne.lean`, and `ZeroExampleBridge.lean` as a file (its theorem
was also compiled inside a check file of ours). Compiled in one reviewer run only, not rerun by us: the
grouped modules of itzikgolo's four archives (23, 11, 15 and 6 modules) and the second target of asystemoffields'
repository. An "automated run" below is likewise a separate run on the same machine, not by us: `TwoFlows.lean` was
compiled in two automated runs and once more when this version was assembled, and Yamaguchi's file (section below) in
one automated run only. itzikgolo's 13 GLN-ATC-Bridges modules were compiled in one automated run only; `ThetaReturn.lean`,
`MarkedLegs.lean`, `GapConj.lean`, `OnePrime.lean`, `Galois277.lean` and `LocalCompare.lean` of `ours-on-top/` in one
automated run and once more by us. Of `ours-on-top/`, `ZeroHeightReductions.lean` was
compiled in three automated runs, the last from this folder, and `AgreeThenSeparate.lean`, in its present form, in two
automated runs from this folder.

The third-party files carried in `Contributed/` are unmodified copies, except the two in `patched-by-us/`. Each author's
folder has a `SOURCE.md` and the licence the author chose; manuel-84 gave it in a later comment (section below).
`ours-on-top/` is ours. The
large "grouped" modules of each archive (copies of library material that the authors use to check their arguments
without the library) are not carried, for size; `SOURCE.md` gives the archive link and hash.

## itzikgolo: four archives, Apache-2.0

### GLN-238-Theorem-D (issue 238, 2026-12-31 11:46 UTC)

Source: https://github.com/constantterm/gln/issues/238#issuecomment-8253072037 . Folder: `Contributed/itzikgolo-GLN-238-Theorem-D/`.

- Compiled here (reviewer run): its 23 Lean modules compile on their own, standard axioms. Its headline `positive_of_D` says that
  `RepresentationHasShtuka W` gives an element of finite positive height on a finite nonempty domain.
- Compiled here: its test against the library, assembled by hand. Without its `headline_image` theorem and that
  theorem's import it stops as written at an instance-search limit and compiles with
  `set_option synthInstance.maxHeartbeats 400000` added; standard axioms. With both, compiled here on 2027-01-02
  (01:08 UTC): it stops at the same limit without an option and compiles with
  `-DsynthInstance.maxHeartbeats=400000`; no error, 109 axiom reports, standard axioms, `Height238.headline_image`
  included. For that run the library modules it imports were built as described in the issue 235 section below. See
  `OPEN-ITEMS.md` item 1(b).

### GLN-238-Spectrum (issue 238, 2026-12-31 13:39 UTC)

Source: https://github.com/constantterm/gln/issues/238#issuecomment-8255527411 . Folder: `Contributed/itzikgolo-GLN-238-Spectrum/`.

- Compiled here, unmodified: `Bridge238.lean` (4 axiom reports), `Dichotomy238.lean` (13), `ProjectNative238.lean`
  (141); no errors, standard axioms. Its 11 new grouped modules also compile on their own (reviewer run; not carried).
- Statements in `ProjectNative238.lean` (namespace `Height238`; instance arguments `[World L] [Sheaves L] [Places L]`,
  zones `Z` of `L`), compiled here:
  - `half_one_iff`: for sites `S` over `Z.D` and `I : W.In S`, `HasNonzero W` holds iff some finite nonempty `Ω` has an
    `X : W.L Ω` with `rk X = 1 / 2` and `W.ht X = 1`. `HasNonzero W` is the file's name for: some finite nonempty `Ω`
    has an `X` with `W.ht X ≠ 0`.
  - `bare_dichotomy`: for such `I`, either `W.ht X = 0` for every `X` on every finite nonempty `Ω`, or for all `δ > 0`
    and `B ≥ 0` one finite nonempty `Ω` has, for every `q` in `[δ, 1 - δ]` and `t` in `[0, B]`, an `X` with `rk X = q`
    and `W.ht X = ENNReal.ofReal t`. It does not say which branch holds.
  - `base_original`: for `B : AbelianMotives.Base`, zones `Z'` of `B.L`, sites `S` over `Z'.D`, `I : W.In S`, and reals
    `0 < q < 1`, `0 ≤ t`, some finite nonempty `Ω` has an `X` with `rk X = q` and `W.ht X = ENNReal.ofReal t`.
  - `realise_generic` (`Bridge238.lean`): for `B : AbelianMotives.Base` and `G : Gauss C` over `B.L`,
    `HasRealisation (insideGeneric G) B.zones.hn`; `HasRealisation` is the file's own definition and is not restated
    here.
- Ours, compiled here (by us only): `Contributed/ours-on-top/BaseNonzero.lean`, `ours_in_base_ne_zero`, the case `q = 1/2`, `t = 1`
  of `base_original`: over a `Base`, every `W` with `I : W.In S` has an element of nonzero height.
- Their claim, not restated or checked statement by statement here: the further theorems the comment describes
  (`generic_exact`, `generic_uniform`, `generic_hn` and the `base_*` forms).

### GLN-277-Research (issue 277, 2026-12-31 15:21 UTC)

Source: https://github.com/constantterm/gln/issues/277#issuecomment-8257958822 . Folder: `Contributed/itzikgolo-GLN-277-Research/`.

- Compiled here, unmodified, against this folder's `OneSidedGeneric.lean` (imported as `ShtukaNotes.OneSidedGeneric`):
  `native/OtherSide277.lean`; no errors, 25 axiom reports, standard axioms.
- Statement, compiled here: `sht_otherSide : (spec₀ L n).OtherSide` under `[World L] [Arith L] [HasField n] [NeZero n]`
  and no other hypothesis. This answers yes to the question `OneSidedGeneric.lean` marks "Not decided here": the
  generated object of two whole copies of `Grand.Sht` has a family that is the flow on the first copy and fixes the
  second, as well as the one it was built with. The file obtains it from `sht_swap_and_otherSide277`, which for any
  `D : PointData (Sht.const (matrices L) n)` gives a unique embedding of the generated object in itself that exchanges
  the two copies, together with `OtherSide`.
- Compiled here (a reviewer run, not rerun by us): the archive's 15 grouped modules compile
  on their own, including a general implication `two_flows_of_entropy` with its estimates as explicit hypotheses.
- Consistent with this folder (read): `not_exists_partial_of_leg₁` says that for each embedding of `Grand.Sht` in an
  object there is a time at which no endomorphism is the flow on that copy and fixes a leg of the same copy; the new
  family fixes the other copy.
  `spec₀_not_lift_id` (not a coproduct over the constants) holds for the same object.
- Their claim: that the new family is an action of the reals commuting with the given one is stated in the comment; the
  archive has no theorem of that form for `spec₀`.
- Not settled by this: whether these families are the intended analogue of partial Frobenius maps, which is the question
  of issue 277 and one for the library's author.

- Ours, compiled here (added 2027-01-01): `Contributed/ours-on-top/TwoFlows.lean`, `spec₀_two_flows`, on top of
  `OtherSide277.lean`. Under `[World L] [Arith L] [HasField n] [NeZero n]` there is a family `Φ : ℝ × ℝ → ` embeddings of
  `Prod₀ L n` in itself such that `Φ p` is the flow at time `p.1` through the first copy and at time `p.2` through the
  second, `Φ 0` is the identity, `Φ p ∘ Φ q = Φ (p + q)`, and `Φ (0, b) = (spec₀ L n).φ b`. So the two one-sided
  families together form an action of `ℝ × ℝ`. Standard axioms. It uses `Mixed277.commuting_action` and `sht_otherSide`
  of the contributed file.

### GLN-Independence (issue 277, 2026-12-31 16:14 UTC)

Source: https://github.com/constantterm/gln/issues/277#issuecomment-8259261208 . Folder: `Contributed/itzikgolo-GLN-Independence/`.

- Compiled here, as shipped: `native/SLCheck.lean` compiles (4 axiom reports, standard). `native/SLNative.lean` and
  `native/AreaSquare.lean` each stop at one error (line 101 and line 657).
- Compiled here, with one line changed in each (`patched-by-us/`, the errors and the changes are in `PATCHES.md`): both
  compile, standard axioms (4 and 11 axiom reports). `SLNative.lean` imports this folder's `Moved.lean`.
- Statements, compiled here only after those edits, all under `[World L] [Arith L] [HasField n] [NeZero n]`:
  - `global_det_one` and `adelic_det_one` (`2 ≤ frank n`): some element of determinant one (a global matrix `U`; an
    adelic `g`) and some generator `Sht.model (matrices L) n w l` with `Sht.act` of it moving that generator. The
    element and the generator are existential. This answers the determinant-one question of `OPEN-ITEMS.md` item 12.
    The proof uses `atomMoved` from `Moved.lean`.
  - `isSquare_iff_area`: `IsSquare y x ↔ SameFibre y x ∧ AreaOver (legFunctions (matrices L) n) x y`; `AreaOver` is the
    file's own definition (equality of an integral quantity for every `A : S.Sub Unit`).
  - `isSquare_iff_det` (`2 ≤ frank n`, any unit `r`): `IsSquare y x` iff `SameFibre y x` and a condition over the global
    matrices of determinant `r` only; the condition is not restated here.
- Written argument only (read, not Lean, not checked line by line): that the kernel of the global action on `Grand.Sht`
  is exactly the scalar matrices, and that a specific matrix moves a generator (`SpecialMovers.md`); also
  `IndependentCopies.md` and `SquareTest.md`.

## manuel-84: finite-height arithmetic witness (issue 238, 2026-12-31 10:02 UTC)

Source: https://github.com/constantterm/gln/issues/238#issuecomment-8250831167 . Folder:
`Contributed/manuel-84-Finite-Height-Arithmetic-Witness/`. Licence: Apache-2.0, granted by
the author for the seven Lean modules on 2027-01-01 (22:24 UTC) in
https://github.com/constantterm/gln/issues/238#issuecomment-8292400194 ; the author asks for
"a credit to Manuel Persico (Inoke srl), with AI assistance acknowledged". The archive has no licence file, so the
`LICENSE` in that folder is the standard text, added by us. The grant names only the seven modules, and the `LICENSE`
applies to those; the author's `README.md` and `SHA256SUMS` are carried as before, with credit and no stated licence, and
will be removed if the author asks.

- Compiled here: the seven modules (namespace `Height11`, Mathlib only) compile against the library's Mathlib version;
  every axiom report printed, for 31 of its theorems, lists only standard axioms.
- Ours, compiled here: `Contributed/ours-on-top/ZeroHeightM84.lean`, a second proof of
  `exists_ht_ne_zero_of_theoremD` through that input (the curve y² = x³ − x + 1 at ℓ = 5, Frobenius at 7 and 11, no
  complex multiplication); four axiom reports, standard axioms.

## jaradfor: written sketch (issue 238, 2026-12-31 04:35 UTC)

Source: https://github.com/constantterm/gln/issues/238#issuecomment-8244314677 . Nothing carried.

- Read: each library declaration the sketch names exists with the statement it relies on; its deductions were not
  checked and it is not formalised. See `OPEN-ITEMS.md` item 1(a).

## jaradfor: zero height and reductions (issue 238, 2027-01-01 21:54 UTC)

Source: https://github.com/constantterm/gln/issues/238#issuecomment-8291841195 . Nothing carried. The comment argues that
two observations, equal reductions at one place and depth and unequal reductions at another, cannot both come from
objects of height zero, and asks whether over a `Base` two objects can agree at one depth and separate at a greater depth
at the same place. The comment reports the author's own Lean check, earlier than ours, that no system of identically
zero height reproduces the two observations; we found no file for it in the comment or in the repository below.

- Ours, compiled here: `Contributed/ours-on-top/ZeroHeightReductions.lean`, for any `HeightedPlaceSystem` `W` and any
  finite nonempty `Ω`. The argument of the first two statements is jaradfor's; the Lean is ours.
  - `eq_of_red_eq`: if `W.ht X = 0`, `W.ht Y = 0` and the reductions of `X` and `Y` are equal at one place and one depth,
    then `X = Y`. (`ZeroHeightObstruction.lean` has the version in which `W.ht` is zero on every element.)
  - `positive_of_agree_of_separate`: if the reductions of `X` and `Y` are equal at one place and depth and different at
    some place and depth, then `X` or `Y` has nonzero height, and some `Z` on the same `Ω` has finite positive height.
  - `depth_lt`: at one place, if `X` and `Y` have equal reductions at depth `Δ` and different ones at `Δ'`, then
    `Δ < Δ'`.
- Ours, compiled here: `Contributed/ours-on-top/AgreeThenSeparate.lean`, `base_agreeThenSeparate`. For every
  `B : AbelianMotives.Base`, sites `S` over `B.zones.D`, system `W` and `I : W.In S`, there are a finite nonempty `Ω`,
  `X` and `Y` in `W.L Ω` of finite height, a place `ω` and a depth `Δ > 0` such that the reductions of `X` and `Y` at `ω` are
  equal at depth 0 and different at depth `Δ`. Depth 0 is the library's own: the rank of a meet of two reductions there is
  the limit of its values at depths tending to 0 from above (`tendsto_meet`). The statement is existence only; no `Ω`,
  place or depth is named. It rests on the library's exact Frobenius law at depth 0 (`HasStages.theoremC`) and its
  `liouville` inequality, and on itzikgolo's `canonical_windows` and `arithmetic_closed` (`ProjectNative238.lean`).
- So the comment's question has the answer yes if depth 0 counts as the first depth. Agreement at a positive depth is
  open (`OPEN-ITEMS.md` item 17).
- Their claim: two graphs on the integral Tate chart of the repository below show such a pair of observations. The comment
  says that no realization of them in this library has been constructed. It mentions an attached Lean extension,
  `cp_graphs`; we found no attachment in the comment and no such name in the repository at the commit below.

## jaradfor (Jarad Forristal): Absolute Shtukas over Spec ℤ (a repository). Linked, not carried

Source: https://github.com/jaradfor/absolute-shtukas at commit `9c85d015a46ff924aca9429c6955764504c182b5` (2027-01-01
21:52 UTC; the repository was created on 2026-12-26). Nothing carried. Licence: there is no licence file in the
repository; the PDF of Volume I states text CC BY 4.0 and code MIT. Seven preprints; the author discloses AI use and says
they await independent review. Read selectively (the repository's pages, its `tate-chart/` statements, parts of Volumes I,
II and V). Of the repository's Lean, the chart below was compiled by us (2027-01-02), and nothing else at this commit.

- Their claim: a space attached to each scheme over ℤ, with a real flow whose return at time `log p` is Frobenius, and
  bundles with a bounded meromorphic comparison along the flow (Volume I, Theorem 20.1); and, over a characteristic-`p`
  perfectoid base, a comparison with the one-leg shtukas of Scholze and Weinstein (Volume II, Section 16). The
  repository says that no end-to-end Lean verification of the volumes is claimed.
- Compiled here, unmodified (2027-01-02): all 17 modules of `tate-chart/`, with Lean 4.36.0 and the repository's own Mathlib
  revision, by the repository's script `check.py`, which builds them, runs its axiom audit and replays each with
  `leanchecker`; its Lean files were first searched for commands that run code; `cp_table` uses only `propext`, `Classical.choice` and
  `Quot.sound`. Our comment: https://github.com/constantterm/gln/issues/291#issuecomment-8294865691 .
- What the theorem `cp_table` (`tate-chart/ChartTest.lean`) states, by reading. For each prime `p`, over the ring of integers of `ℂ_p`, it says that the `i`-th Frobenius translate
  of a cyclotomic element generates the kernel of Fontaine's map composed with `i` inverse Frobenius maps, and that the
  rank-one comparison it defines is invertible on an open exactly when the open misses that locus. It is local at `p`; its
  README leaves the global construction over Spec ℤ outside the theorem.
- Its five-column table of shtukas adapts the table of our `COMPARISON.md`, with credit, and adds a column for its own
  Tate chart. `COMPARISON.md` sets that chart against the same rows in our levels, beside jaradfor's.
- Their claim, not checked by us: Volume V, Theorem B, is offered as a counterexample to Conjecture 13.7 of Scholze's
  "Gestalten" lectures. By the author's own account the consequence for the conjecture is conditional: the intended moduli
  object has to classify the family constructed there, and its comparison map has to carry a law.

## asystemoffields: a zero-height example (issue 238, 2026-12-31 14:28 UTC), Apache-2.0

Source: https://github.com/constantterm/gln/issues/238#issuecomment-8256680734 ; repository
https://github.com/asystemoffields/gln-height-geometry at commit `2adf5c0c7bde95862801a69251835b9ca3e3b4b6` (release
v0.1.0). Folder: `Contributed/asystemoffields-gln-height-geometry/` (`LICENSE`, `NOTICE`, `README.md`, and the 18 Lean
modules of its first target under `proof/`).

- Compiled here, unmodified: those 18 modules, each with no error and no warning. They are new files on top of the
  library; none replaces a library file.
- Statement, compiled here (`proof/Motives/AbelianVarieties/Shtukas/Flat/Example.lean`); it takes no hypothesis, and its
  axiom report lists only standard axioms:

  ```lean
  theorem exists_zero_in :
      ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L)
        (Z : Zones L) (S : Sites Z.D) (C : Constants L) (G : Gauss C)
        (W : HeightedPlaceSystem) (I : W.In S),
        W.toSystem = ShtukaTheory.System.ofAlg ((generic L).system G) ∧
          ∀ {Ω : Type} (X : W.L Ω), W.ht X = 0 ∧ Neutral (I.sub X)
  ```

- Compiled here (a check file of ours, not carried): every constant occurring in that statement is defined in the
  library, Mathlib or Lean, and none in the contributed files. So it is a statement about the library's own `HeightedPlaceSystem`, `In`,
  `Sites`, `World` and `Neutral`.
- Read: how it works. `In` requires `W.ht X` to equal the ambient height of `I.sub X`, and that height belongs to the
  `World` instance. The example constructs a `World`, of the library's own type, in which every subobject of a finite power
  has height zero (`Flat.height_zero`), and embeds the system there. `In` also imposes compatibility with primes and
  reductions (`char_site`, `prime_site`, `red_eq`; read in the library's `Model/Defs.lean`) but does not require an
  arithmetic `Base`.
- Their claim, consistent with the results above for sites over a `Base`: the example makes no claim over a `Base`.
- Ours, compiled here: `Contributed/ours-on-top/ZeroExampleBridge.lean`, `ours_zero_lacks_both`. It imports the
  contributed module and this folder's `ZeroHeightCurve.lean` together and shows that there is a `W` with
  `Nonempty (W.In S)` and height zero on every element for which both `W.HasScaling` and `RepresentationHasShtuka W` fail.
  So the example agrees with `exists_ht_ne_zero_of_hasScaling` and `exists_ht_ne_zero_of_theoremD`.
- Compiled here once, in a reviewer run; not rerun by us; their claim as to meaning: the repository's second target, `AnyPrime.public_strata`
  and `AnyPrime.image_strata` (168 modules, standard axioms), which under `RepresentationHasShtuka W` describe the heights
  that occur at each interior rank on suitable finite alphabets. Not carried, and not restated here.
- Their claim: the repository's own verification record (a compile and a replay of its declarations in Lean's kernel).

## itzikgolo: GLN-ATC-Bridges (issues 277, 289 and 290, 2027-01-01 12:30 to 12:31 UTC), Apache-2.0

Sources: https://github.com/constantterm/gln/issues/289#issuecomment-8281017756 ,
https://github.com/constantterm/gln/issues/290#issuecomment-8281027141 and
https://github.com/constantterm/gln/issues/277#issuecomment-8281037483 ; repository https://github.com/itzikgolo/gln at
commit `6851c432`, folder `GLN-ATC-Bridges/`. Folder here: `Contributed/itzikgolo-GLN-ATC-Bridges/`. Our replies:
https://github.com/constantterm/gln/issues/289#issuecomment-8285729971 ,
https://github.com/constantterm/gln/issues/290#issuecomment-8285732141 and
https://github.com/constantterm/gln/issues/277#issuecomment-8285731087 (all 2027-01-01 16:36 UTC).

- Compiled here (one automated run, not rerun by us): all 13 Lean modules, unmodified, against the library's own
  modules at 9924a353 with Lean 4.34.1 and no option, in the order `ReturnKernel`, `Phase`, `Circle`, `Twists`,
  `Completion`, `Satake`, `Orbit277`, `Pack277`, `ThetaGLN`, `Marked`, `Questions`, `Examples`, `Canonical`; no error and
  no `sorry`. A check file of that run (not carried) printed eight axiom reports, for `PrimeReturn.GLN.canonical`,
  `canonical_fixed_time`, `answer289`, `obstruction`, `answer290_marked`, `Orbit277.Square.conclusion`,
  `Orbit277.transfer` and `Orbit277.normalizer`: standard axioms. The author's own record describes a check on grouped
  copies of library modules with narrower Mathlib imports and two local simp changes; we did not use those copies and
  ran none of the scripts.
- Issue 289. The comment proposes an agreement condition for the theta family: at a fixed time, along windows around
  nonnegative multiples of `log p` and at thickness in `(0, 1]`, the defect at the prime `p` tends to zero exactly when
  the bounded perturbation does; and a nonzero fixed shift keeps the defect bounded below. Compiled here:
  `PrimeReturn.GLN.canonical` and `canonical_fixed_time` (`Canonical.lean`), which state this for a theta family of the
  library. Ours, compiled here: `Contributed/ours-on-top/ThetaReturn.lean` writes both with the `LegBundle.defect` of
  `FlowBundles.lean`, a step the comment leaves on paper. Read: the key estimate in `289-290-Returns.md`. Open, as the
  comment says: leg bundles other than theta, and the middle of an expanding period.
- Issue 277. The comment proposes an extension of `legGen_iff_normOneFixed` to Galois base fields in every rank, with a
  written proof in `277-Galois.md`. Compiled here: `Orbit277.lean` and `Pack277.lean`, which hold the abstract group,
  metric, normalizer and product arguments. Ours, compiled here: `Contributed/ours-on-top/GapConj.lean`, the gap identity
  (1) of the proof's first step, which the comment asked to have scrutinized; and, later the same day,
  `Contributed/ours-on-top/Galois277.lean`, the whole Galois case, compiled here following the written proof step by
  step: `legGen_iff_normOneFixed_galois`, under `[IsGalois ℚ (Fld (base n))]` on top of the standing
  `[World L] [Arith L] [HasField n] [NeZero n]` and `[Finite ι]`, with no hypothesis on the number of infinite places
  and no step of the proof left as an assumption. The proof idea is itzikgolo's; we found no error in the written
  proof. Our reply: https://github.com/constantterm/gln/issues/277#issuecomment-8287070163 (2027-01-01 17:44 UTC). The
  non-Galois case, which the comment leaves open, is skippyssk's (next section).
- Issue 290, item 3. Compiled here: `PrimeReturn.GLN.answer290_marked` (`Questions.lean`, on `Marked.lean`). Its
  `TwoFactor` has the same ten fields as the one in the issue (by reading; no Lean statement compares them). Ours,
  compiled here: `Contributed/ours-on-top/MarkedLegs.lean` supplies its two hypotheses `m` and `shifted` for `Sht.leg₂`
  and the library's theta family, a step the comment leaves open. The result is a non-fixed example in a marked sense:
  the defect is measured on the pulled-back pair over `L`, not on the ambient object. Item 2 of the issue
  (`HeightOnBothCopies`) is untouched and open.
- Compiled, not assessed: `Completion.lean` and `Satake.lean`, an analytic comparison that the three comments above do
  not cite. Nothing about them is restated here.

## skippyssk: leg generation over every number field (issue 277, 2027-01-02 00:19 UTC), Apache-2.0 as we read it; carried with the author's consent

Source: https://github.com/constantterm/gln/issues/277#issuecomment-8294523177 . Folder:
`Contributed/skippyssk-GLN-277/`. Our reply: https://github.com/constantterm/gln/issues/277#issuecomment-8295163963
(2027-01-02 00:55 UTC). The author's `NOTICE` says that the proof adapts library proofs, builds on itzikgolo's Galois
argument and our implementation of it, and was developed with OpenAI Codex. The archive holds the library's Apache-2.0
licence and no separate statement about the author's own additions. We asked, and the author agreed (2027-01-02 02:59 UTC,
https://github.com/constantterm/gln/issues/277#issuecomment-8297355112 ): `NonGalois277.lean` and `Consumer277.lean` may be here
unchanged, with the existing NOTICE and credit to Skippyssk.

- Compiled here, unmodified: all six Lean files of the archive, with Lean 4.34.1 against the library at 9924a353; no
  errors; 67 axiom reports, standard axioms. `leanchecker` passes on `NonGalois277` and `Consumer277`. Four of the six
  files are ours, byte-identical to this folder's at commit 86bc6077; `NonGalois277.lean` and `Consumer277.lean` are the
  author's and are carried. The author's `verify.py` was not run.
- Statement, compiled here (`NonGalois277.lean`): `legGen_iff_normOneFixed277`. Under
  `[World L] [Arith L] [HasField n] [NeZero n] [Finite ι]`, the standing assumptions of `LegsProduct.lean` with a finite index type, for every
  `X : (Sht (matrices L) n).Sub ι`, `legGen L n X ↔ NormOneFixed L n X`; no Galois hypothesis and no limit on the number
  of infinite places. `check277_anyField` (`Consumer277.lean`) gives it for a number field `K` and a rank `r > 0`, with
  `n = r [K : ℚ]`.
- We compared the statements with the question of `OPEN-ITEMS.md` item 15, which they answer for every number field. We
  did not read the proof line by line. The one-place case (`LegsToOne.lean`) and the Galois case
  (`Contributed/ours-on-top/Galois277.lean`) are special cases.
- Not touched by this: whether the one-leg flows are the intended analogue of partial Frobenius maps, and whether the
  library has an object whose two factors are independent in the geometric sense.

## manuel-84: marked prime-return composition (issue 290, 2027-01-01 15:56 UTC). Linked, not carried

Source: https://github.com/constantterm/gln/issues/290#issuecomment-8284912941 , with a ZIP attached to the comment
(https://github.com/user-attachments/files/37082068/Inoke-ATC-Marked-Prime-Return-Composition-2027-01-01.zip ). Nothing
carried: the dossier's README says "no grant of a new public license is implied". The Apache-2.0 grant of 2027-01-01
(section above) names only the seven modules of the author's earlier comment and does not cover this dossier.

- What it is about: the Galois-valued return laws of paper I of OpenAI's "The arithmetic tensor curve", not this
  library. The comment says itself that it does not solve the ambient `World` and height problem and does not establish
  an equivalence with the library.
- Their claim: for a finite Galois group `G` with inertia subgroup `I` and a Frobenius representative `F`, the averaged
  return laws satisfy `μ_j * μ_k = μ_(j+k)` for all positive `j`, `k` exactly when `I` is normal in `G` and `FI` is
  central in `G/I`; at one fixed marking the laws do compose. The dossier reports eight Lean modules and 46,376 exact
  checks.
- Checked by hand, ours, not Lean: the two examples for the splitting field of `x³ − x − 1` (group `S₃`). At the
  unramified prime 5 the identity has probability 1 under `μ_2` and 1/3 under `μ_1 * μ_1`; at the ramified prime 23 the
  two probabilities are 1/2 and 1/3.
- Not compiled: the dossier's Lean modules. Its scripts were not run.

## manuel-84: two-axis product and Frobenius return (issue 290, 2027-01-01 18:10 UTC). Linked, not carried

Source: https://github.com/constantterm/gln/issues/290#issuecomment-8287577970 , signed "Manuel Persico, Inoke srl", with
a ZIP attached to the comment
(https://github.com/user-attachments/files/37085220/Inoke-ATC-Two-Axis-and-Frobenius-Return-2027-01-01.zip ). Nothing
carried: the author's Apache-2.0 grant names the seven modules of the issue 238 comment and does not cover this dossier.
We read the comment; we checked none of it and did not compile the dossier's Lean.

- It answers two questions we asked on issue 290 about OpenAI's Lean. Their claim: in its product family the images of two embeddings
  of axes meet exactly in the image of the common axes, which for two single axes is the counterpart of `meet` and
  `agree` in our `TwoFactor`; and a return needs a choice of semilinear transport (the clutch) beyond a lattice and the
  time `log p`, with a rank-one example over the field with five elements. This bears on `AtPrime` in
  `Contributed/ours-on-top/OnePrime.lean`.
- The comment says that the height question remains open and that it constructs no comparison map from this library.

## liuboyangaa: arithmetic return comparison (a repository, not posted on an upstream issue; 2027-01-01 and 2027-01-02). Linked, not carried

Source: https://github.com/liuboyangaa/arithmetic-return-comparison at commit `affc2248` (2027-01-02 00:23 UTC; of the
later commits, up to `983276e9`, only the README and `Gaussian/PlainSeparation.lean` were read). Nothing carried: the repository declares no licence. Read, not compiled, and read selectively: its
README, its verification record and some statements under `Gaussian/`.

- What it is about: Lean that imports this library and compares return groups at a prime between the library's
  Gaussian arithmetic curve and a marked datum with period `log p` that models the curve of OpenAI's "The arithmetic
  tensor curve" (`gaussian_return`, `compare_at_prime`, under the library's `Matches`). Its README says the
  tensor-curve inputs are read from the paper and that "Full geometric equivalence remains open here."
- Their claim: strict builds with Lean 4.34.1, with 148 of 148 dependency reports for the standalone part and 1937 of
  1937 for the modules that import this library, listing only `propext`, `Classical.choice`, `Quot.sound`. Its verification record says a fresh download of the dependencies on a second
  machine has not been tested.
- Read, not compiled: `absolute_arithmetic` (`Gaussian/ArithmeticWitness.lean`) states that some base, absolute in the
  library's sense, is exact at every prime `p`: at almost every place above `p` its marking sends the returns at time `log p`
  to Frobenius elements of the primes selected there. It concerns points and Galois markings, with no bundle.
- Read, not compiled: `separation` (`Gaussian/WorldSeparation.lean`) states that no equivalence compatible with tensor
  products exists between the library's coherent category over a `World` and any category with certain properties taken from
  OpenAI's paper. The README says that this concerns the specified auxiliary categories and leaves open what descends to
  the underlying geometry.
- Its Lean and Markdown files do not mention `Grand.Sht`, a leg of a shtuka or our `TwoFactor` (word searches for `Sht`,
  `leg`, `leg₁`, `leg₂`, `TwoFactor`).
- We asked about a licence there: https://github.com/liuboyangaa/arithmetic-return-comparison/issues/1 (2027-01-01
  17:44 UTC).
- Read, not compiled, at `983276e9`: `no_plain_equivalence` and `no_bundle_equivalence` (`Gaussian/PlainSeparation.lean`).
  For a `World` of this library and the interface `Relative` for the other side, the categories of coherent objects are not
  equivalent, nor are the generic categories, not even contravariantly; with one more hypothesis the categories of bundles
  are not equivalent either. Equivalence is meant as plain categories: it need not keep tensor products, ranks, or markings.
  The other side is an interface whose hypotheses stand for what the paper constructs. The README still says that full
  geometric equivalence remains open.

## Natsuki Yamaguchi (GitHub `CYBELYSIA`, Copull.ai): a conditional threshold lemma (issue 238, 2026-12-31 23:10 UTC). Linked, not carried

Source: https://github.com/constantterm/gln/issues/238#issuecomment-8267694431 ; repository
https://github.com/copull-ai/proofs at commit `3d77d6ae9ec990ba7bae237e851003c703267c3d`, folder
`certificates/heighted-place-marks/`. Nothing carried: the Lean file and the C checker `heighted_place_mark_cert.c` there are under the author's own
noncommercial licence (`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`: academic noncommercial evaluation, no patent
licence), which is not compatible with offering them under this repository's Apache-2.0 licence; we chose to link and
not to carry them.

- Compiled here, unmodified, in one automated run: `proof/HeightedPlaceMarkThresholdCore.lean` (4,030 lines, no
  `import`; SHA-256 `8fea719bcdeaed5cf0da3208da5bac69ddcd9acba90c9e852701d319e0a1faa2`), with Lean 4.34.1, no error. It
  was read first for commands that run code; none was found. The file prints no axiom report itself. In a copy with
  `#print axioms` lines appended, ten theorems report that they depend on no axioms: `Marked.Geometry.two_marks`,
  `Marked.Geometry.one_mark`, `Marked.Geometry.Three.single_threshold`, `Marked.Geometry.Three.at_turn_iff`,
  `Marked.Geometry.threshold_iff`, `Marked.Geometry.Three.duplicate_failure`, `Marked.Measurement.existence_test`,
  `Marked.Measurement.image_test`, `Marked.HeightMap.pair_exclusion`, `Marked.HeightMap.single_exclusion`.
- Not compiled and not run: the two C programs of the folder.
- Read: the theorems are about an abstract `Geometry` over classes defined in the file itself. Its fields are the
  hypotheses: modular rank and height, monotone rank, nonnegative height, saturation laws, and a site law for every
  saturated layer. Nothing in the file refers to the library.
- Read, against the library: height modularity for sheaves is there (`height_sup_add_inf`). The site law holds for
  every saturated layer and every nonnegative divisor when saturation is read as `F ↦ sheaf (sat F)`: the saturated
  layers are then exactly the sheaves of bundles, where the library's `height_inf_ideal` applies (compiled here, a
  33-line file posted in our reply https://github.com/constantterm/gln/issues/238#issuecomment-8275914399 and now
  `SiteLawSaturated.lean` in this folder). No instance of the file's `Geometry` by the library's sheaves was found.
- So it is a conditional lemma about the comparison in `ZeroHeightRound3.lean`; until someone instantiates it from the
  library it adds nothing to the question of issue 238. Their claim, consistent with that: the comment says the site and
  step laws still have to be verified in a fixed sheaf lattice of the library. The site law is the one settled above; the
  step laws we have not compiled.
- The comment links `ZeroHeightRound3.lean` and `ZeroHeightIn.lean` at an earlier commit of this folder; that commit is
  kept under the tag `shtuka-notes-f1fc6a76` of this fork.

## itzikgolo and Anuja Khatri (GitHub `Anuja-Khatri`): independence of the chosen frame in the shtuka headline (issue 235, 2026-12-31 and 2027-01-01). Linked, not carried

Cited at the author's wish as: Anuja Khatri, The Consilience (theconsilience.io).

Sources: https://github.com/constantterm/gln/issues/235#issuecomment-8247309209 (itzikgolo, 2026-12-31 07:12 UTC) and
https://github.com/constantterm/gln/issues/235#issuecomment-8273421909 (Anuja-Khatri, 2027-01-01 04:53 UTC); repository
https://github.com/Anuja-Khatri/consilience-gln-statement-map at commit `d7a33b66`, folder `frame_independence/`.
Nothing carried: that repository declares no licence, so we link its files and do not copy them.

- What it is about: the library's `GalRep.frame` is one choice among many, and the headline `AbelianMotives.Shtukas`
  uses it. itzikgolo's result says the clause `LangTheoremOverIntegers` does not depend on that choice; Anuja-Khatri's says it for
  the whole headline. They do not bear on `Grand.Sht` or its legs,
  and nothing else in this folder depends on them.
- itzikgolo's comment describes the equivalence `LangTheoremOverIntegers W ↔ LangAllFrames W`, where `LangAllFrames`
  uses an arbitrary frame family at the four places where the statement uses the chosen one. The file it mentions,
  `Recheck235.lean`, was published later on itzikgolo's fork (branch `frame-independence-235`, commit `7fda600b`,
  2027-01-01 13:08 UTC, Apache-2.0). Read, not compiled: it states
  `lang_iff_all_frames : LangTheoremOverIntegers W ↔ LangAllFrames W`; its only import is a module `GLNAll`, which we
  did not find at the top level of the library or of that branch.
- Anuja-Khatri's comment links Lean proofs: `lang_iff_all_frames` follows that description and credits it;
  `isPositive_iff_all_frames` (a fifth use of the frame, in `m.IsPositive W`) and `shtukas_all_frames` (the whole
  headline) go beyond it.
- Compiled here, unmodified: `frame_independence/FrameAudit.lean`, with Lean 4.34.1 against the library at 9924a353, no
  error and no `sorry`. `ZAt_frame`, `isPositive_iff_all_frames` and `lang_iff_all_frames` report only `propext`,
  `Classical.choice`, `Quot.sound`. The last two carry the class hypotheses written in their statements. The file was
  read first for commands that run code; none was found. One library module it imports,
  `Motives.AbelianVarieties.Shtukas.Positivity.Statement`, was not in our main build and was compiled here unmodified.
- Compiled here, unmodified (2027-01-02 01:05 UTC): `frame_independence/FrameAuditHeadline.lean`, the whole headline with
  an arbitrary frame family; no error and no `sorry`; `AbelianMotives.shtukas_all_frames` reports only the three standard
  axioms. Its import closure is 5,609 library modules and `FrameAudit.lean` (the repository's BUILD.md says 5,610). For
  this run 1,405 of those modules were built one by one from unmodified sources with `lean -o`: 1,393
  without the options that the library's lakefile sets for them (`autoImplicit=false`, `maxSynthPendingDepth=3`, linters
  and others), the last 12 with them, because one of them fails without. We ran no kernel replay of this closure.

## RygtmproAI: an "understanding" project on a fork (upstream pull requests 299 and 300, 2027-01-01). Linked, not carried

Source: https://github.com/RygtmproAI/gln---continued-w-cc-codex , a fork of the library (Apache-2.0), read at commits
`74abf16b` and `5264ef1e` (2027-01-01 22:07 UTC); its `understanding/` folder was also proposed upstream as pull requests 299 and 300. Nothing carried.

- What it is: plain-language readings of parts of the library written by AI coding sessions, a ledger of claims, a
  board of open questions, and four Lean files. Two of them are a short `understanding/lean/Checks.lean` that prints axiom reports and `understanding/lean/TwoLattices.lean` (289 lines, Mathlib only), which by
  its own description classifies the Frobenius-stable normalized lattices in a two-dimensional swap example. Their
  claim, not compiled by us: it builds with the three standard axioms.
- Compiled here, unmodified (2027-01-02 01:06 UTC): `understanding/lean/Reconstruction.lean` at `5264ef1e` (204 lines); no
  error, 11 axiom reports, standard axioms. It is about the reductions of objects of a `World` along one prime divisor at
  varying depth. `distinguish`: two objects with equal reductions at depths tending to infinity are equal. `budget`: the
  heights of two bounded objects bound the distance lost at a positive finite depth. `finite_prefix_iff`: a list of reductions at
  positive depths tending to infinity comes from exactly one bounded object of height at most `H` iff each finite part of the list comes
  from some such object. `distinguish` narrows what is left of `OPEN-ITEMS.md` item 17 in that setting; see there. Nothing in
  the file is about legs.
- Read, not checked: its page `T13-two-lattices.md` reads the library's shtuka of a representation as living on an
  operator algebra with no stable lattice chosen inside the representation. That concerns `ShtukaOf`, not the leg
  bundles of `Grand.Sht`. Its board item T9, a dictionary against Scholze's notes, was open with no owner at that
  commit; our comment on pull request 300 points it to `COMPARISON.md`.
- It does not mention these notes or upstream issues 277 and 288 to 291, in the changes we searched.

## Artus Krohn-Grimberghe (GitHub `artuskg`): four cross-library bridges (a repository, 2026-12-31). Linked, not carried

Source: https://github.com/artuskg/serious-integers-public at commit `a79ca9fa`, folder
`bridges/2026-12-31-four-lean-bridges/`. Nothing carried: we did not establish the repository's own licence. Its
README says AI models wrote all proofs and reports and that no human peer review is claimed.

- Read, not compiled: four Lean 4.34.1 files connecting a foundational lower bound of this library
  (`GaussianFoundations.Seed.Claim`, feeding `Cost.SwapArrayLowerBound`) with the dyadic cycle lower bound of
  project 12 of the earlier Alpöge release and with `HasFlat` of OpenAI's earlier Birch–Swinnerton-Dyer release
  (`openai/math` at `0364b3e06d1c`, the release read in `OPENAI-COMPARISON.md`, not the "arithmetic tensor curve"
  release). Each bridge is checked in its own environment, by the README's account.
- Bearing here: none on `Grand.Sht` or on any shtuka-named object; the bridges are at the level of that lower bound.
  Listed so that a reader looking for Lean joining this library to an OpenAI release finds it.

## Papers, pages and repositories on the same subject. Linked, not carried

None of these was posted on an upstream thread of ours. Each was read in part unless the entry says otherwise, and none was checked: what an
entry says a text does is that text's own account.

- ULAM.AI, "Shtukas over Spec Z: definition, calculus and use" (https://www.ulam.ai/archive/shtukas-over-spec-z.pdf );
  ULAM.AI, "Arithmetic shtukas over Spec Z" (https://www.ulam.ai/archive/arithmetic-shtukas.pdf ); ULAM.AI, "Arithmetic
  shtukas" (https://www.ulam.ai/archive/arithmetic-shtukas-unified.pdf ); and Przemyslaw Chojecki, "Arithmetic shtukas
  with moving legs and arithmetic descent" (https://www.ulam.ai/archive/arithmetic_shtukas.pdf ). The archive page
  licenses them for non-commercial research use only, so we link them and quote nothing. The first reads a structure out of the
  earlier Alpöge release, not this library; the second and third propose and compare definitions; the fourth has two definitions, shtukas
  whose legs move with a flow (its Definition 2.3) and arithmetic Frobenius modules (its Definition 5.2). They bear on the
  question of `COMPARISON.md`, what a shtuka over Spec(Z) should be. We read Definition 5.2 against Definition 2.5 of
  Scholze's notes (2027-01-02; read, nothing compiled, its theorems not checked). In our words: one free module over one
  ring of series with real exponents and, for every prime `p`, an isomorphism with its pullback under a lift of the
  `p`-Frobenius once `p` is inverted, all commuting. The module stands in the place of
  the bundle. There are no legs, no base and no datum at the real place; for some objects of rank one a later
  section adds a metric coordinate there. By the paper's own account, what such modules can
  describe is limited to the abelian case. We found no object of this library that is an instance. We have not compared the other
  definitions with this library's objects.
- Martin Raum, "Langlands reciprocity and related conjectures in the Lean repository constantterm/gln"
  (https://hexagonmath.org/2612.12112 , version 1). An interpretation of the 29 statements of `Challenge.lean`, by its own
  record primarily AI-generated, with "no parts" under human understanding. It treats the lattice statement (`ShtukaOf`, third column of `COMPARISON.md`) and says
  that the scaling formula gives no identification with function-field shtukas: legs, a bundle, modifications and a
  Frobenius isomorphism would still have to be extracted.
- Mass Research, "Cusp Forms Are Covers, Points Are Zeros, and Shtukas Over Z"
  (https://massr.net/maths/cusp-forms-shtukas/ , revised 2026-12-31). An exposition of three groups of theorems of this
  library. It describes two of the objects of `COMPARISON.md`, the step function whose jumps are legs
  (`ShtukaCondition`) and the lattice family (`ShtukaOf`).
- latticedefect, unified-field-lean (https://github.com/latticedefect/unified-field-lean , Apache-2.0; read at commit
  `63a947c4ee01`, page `docs/record/the-step.md` and the definitions it names). Lean with definitions of its own called shtukas,
  for example `RH.AbsoluteShtuka.AbsShtuka`: two subgroups that meet in finite index, with equal indices that are powers of one prime, and an equation between
  counts and Frobenius traces. Its leg is a prime number and its Frobenius an equation on eigenvalues, not a map on a
  bundle. We have not compared it with this library's objects. A later page there, `docs/record/the-map.md` (read at commit
  `db7b2c4d837b`), reads `ShtukaOf`, `TheoremC`, and `RepresentationHasShtuka` of this library; what it says of their clauses agrees with
  the source as we read it, and it concludes that the two objects share a name and that nothing yet carries one into the other.
- The Tau Ceti contributors, the folder `TauCeti/AlgebraicGeometry/Shtuka` of Tau Ceti
  (https://github.com/TauCetiProject/TauCeti/tree/390dc8c59edece4d42cf9ae8e2f84dad640013c3/TauCeti/AlgebraicGeometry/Shtuka ,
  Apache-2.0). Lean definitions of global shtukas for GL_n over a curve over a finite field, with legs as points of the
  curve, chains of modifications away from their graphs, a Frobenius on the base only, and partial Frobenius maps. This
  is the function-field setting of Definition 2.5, the definition these notes compare with; it says nothing about
  Spec(Z) or this library.
- Xavier Callens (GitHub `xaviercallens`), the folder `dualscale/gln-audit/` of
  https://github.com/xaviercallens/SocrateAI-Scientific-Agora-RamanujanNeuroSymbolic at commit `b311c69c`, announced in
  issue 103 of https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering . About the positivity clause of this
  library's shtuka headline. Read, not compiled: on an extract of `Challenge.lean`, the 2-adic cyclotomic character is a
  `Positive.Motive` (`cyclotomicMotive`), and `x = √-7`, `q = -7` meet every field of `Motive.Fixed` except `vec` while
  `0 ≤ q` fails (`neg_seven_fixedExceptVec`); so for this motive the clause needs `vec`. Left open there: whether a
  nonzero `x` satisfies `vec`. Ours, compiled here (`PositivityOne.lean`): `x = 1` does, for every motive and every `W`
  with `HasScaling`, and with `q = tr 1` it meets all of `Motive.Fixed` at each spot above a prime outside the motive's
  exceptional set whose Frobenius lies in its subgroup. No bearing on `Grand.Sht`. Its `LICENSE.md` puts the Lean proofs under CC BY-SA 4.0 in
  one place and under MIT in another.
- Jihao Liu, "Global Langlands reciprocity and functoriality over function fields"
  (https://jihaoliu.org/abs/2612.0205/ ). Title and link only; not read. By its title it is about function fields, not
  number fields.
