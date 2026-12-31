# Contributed results

Results that other people posted on the two upstream issues these notes opened (238 and 277), with what was checked
here. Nothing on this page is ours unless it says so. Each statement is marked:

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
IO were left out and never run, and no script from any archive was run.

Who ran what. A "reviewer run" is a separate automated run on the same machine. Compiled in a
reviewer run and then again by us, with the same result: the native tests of the three follow-up archives (`Bridge238`,
`Dichotomy238`, `ProjectNative238`, `OtherSide277`, `SLCheck`, `SLNative`, `AreaSquare`), asystemoffields' 18 modules,
and every other file named on this page that uses the library except the two that follow; manuel-84's seven modules
were also compiled by us. Compiled by us only: `BaseNonzero.lean`, and `ZeroExampleBridge.lean` as a file (its theorem
was also compiled inside a check file of ours). Compiled in one reviewer run only, not rerun by us: the
grouped modules of itzikgolo's four archives (23, 11, 15 and 6 modules) and the second target of asystemoffields'
repository.

The third-party files carried in `Contributed/` are unmodified copies, except the two in `patched-by-us/`. Each author's
folder has a `SOURCE.md` and the author's licence, except manuel-84's, which had none (licence request pending).
`ours-on-top/` is ours. The
large "grouped" modules of each archive (copies of library material that the authors use to check their arguments
without the library) are not carried, for size; `SOURCE.md` gives the archive link and hash.

## itzikgolo: four archives, Apache-2.0

### GLN-238-Theorem-D (issue 238, 2026-12-31 11:46 UTC)

Source: https://github.com/constantterm/gln/issues/238#issuecomment-8253072037 . Folder: `Contributed/itzikgolo-GLN-238-Theorem-D/`.

- Compiled here (reviewer run): its 23 Lean modules compile on their own, standard axioms. Its headline `positive_of_D` says that
  `RepresentationHasShtuka W` gives an element of finite positive height on a finite nonempty domain.
- Compiled here: its test against the library, assembled by hand without its `headline_image` theorem and that
  theorem's import (not tested), stops as written at an instance-search limit and compiles with
  `set_option synthInstance.maxHeartbeats 400000` added; standard axioms. See `OPEN-ITEMS.md` item 1(b).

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
`Contributed/manuel-84-Finite-Height-Arithmetic-Witness/`. **Licence request pending. No licence was attached and permission has not been granted; issue 238 is the venue for the request. The files will be removed or relicensed according to the author's answer.**

- Compiled here: the seven modules (namespace `Height11`, Mathlib only) compile against the library's Mathlib version;
  every axiom report printed, for 31 of its theorems, lists only standard axioms.
- Ours, compiled here: `Contributed/ours-on-top/ZeroHeightM84.lean`, a second proof of
  `exists_ht_ne_zero_of_theoremD` through that input (the curve y² = x³ − x + 1 at ℓ = 5, Frobenius at 7 and 11, no
  complex multiplication); four axiom reports, standard axioms.

## jaradfor: written sketch (issue 238, 2026-12-31 04:35 UTC)

Source: https://github.com/constantterm/gln/issues/238#issuecomment-8244314677 . Nothing carried.

- Read: each library declaration the sketch names exists with the statement it relies on; its deductions were not
  checked and it is not formalised. See `OPEN-ITEMS.md` item 1(a).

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
