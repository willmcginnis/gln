בס״ד

# A second flow for the two whole copies in #277

[Mathematical argument](ShtProof277.md) · [Issue](https://github.com/constantterm/gln/issues/277) · [Question in the notes](https://github.com/willmcginnis/gln/blob/2562e873cf8eb413466d36b07b0b165e3524d13c/ShtukaNotes/OneSidedGeneric.lean#L358-L366)

**Start with [Final277.lean](checked/Final277.lean) and [its printed type](evidence/Final277.log).** The theorem gives a unique swap, the missing action, additivity and commutation on the generated subobject. Its hypotheses include the inclusion identities for a point-data pair, packings, a dense family, two explicit entropy estimates and the time laws. The proof uses one ultralimit of constants. It also shows why agreement on constants suffices. No orbit estimate is assumed.

## What has been checked

Lean 4.34.1 compiled the ten files in the original grouped calculation. A separate [kernel replay](evidence/ReplayOriginal.log) rechecked their 276 declarations together over the already imported GeometryB environment. This count includes definitions and adaptations from the sources. The printed theorem reports in [evidence](evidence) use only propext, Classical.choice and Quot.sound. This replay does not certify the imported environment or the full project. The two numerical estimates, the dense set, and the packing property enter as hypotheses. How to instantiate them for Grand.Sht is explained in the proof.

| Checked step | Module |
|---|---|
| One ultralimit of constants and the hull inequality | Transfer277Grouped, DirectHull277 |
| Binomial amplification, dense approximation and packing | Amplify277, CoreMax277, Codes277 |
| Preservation of mixed ranks, unique lifting and commuting actions | Mixed277Core, GroupedAdapter277 |
| Quotient systems, power ranks and entropy normalization | Systems277 |
| Integrated conditional result | Final277 |
| Generated subobject using the point-data construction and original restriction of codomain | Generated277 |

The [additional theorem](checked/Generated277.lean) proves the swap and OtherSide directly for the grouped copy of genericSpec₀. It uses the original definitions of both maps, the closed generated subfield and the restriction of codomain. The inclusion and generatedness are now derived from the construction. The theorem still takes packing, density, both analytic estimates, the fixed constants and the time laws as hypotheses. The [printed type](evidence/Generated277.log) shows the full list. The native test uses the original definitions directly.

## Independent native check requested

[OtherSide277.lean](native/OtherSide277.lean) is the **untested native port**. It uses the original imports in place of the grouped definitions and ends with a short specialization to the exact object from the notes. It has not been run against a full GLN checkout here. The useful feedback is the first error, if any, or the printed axiom reports, especially for `sht_otherSide`. A failure to elaborate this port should be distinguished from a mathematical counterexample.

From Linux with a built [GLN checkout](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) and [the notes](https://github.com/willmcginnis/gln/tree/2562e873cf8eb413466d36b07b0b165e3524d13c/ShtukaNotes), run

```bash
bash test-native.sh /path/to/gln /path/to/willmcginnis-gln
```

The script uses a temporary directory for the two add-on modules. The native test needs both GLN import trees to have been built. It does not publish anything.

## Reproduce the grouped calculation

Use a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and its dependencies matching Lean 4.34.1. The grouped route needs no full GLN checkout. It compiles from the included source with fresh output files. This can take significant time and memory.

```bash
MATHLIB_DIR=/path/to/mathlib4 bash verify.sh
```

The eight support files under base are from the previously released [grouped calculation](https://github.com/constantterm/gln/issues/238#issuecomment-8255527411). Their imports, sections and some proofs were adapted. See base-changes.diff for the body differences in GeoOne through GeometryB. The additional comparison below checks the full-file hashes of eight pinned upstream files and 37 selected excerpts, including documented edits. It covers the new excerpts rather than all base declarations.

```bash
python3 audit277.py /path/to/gln /path/to/willmcginnis-gln
```

Written with AI assistance. Thanks to willmcginnis for the question, definitions and construction. GLN source excerpts and adaptations are credited in the files and licensed under Apache 2.0. The replay driver adapts the Lean checker. See LICENSE and the attribution at the top of Replay277.lean. There is no claim about the author's intentions or the headline conjectures.
