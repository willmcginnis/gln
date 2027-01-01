בס״ד

# GLn and the arithmetic tensor curve — local tests and zero clauses

1 January 2027 | Research note for review | AI-assisted | Apache-2.0 for the new source

[עברית](README-HE.md) · [Hebrew HTML](GLN-ATC.html) · [Lean audit](Verification.txt)

## What to read

* [289-290-Returns.md](289-290-Returns.md) gives the two-sided estimate, the precise period-circle comparison and the two marked coordinates. [Questions.lean](Questions.lean) contains answer289, obstruction and answer290_marked. [Examples.lean](Examples.lean) checks the concrete test time p log p + 1/log p against p log p + 1.
* [Analytic-bridge.md](Analytic-bridge.md) states the matching hypotheses. The exact positive-half-plane comparison is atPlaces_iff in [Satake.lean](Satake.lean), proved using normalized, order_identity and iff_zero_clause in [Completion.lean](Completion.lean).
* [277-Galois.md](277-Galois.md) proposes an extension covering every Galois base field in every rank of the question. [Orbit277.lean](Orbit277.lean) and [Pack277.lean](Pack277.lean) verify the abstract gap, normalizer and simultaneous Chebotarev steps. The complete application to the GLn rank-one square and toOne is a written argument requiring review.
* [Verification.txt](Verification.txt) records the versions, status and printed axiom dependencies. [SHA256SUMS](SHA256SUMS) lists the files in this distribution.

See [Canonical.lean](Canonical.lean) for the theta statement over GLn’s own cover and [ReturnKernel.lean](ReturnKernel.lean) for the two-sided estimate.

The application of OpenAI paper I is the choice of the exact scalar return lattice and the test it suggests. The local estimates themselves are proved from GLn's theta inequalities. The analytic theorem identifies predicates conditional on matched Euler data. Neither result identifies the two complete geometric constructions. No global RH theorem from either project is used to establish any calculation here.

## Reproduction

If you place the GLN-ATC-Bridges directory in a GLn checkout with the dependencies and Mathlib cache installed, run the grouped check from that checkout

```sh
lake env python3 GLN-ATC-Bridges/build/verify.py "$PWD"
```

The same check works from an independent checkout.

Lean 4.34.1, Mathlib v4.34.1 (d13f23b723b8a846827a245b89c10fc7d3f11612), Python 3. Use a clean checkout of [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) with the matching Mathlib dependency and its library cache already available. From that checkout run the following command, replacing the example absolute path by the extracted location.

```sh
lake env python3 /path/to/GLN-ATC-Bridges/build/verify.py "$PWD"
```

For just the eight modules using Mathlib alone, run in a Lean/Mathlib environment.

```sh
lake env python3 /path/to/GLN-ATC-Bridges/build/verify.py --portable
```

For an independent test with the original GLn module layout, after building the indicated GaussianModel imports into the Lean path, use the alternative below. This mode is supplied for reviewers. Local verification used the grouped mode above.

```sh
lake env python3 /path/to/GLN-ATC-Bridges/build/verify.py --upstream
```

The verification script creates its own build directory. It makes no changes to the checkout. The package omits dependency archives, compiled binaries and caches. To see exactly which assumptions are quantified, inspect the theorem declarations, especially Matching, Square, Agreement and PairedAgreement. The printed axiom lists summarize foundational dependencies. They do not erase hypotheses quantified in the statements.

## What the grouped check does

For a smaller import footprint the script concatenates selected dependency modules in dependency order using the section boundaries and new_file command from GLn's Challenge.lean. It keeps GLn declarations and proof bodies, uses the explicit Mathlib imports under build, and changes the adapter's import header to match. The source checkout is read only. In the final group of dependencies, build/cover.py hides two extra simp rules locally at the two theorems where batching would otherwise make the rules available earlier than in the original files. The Lean declarations and bodies of the imported results are unchanged. The 47-module base build is sufficient to check every theorem in Questions and Examples. Canonical.lean also uses 52 more GLn modules to construct the required flow and reductions with Theta.cover and the library reductions instance. Its assumptions are World, Integers.PrimeNumbers and a theta family. The prime number input is quantified. The proof of that input in GLn is not part of the grouped check.

The TwoFactor signature is restated in our own namespace from [Will McGinnis's question](https://github.com/constantterm/gln/issues/290). The marked theorem works for any such object and an equivariant partial field embedding containing theta. It does not build TwoFactor or a World, prove boundedness in the product, or assert a specialization checked against McGinnis's external ShtukaNotes branch. The written bridge to that branch consists of the two flow identities and the native second-leg embedding. The native theorem for issue 289 uses the theta orbit directly. Its identification with the name LegBundle.defect is explained in the note.

## Sources and provenance

* [OpenAI research update](https://github.com/openai/math/blob/main/history.md#december-31-2026), [paper I, prime-place lemma](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L25429-L25447), [formal target](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/GrandRiemannHypothesis.lean). The analytic predicate is adapted with a general type of places. The source theorem itself is not imported.
* [GLn definitions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Statement/Codes.lean), [depth and Liouville](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Sheaves/Reduction/Length.lean), [local distance](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Sheaves/Reduction/Defs.lean), [theta cover](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Integers/ThetaCode.lean).
* [#277](https://github.com/constantterm/gln/issues/277), [#289](https://github.com/constantterm/gln/issues/289), [#290](https://github.com/constantterm/gln/issues/290), [FlowBundles](https://github.com/willmcginnis/gln/blob/42da7866e54392309bb6e08d054a92ebb86fe55f/ShtukaNotes/FlowBundles.lean). Source labels are used for comparison, with no implication of endorsement or priority.
