בס״ד

# Can the height vanish everywhere? A fixed-image argument for GLN #238

This AI-assisted follow-up for itzikgolo concerns [willmcginnis's question](https://github.com/constantterm/gln/issues/238) at [9924a353](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). All domains below are finite and nonempty. The question has two scopes.

* **Any given W.In S.** There is a sharp dichotomy. Either height vanishes everywhere or every pair of interior rank and finite nonnegative height occurs. This uses just the underlying embedding and the height equation. It does not decide whether a bare example in the first branch exists.
* **The generic image with the project hypotheses.** Given the same ambient world, sheaves, places and a zone system with tables, plus the two arithmetic inputs described below, the second branch holds for **every** given Gaussian datum G. For example, there is an X with Generic.sub X of rank 1/2 and height 1. It is nonneutral. The result also applies to an original W with its own given sites over this ambient structure.

See [Argument.md](Argument.md) for the product formulas, amplification and independent rank controls. The [earlier D argument](https://github.com/constantterm/gln/issues/238#issuecomment-8253072037) is included under [prior](prior/README.md).

## Why the choice of sites is legitimate

Fix the original embedding J first. With [tables and stages](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Model/Stages.lean#L97-L105), choose auxiliary sites satisfying the required almost-everywhere condition. One choice suffices for every embedding in this ambient setup. Use [modelInCategory](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Model/CategoryWithReadings.lean#L207-L219), whose underlying map is J itself. On this auxiliary system, stages give scaling and then shtukas. The earlier argument produces a finite positive output in the original image. It is therefore enough to compare heights through that image. At no point do we infer that the original sites have scaling.

For the specific Gaussian construction use [insideGeneric](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Model/GaussianModel.lean#L117-L135). The neutral-input conclusion on an original system uses agreement of the HN operators. We use the same zones for that claim. The rank and height claim allows different original zones.

## What to check first

| Target | File and declaration | Quantifier that matters |
|---|---|---|
| Basic dichotomy | [Mini238.lean](Mini238.lean), height_dichotomy | The domain can vary with the target. |
| Simultaneous range | [Uniform238.lean](Uniform238.lean), uniform_image and uniform_original | A single domain chosen before q and t covers the whole bounded rectangle away from ranks 0 and 1. |
| Transfer to a given J | [Project238.lean](Project238.lean), common_scaling_sites, realise_from_tables, all_images | J is fixed before any auxiliary construction. |
| Original W | [Project238.lean](Project238.lean), original_spectrum and original_neutral | No D or scaling assumption on the original W. |
| Generic model | [Project238.lean](Project238.lean), generic_positive, generic_exact, generic_uniform | G is given, not chosen as an output. |
| HN lower bounds | [Bound238.lean](Bound238.lean), bounds_of_realisation and [Project238.lean](Project238.lean), generic_hn | For neutral inputs, one strictly positive finite step. Separately, with unrestricted input, any prescribed finite threshold is exceeded at every sufficiently large scale for every weight. |

The arbitrary bound concerns the height of an output step. The input rank can be prescribed. The step and output may depend on the scale and weight. Nothing here constructs an explicit finite array of numerical coordinates for X or proves a bound for Avg.core.

## Local verification boundary

The checked end-to-end argument in Project238.lean explicitly assumes:

1. A zone system Z on the given ambient world with HasTables Z. For the project's Base, the intended source is [Tied.hasTables](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Model/Tables.lean#L11-L27) applied to B.tied.
2. [PrimeWeights](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/ClassicalTheorems/Main.lean#L12), used for the route from stages to scaling.
3. [Chebotarev](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Galois/Main.lean#L4), used for the route from scaling to shtukas.

These are real mathematical dependencies. A Lean axiom report does not list hypotheses in a theorem's type. We have not locally rechecked the project's upstream derivations of these three inputs, the existence of a Base or the complete GLN library. The basic dichotomy needs none of these three inputs. The application of the dichotomy under D on W needs no new model hypotheses.

The grouped build and its Lean kernel replay are local checks. Replay runs Lean's own kernel on compiled declarations. It is not an independent implementation of Lean. Consult [the top-level build log](evidence/Project238.log) for signatures and axiom reports and [the replay log](evidence/Project238.replay) for coverage.

## Reproduce the audit

With Python 3.9+, use the following from the unpacked folder for a quick integrity and evidence check.

```bash
sha256sum --quiet -c SHA256SUMS
python3 prior/check_reports.py prior/evidence
python3 check.py
```

To compare against the original source, use a checkout of constantterm/gln at revision 9924a353b78b2920c20fdf585ae0e302d6206451.

```bash
python3 prior/audit_sources.py /path/to/gln
python3 check_sources.py /path/to/gln
```

The first script checks the earlier 201 file bodies and selected definitions against the source. The second checks the additional 236 source hashes (201 regrouped bodies match and 35 differences are documented), reproduces [changes.diff](changes.diff) and checks the relocated PrimeWeights class. Grouping strips imports, adds sections and closes scopes. The recorded changes include qualification, visibility, simplification and proof adjustments, a partial EmbeddingsHeights file and explicit PrimeWeights parameters in the scaling chain. Review the diff before relying on the grouped build. Imported libraries can affect elaboration, tactics and typeclass search even with identical text.

To build the local version on Linux use Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52), a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and its dependencies.

```bash
MATHLIB_DIR=/path/to/mathlib4 GLN_SOURCE=/path/to/gln bash verify.sh
```

This uses a fresh temporary output directory. It needs no GLN build artifacts. GLN_SOURCE enables source comparisons and may be omitted for an offline build. The build runs the earlier modules followed by [targets.txt](targets.txt), then replays [replay.txt](replay.txt). Project238 imports the geometry and arithmetic chains and repeats the application lemmas with the full embedding definitions to avoid mixing in the earlier interface extracts.

## Independent check on a complete GLN build

The three files below are prepared for a prebuilt, clean GLN checkout. Their original import paths have **not been run here**. The local grouped build is the tested route.

* [Bridge238.lean](Bridge238.lean) is the priority test. It isolates the fixed-embedding argument and uses the project’s own imports for all three dependencies. Run it first.
* [Dichotomy238.lean](Dichotomy238.lean) has the same proof body as the checked Mini238.lean. This is the separate elementary test.
* [ProjectNative238.lean](ProjectNative238.lean) imports GLN directly. Its final wrappers use the project's global instances and B.tied.hasTables. They remain pending a full native test.

From that GLN checkout run `bash /path/to/GLN-238-Spectrum/native.sh`. It checks the Git revision, runs Lean on temporary copies, and keeps the logs outside the source tree. The useful results to share are the first error, if any, the Lean version, and the printed theorem signatures and axiom reports. No script posts anything.

## Provenance

Prepared for itzikgolo with AI assistance. Credit to willmcginnis for the question and comparison lemmas, jaradfor for the relative-anchor observation, and manuel-84 for the parallel arithmetic construction. See [the earlier notes](prior/README.md) for links and details. The GLN bodies are from constantterm/gln with modifications as described above. See [LICENSE](LICENSE) and the notice in [ReplayPublic.lean](prior/ReplayPublic.lean). This bundle makes no claim of endorsement by a project maintainer or of verification of the headline conjectures.
