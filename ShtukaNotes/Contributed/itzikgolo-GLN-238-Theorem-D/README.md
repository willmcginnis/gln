בס״ד

# A finite positive height from Theorem D · GLN #238

[Question](https://github.com/constantterm/gln/issues/238) · [GLN revision](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) · [Mathematical argument](Proof.md)

## What a reviewer can check

The central result in [Answer238.lean](Answer238.lean) is

```lean
theorem positive_of_D {W : ShtukaTheory.HeightedPlaceSystem}
    (hD : ShtukaTheory.Statement.RepresentationHasShtuka W) :
    ∃ Ω : Type, Finite Ω ∧ Nonempty Ω ∧ ∃ X : W.L Ω, 0 < W.ht X ∧ W.ht X ≠ ∞
```

The displayed type uses `open scoped ENNReal`. The arithmetic input in the [earlier discussion](https://github.com/constantterm/gln/issues/238#issuecomment-8247320357) has been discharged. The initial proposal used Frobenius at 7 and a CM action. This argument uses 11 instead of 7, and a second test at 5, with no CM action as input. The project’s [headline statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/ClassicalResults/Assembly/MainTheorems/Shtukas.lean#L7-L14) includes D on the same witness W. One can therefore strengthen that conclusion while retaining the same witness. We have not reverified the proof of the headline itself.

| Start here | What it checks |
| --- | --- |
| [Count238](Count238.lean), [Tate238](Tate238.lean), [ArithmeticClosed](ArithmeticClosed.lean) | Point counts at every rational place of norm above 3, arithmetic Frobenius, inertia, continuity and the construction of the test representation using GLN's actual theorems. |
| [Review238](Review238.lean) | Comparison, exact depth, the uniform gap contradiction, density, and the passage from a canonical shtuka to a neutral-input gain. Search for `curve_gap` and `neutral_gain`. |
| [Answer238](Answer238.lean) | `positive_of_D`, `impossible_zero`, `image_of_D`, `robust_of_D`, and `gain_of_shtukas`. The additional theorem `gap_witness` supplies actual boxes with the multiplicative gap bound. Of the five listed theorems, only the last asks for `W.HasShtukas`. |
| [HNStep238](HNStep238.lean) | The height of a finite output step exceeds half the height of one fixed positive input object for every sufficiently large scale and every weight. The step may vary. |
| [DirectGeneric238](DirectGeneric238.lean) | A transfer to the actual `Generic.sub` given a map into the chosen generic space, height compatibility and D. This does not construct the map for an arbitrary G. |
| [FixedImage238](FixedImage238.lean) | Changing the places. A suitable second realisation of the same embedding supplies a neutral family with a positive finite output, and the original system inherits this gain. See `HasRealisation` for the precise premise. |

## Optional independent result for the optimization approach

[CoreGap238.exists_iff_rational_gain](optional-core/Gap238.lean) gives a converse to the criterion in [ZeroHeightRound3](https://github.com/willmcginnis/gln/blob/f1fc6a76f98e3454615b5caf63c6736b330683a0/ShtukaNotes/ZeroHeightRound3.lean#L145-L180). For fixed neutral marks and effective pairwise disjoint divisors, a non-neutral core at some real slope is equivalent to a single witness beating every neutral competitor by a uniform positive rational margin at a rational slope in a bounded open interval. The slope can change. This is an equivalence and supplies no particular geometric witness. The argument is independent of the arithmetic proof. [Verification and scope](optional-core/README.md) are separate. Set `WITH_CORE=1` on the main verification command to include it.

## What remains to check

For a general embedding alone the existence of a suitable second realisation is an additional mathematical question. In [the project’s construction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Model/Main.lean) we propose choosing the good places before building the world, keeping the given underlying embedding. [The adapter](native/Native238.tail) is a **draft for full-import testing**. None of its four declarations is counted in the standalone results. In particular this package makes no unconditional formal claim for every arbitrary `In` or every generic space. It does not verify the broader Langlands or Riemann claims.

For a reviewer with the original GLN checkout already built, run from its root, choosing a fresh output filename.

```bash
kit=/absolute/path/to/GLN-238-Theorem-D
python3 "$kit/native/generate.py" > Issue238.lean
lake env lean Issue238.lean
```

An error in the generated file may mean import differences, names or instance resolution. Please report the first error, GLN revision, and the result of the four final axiom checks if successful. The script writes the proposed file only to stdout. It never changes the original files.

## Reproduce the standalone build

Use Linux, Python 3.9+, Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52) and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) with its matching dependencies. The script does not fetch dependencies. From that Mathlib directory, run

```bash
kit=/absolute/path/to/GLN-238-Theorem-D
LEAN_NUM_THREADS=2 bash "$kit/verify.sh"
```

Set `GLN_SOURCE` to a clean checkout of the indicated GLN revision for optional source comparisons. To run just the source and axiom-report checks without Lean, use

```bash
python3 "$kit/audit_sources.py" /path/to/gln
python3 "$kit/check_reports.py" "$kit/evidence"
```

The local check used the modules in [modules.txt](modules.txt) with cached intermediate oleans. [The evidence directory](evidence) includes individual compiler logs, empty when silent. The first four modules are reused from the earlier checked build. The bundled sources cover 201 distinct GLN files with imports regrouped, plus 27 verbatim extracts from 12 files for the embedding interfaces. The original `ForMathlib.Compatibility.MemLp` import is omitted in the grouped Mathlib environment. Source-body comparisons and selected definition matches are logged in [source-comparison.log](evidence/source-comparison.log). `Challenge.lean` is only a text reference. No proof is imported from it. The GLNBase simp-attribute warning is nonfatal. A first pass through EllGood hit the elaborator’s instance-search limit. The grouped module raises that resource limit without changing the source proof.

[ReplayPublic.lean](ReplayPublic.lean) adapts Lean's own replay tool. It reads all three parts of each target in [replay.txt](replay.txt), loads dependencies at exported level, and replays the target's private constant set in the Lean kernel. This shares the Lean kernel and trusts the compiled imports. An optional `STOCK_CHECK=1` asks for an additional stock leanchecker run on all modules. It is resource intensive and is outside the reported checks. The printed axiom reports allow only `propext`, `Classical.choice`, and `Quot.sound`. Hypotheses such as D are visible in the theorem types and must be inspected separately.

## Credit and reuse

This AI-assisted follow-up was prepared for itzikgolo. It builds on [willmcginnis's comparison lemmas](https://github.com/willmcginnis/gln/blob/f1fc6a76f98e3454615b5caf63c6736b330683a0/ShtukaNotes/DerivedFlagsClosed.lean) in the opening part of Review238 and [jaradfor’s relative-anchor observation](https://github.com/constantterm/gln/issues/238#issuecomment-8244314677). [Manuel Persico](https://github.com/constantterm/gln/issues/238#issuecomment-8250831167) supplied a parallel 5-adic construction at 7 and 11. His integral-to-rational conversion is a useful precedent for the continuity step here. This package uses the 3-adic curve throughout. GLN source bodies come from constantterm/gln. The grouping and local interfaces are modifications for review. See [LICENSE](LICENSE) and the notice in ReplayPublic.lean. No upstream endorsement is implied.
