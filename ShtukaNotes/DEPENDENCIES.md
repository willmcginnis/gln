# Which results depend on which shtuka-named object

For each of the 29 `Results.*` theorems, `dependencies.tsv` records whether one pass over the kernel
export detected a named object in the theorem's dependency closure. The closure of a theorem is every
constant reachable from its statement or its proof term by following references, through definitions and
through the proofs of the lemmas it uses. In a cell, `statement` means the object was detected from the
statement; `proof` means it was detected in the combined traversal of statement and proof but not from
the statement alone; `-` means it was not detected. The method section says why a missed detection
cannot be ruled out.

Being in the closure means the statement or the proof reaches the object through constant references.
It does not say how much of the argument rests on it.

| Object (how it was matched) | Results in which the pass detected it |
| --- | --- |
| `Grand.Sht` (exact name) | 24 of 29 |
| `Grand.Sht.leg₁` or `Grand.Sht.leg₂` (exact names) | 23 of 29 |
| `Grand.Shtukas` (exact name) | 23 of 29 |
| any name containing `ShtukaTheory.HeightedPlaceSystem` | 3 of 29 |
| any name containing `ShtukaTheory.Statement.ShtukaOf`, or ending in `GalRep.shtuka` | 3 of 29 |
| any name containing `ShtukasOverIntegers` | 0 of 29 |
| any name containing `FarguesFontaineRing` | 23 of 29 |

The pass detected `Grand.Sht` in none of `p_curvature_theorem`, `points_are_zeros_definition`,
`periodRings`, `arthurForm` and `genericTempered`. It detected the lattice objects in
`shtukas_definition` (from its statement), `weights_zero_one_iff_abelian_varieties` and
`section_conjecture_theorem`. For `shtukas_definition` it detected `Grand.Sht` but neither the legs nor
`Grand.Shtukas`. It found no declaration with `ShtukasOverIntegers` in its name anywhere in the traced
export, which is for commit `2e2c0bfdd88e`.

Not measured: the classical local objects `ArthurParameters.Carrier.Shtuka` and
`ArthurParameters.Ambient.Shtuka`. The run's pattern for them matched no declaration, so the table says
nothing about them.

## Method

One streaming pass over the kernel export `Results-solution.ndjson.zst` posted at
math.mit.edu/~drew/gln (sha256 `257599ce1ff67123c6f83d8e811325f8a4a8e78fc0b979e37ea6f631adcb9594`,
written by lean4export 3.1.0). The pass keeps one bit mask per expression: an expression's mask is the
union of its children's masks, a constant's mask is that of its declaration, and a declaration's mask is
the union over its type and value plus its own name's matches. This relies on the export listing each
expression after its children and each declaration after the declarations it uses. The pass read
1,714,615,667 lines and 2,375,809 declarations and reported no malformed line.

Its end line also reports 61,360 pending constants: references to a constant that was not yet defined at
that point in the stream. Such a reference adds nothing to the mask. In an export ordered by dependency
these are references from a declaration to itself or to its own block, but that was not checked one by
one, so their effect on completeness is not established. If any were a true forward reference, a count
above could be too low.

The pass was checked against an exact transitive closure computed separately on a prefix of the export:
9,338 declarations, 0 mismatches. That check used two unrelated marker constants, not the objects above.

Nobody else has reproduced these numbers. The export is the one checked by Sutherland for commit
`2e2c0bfdd88e`; the notes in this folder are written against `9924a353`.
Upstream issue 179 (https://github.com/constantterm/gln/issues/179) describes a traversal of the kernel's
dependency graph by another reader; comparing its counts with these would be one way to cross-check
them. That was not done here.

The table and this page were produced by AI models (Claude). No number theorist has read them. They are
not by, and not endorsed by, the author of the library.

## `SquareField` and `Joined`

The table has no column for the product-type objects `SquareField` and `Joined`; the kernel pass was not
rerun for them. A separate trace at the level of module imports, which is weaker than the kernel pass,
found that 79 of the 105 modules imported directly by `Results.Main` reach the module that defines
`Joined`. Importing a module does not mean a theorem uses the object.

That trace does not distinguish ranks. `RankOne.lean` proves that for `frank n = 1` the two projections
of `SquareField` are the same map; for `2 ≤ frank n` they are different maps (`Moved.lean`). The
table also has no column for `RepresentationHasShtuka`, the hypothesis of the main statement of
`ZeroHeightCurve.lean`.
