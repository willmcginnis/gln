# An attempt to put Definition 2.5 on one object

Definition 2.5 of Scholze's notes [Shtukas over Spec(Z): Ein Jugendtraum](https://people.mpim-bonn.mpg.de/scholze/Jugendtraum.pdf)
has three clauses: (i) legs, (ii) a vector bundle, (iii) an isomorphism between the bundle and its
Frobenius pullback away from the graphs of the legs. `COMPARISON.md` records that each shtuka-named
object in this library has part of this. Three Lean files in this folder ask whether the parts can be
put on one object. They cannot, as far as these files get.

Everything defined in the three files is this folder's own definition, written on top of the library.
None of it is the library's, and none of it is Scholze's. The encodings are choices that nobody has
validated; in particular, "agree away from the graphs" is encoded with the library's `distAt`, which may
not be the right notion. Nothing here is a definition of absolute shtukas.

## `Candidate.lean`

- `PartialShtuka X` (ours): clause (i) plus a Frobenius on each side. It has a domain, a parameter
  object `S`, finitely many legs as partial field embeddings into `S`, real-time maps `frobX` and
  `frobS`, and the condition that the legs intertwine them.
- `AbsoluteShtukaCandidate X` (ours): extends it with a product object `XS` with two projections and a
  map `FS`, a divisor `Γ i` for each leg, a bundle `E` of some rank, and clause (iii) in the form
  `distAt V (FS ξ₀ E) E = 0` for every divisor `V` disjoint from all `Γ i`.
- `grandPartial L n : PartialShtuka L` is inhabited from the library: the domain is `legField L n`, `S` is
  `Grand.Sht`, the legs are `leg₁` and `leg₂`, and the two Frobenius maps are the library's `frob L` and
  `Sht.flow`. `LegsDiffer.lean` proves that the two legs are different maps.
- `GrandCompletion L n` (ours) is the structure of everything that would have to be added to
  `grandPartial` to get an `AbsoluteShtukaCandidate`. The file constructs no term of it. The file does
  not use two product-type objects of the library that were found after it was written and have been
  read only at the level of their declarations: `SquareField L n`
  (GaussianModel/FormsAsCovers/ShtukaSquare/Density/Square.lean:128), a `Lin` with two embeddings `fst`
  and `snd` of `Grand.Sht`, and `Joined L n` (GaussianModel/FormsAsCovers/ShtukaGraph/JointVariety/Defs.lean:16),
  a structure with embeddings of `Grand.Sht` for two ranks that agree on `leg₁` and `leg₂`. Whether
  `GrandCompletion` can be filled from either is not known.
- `LatticeShtuka W ρ θ` (ours) packages what the library's `RepresentationHasShtuka W` gives for one
  representation: a trace form and a family of boxes satisfying `ShtukaOf` at every index and positive
  scale. `latticeCandidate` builds it from a hypothesis `h : RepresentationHasShtuka W` and that
  statement's own hypotheses on `ρ`. The file does not import the library's proof of that statement.
- `LatticeShtuka.frobenius_iso`: for Frobenius elements `F` at places `ω` (`FrobAt W ρ ω F`) and
  exponents `j`, conjugation by `F i ^ j i` is bounded with constant 0, in the fibre at `ω`, from the
  family at scale `p^j · s` to the family at scale `s`, and its inverse in the other direction. This is
  the `frobenius` field of `ShtukaOf`, restated.
- `LatticeShtuka.tr_ne_zero`: for `V` finite-dimensional and nontrivial, the trace form is not zero.

## `LocalGlue.lean`

This file sets the library's local object `ArthurParameters.Ambient.Shtuka` beside the lattice family.

- `padicLocal p` (ours): the library's structure `Local` has an instance at every rational prime.
- `incl_empty`, `frob_empty`: with the empty index set `T`, the Frobenius condition of an
  `Ambient.Shtuka` has no modification in it. `det_wt`: the central matrix `wt` of the modification has
  determinant the uniformiser to the power `T.card`. `det_incl`: `incl T A A'` has determinant
  `det A * ϖ ^ T.card * det A'`.
- `standard F m T J` (ours), for `T.card ≤ m`: a term of the library's `Ambient.Shtuka` for any `T`. It
  uses identity frames and carries no arithmetic.
- `GlobalFamily W ρ θ m` (ours): a `LatticeShtuka` together with a finite set `S` of places and a local
  shtuka at each. Three fields are assumptions and are marked so in the file: the local field has the
  residue size of the place, the local rank is the dimension of the representation, and every Frobenius
  at a chosen place has integer trace equal to the trace of the local `γ`. No map from the lattice
  family to the local object is constructed.
- `GlobalFamily.ofLattice`: the case `S = ∅`, where the assumed fields hold vacuously; it has 0 legs.
  `GlobalFamily.ofPlace`: one place and `T.card` legs, given the local field, `γ` and the two
  arithmetic assumptions as arguments. No term with a leg is built without those arguments.
- `GlobalFamily.trace_isInt`: a place in `S` has integer Frobenius traces.

## `FlowBundles.lean`

This file stays on the base `L` of `Grand.Sht` and does not build a product.

- `LegBundle L n` (ours): a "bundle" is a subobject `Z : L.Sub Unit` in the leg field with the
  library's `Bdl` property. The structure imposes no rank condition (`⊥` qualifies), although the file's
  header calls it rank one. `twist ξ` (ours) is `frob L ξ Z`. `defect V ξ` (ours) is
  `distAt V (twist ξ).Z Z`. `IsFixed` (ours) says every twist is the bundle itself.
- `ht_twist`: the twist multiplies height by `exp ξ`. `flow_leg₁`, `flow_leg₂`: on each leg, the flow
  of `Grand.Sht` is the twist.
- `isFixed_iff_neutral`: a bundle is fixed exactly when it is `Neutral` (height zero).
- `unit` is fixed. `theta s` is the library's theta family as bundles; `theta_twist` says the twist
  shifts `s`; `exists_theta_not_fixed` gives one that is not fixed and has positive height.
- `legs_ne_of_not_fixed`: if the twist by `log |det g|` moves the bundle for some `g ∈ linearGL n`, its
  images under the two legs differ.
- `theta_defect_le`: the library's `Theta.congruent`, restated. There is a constant `C` such that for
  every `h > 0`, for all but finitely many primes `p`, every `t` and every `j ≥ 1`, the defect of
  `theta t` at the divisor `(h · exp t · log p) • div p` and time `j · log p` is at most `C · h`. This is
  a bound at the primes. It is not an isomorphism away from a graph.
- `defect_eq_zero_of_isFixed` takes `distAt V Z Z = 0` as a hypothesis.

## Clause by clause

| Clause | From `Grand.Sht` (`grandPartial`, `FlowBundles.lean`) | From the lattice statement (`LatticeShtuka`, `LocalGlue.lean`) |
| --- | --- | --- |
| (i) legs | the library's `leg₁`, `leg₂` | none in the lattice family; the library's local `Ambient.Shtuka` has the index set `T`; our `GlobalFamily` adds a set of places |
| (ii) bundle | ours: `LegBundle`, a subobject of the unit object with `Bdl`, with no rank condition | the library's lattice family; the local term we build is `standard`, with identity frames |
| (iii) Frobenius identification away from the legs | not obtained: a height law and a bound at the primes | the library's `frobenius` field at every good prime, and the local Frobenius condition; the link between the two is an assumed field |
| One object with all three | none: this file builds no product and does not use the library's `SquareField` or `Joined` | none: a container with assumed fields |

No term of `AbsoluteShtukaCandidate` is constructed, and no single object in these files carries all
three clauses without an assumption standing in for one of them. Whether such an object can exist is a
mathematical question these notes do not settle.

This page was written by AI models (Claude). No number theorist has read it. It is not by, and not
endorsed by, the author of the library or the author of the notes.
