# An attempt to put Definition 2.5 on one object

Definition 2.5 of Scholze's notes [Shtukas over Spec(Z): Ein Jugendtraum](https://people.mpim-bonn.mpg.de/scholze/Jugendtraum.pdf)
has three clauses: (i) legs, (ii) a vector bundle, (iii) an isomorphism between the bundle and its
Frobenius pullback away from the graphs of the legs. `COMPARISON.md` records that each shtuka-named
object in its table has part of this, or an analogue of a part. Ten Lean files in this folder ask whether the parts can be
put on one object. They cannot, as far as these files get.

Everything defined in the ten files is this folder's own definition, written on top of the library.
None of it is the library's, and none of it is Scholze's. The encodings are choices that nobody has
validated; in particular, "agree away from the graphs" is encoded with the library's `distAt`, which may
not be the right notion. Nothing here is a definition of absolute shtukas.

## `Candidate.lean`

- `PartialShtuka X` (ours): clause (i) plus a Frobenius on each side. It has a domain, a parameter
  object `S`, finitely many legs as partial field embeddings into `S`, real-time maps `frobX` and
  `frobS`, and the condition that the legs intertwine them.
- `AbsoluteShtukaCandidate X` (ours): extends it with an object `XS` (no product property is required of it) with two projections and a
  map `FS`, a divisor `Γ i` for each leg, a bundle `E` of some rank, and clause (iii) in the form
  `distAt V (FS ξ₀ E) E = 0` for every divisor `V` disjoint from all `Γ i`.
- `grandPartial L n : PartialShtuka L` is inhabited from the library: the domain is `legField L n`, `S` is
  `Grand.Sht`, the legs are `leg₁` and `leg₂`, and the two Frobenius maps are the library's `frob L` and
  `Sht.flow`. `LegsDiffer.lean` proves that the two legs are different maps.
- `GrandCompletion L n` (ours) is the structure of everything that would have to be added to
  `grandPartial` to get an `AbsoluteShtukaCandidate`. The file constructs no term of it. The file was
  written before the library's product-type objects `SquareField L n` and `Joined L n` were found.
  `SquareCandidate.lean`, below, takes up the first.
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
- Added 2027-01-01, `FrobeniusAgreementRigid.lean`: in this encoding exact agreement is rigid. A leg bundle whose defect
  at one nonzero time is zero at every divisor outside a finite set is fixed, and so is one whose defect at one nonzero
  time is zero at `c p • div p` for all but finitely many primes `p`, when the thicknesses `c p ≥ 0` are not summable.
  So clause (iii) cannot be met in this encoding by exact vanishing of `defect` off finitely many divisors for a bundle
  that is not fixed. What is left is approximate agreement. The statements here are `theta_defect_le` and, since 2027-01-01,
  `theta_defect_tendsto_iff` and `theta_defect_ge` in `Contributed/ours-on-top/ThetaReturn.lean`, for theta bundles only;
  those two rest on itzikgolo's contributed modules (`CONTRIBUTED.md`).

## `SquareCandidate.lean`

The library has a product-type object built from `Grand.Sht`: `SquareField L n`
(GaussianModel/FormsAsCovers/ShtukaSquare/Density/Square.lean:128), a `Lin` with two embeddings `fst` and
`snd` of `Grand.Sht`. The pair is a square in the library's sense (`IsSquare`, same file, line 18): the
two embeddings agree on `legFunctions`, and they satisfy an inequality against the action of the global
points. The library's `hom_ext` and `exists_lift` make it universal among squares in complete models. By
reading, `legFunctions` is the subfield of `Grand.Sht` fixed by the global points, and both legs lie in
it (the library's `legFunctions_legs`). So this is a square of `Grand.Sht` over a base that contains the
legs. It is not a product of a base with a parameter object.

The file assumes `[World L] [Arith L] [HasField n] [NeZero n]`.

- `frobSquare ξ` (ours): an endomorphism of the square that is `Sht.flow ξ` on both factors
  (`frobSquare_fst`, `frobSquare_snd`). It is chosen from `exists_frobSquare`, which applies the
  library's `exists_lift` to the library's `IsSquare.flow`. `frobSquare_unique`: an endomorphism that is
  `Sht.flow ξ` on both factors equals it. `frobSquare_add`, `frobSquare_zero`: it is additive in `ξ`
  and is the identity at 0. `exists_frobSquare_ne_id`: for some `u` it is not the identity.
- `exists_actSquare`: for `g`, `g'` with equal determinant, some endomorphism of the square is the
  action of `g` on the first factor and of `g'` on the second.
- `fst_leg₁`, `fst_leg₂`: for `Z` in the leg field, each leg gives the same element of the square
  through `fst` and through `snd`. `exists_squareLeg_ne'`: for some `Z : L.Sub Unit` in the leg field,
  the two legs give different elements of the square. `frobSquare_leg₁`, `frobSquare_leg₂`: on the
  image of each leg, `frobSquare ξ` acts as `frob L ξ` on the argument.
- `frob_fixed_of_partial`: let `p` embed `Grand.Sht` in a model with `Tensor`, and let `F` be an
  endomorphism of that model with `F (p Y) = p (Sht.flow ξ Y)` for every `Y` and
  `F (p (leg₁ Z)) = p (leg₁ Z)` for every `Z` in the leg field. Then `frob L ξ Z = Z` for every `Z` in
  the leg field.
- `not_exists_partial_frobSquare`: for some real `u`, no endomorphism `φ` of the square has
  `φ ∘ fst = fst` and `φ ∘ snd = snd ∘ Sht.flow u`. The proof combines the previous lemma with
  `fst_leg₁` and with the library's theta family, which `frob L u` translates and which is not
  constant.
- `SquareShtukaData` (ours): two embeddings of `Grand.Sht` into an object `XS` (any `Lin` with `Tensor`; no
  product property is required of it) that agree on both legs, and a flow on `XS` that is additive and acts on the
  image of each leg, through the first embedding, as `frob` on the argument. It has no bundle and no clause (iii). `grandSquare` is its term built from `SquareField`
  and `frobSquare`.
- `SquareCompletion` (ours) lists what clauses (ii) and (iii) would need on the square, in the encoding
  of `Candidate.lean`: a `Degrees` structure on `SquareField L n`, two divisors `Γ : Fin 2 → Div` (no condition tying them to the
  graphs of the legs is imposed), a bundle,
  and a nonzero time at which the Frobenius pullback of the bundle agrees with the bundle at every
  divisor disjoint from those two. No term of it is constructed. Under the file's hypotheses Lean
  finds `Tensor` and `Complete` instances on `SquareField L n` and finds no `Degrees` or `World`
  instance on `SquareField L n` or on `Grand.Sht` (checked with `inferInstance`; the check is not a
  file in this folder). The library's `Bdl` and `distAt` need `Degrees`, so these notes could not
  state a bundle or clause (iii) on the square.
- `thetaSquare s` (ours): the theta family through the first leg, as a subobject of the square.
  `frobSquare_thetaSquare`: `frobSquare u` sends `thetaSquare s` to `thetaSquare (s + u)`.
  `exists_thetaSquare_moved`: for some `s` and `u`, `frobSquare u` does not fix `thetaSquare s`.
- `act_eq_of_fst_eq_snd`: if `fst = snd`, every `g` of determinant one fixes every element of `Grand.Sht`.
  Whether `fst` and `snd` are different maps is not settled in that file; for `frank n = 1` they are
  the same map (`RankOne.lean`), so there `not_exists_partial_frobSquare` says nothing about a second
  factor: with `fst = snd` its two conditions on `φ` give `fst = fst ∘ Sht.flow u`.

## `PartialFrobenius.lean`

Lean, compiled. The obstruction of `frob_fixed_of_partial` stated for any model, and applied to the
library's `Joined L n`. All statements assume `[World L] [Arith L] [HasField n] [NeZero n]`.

- `not_exists_partial_of_leg₁`: for every `Ω : Lin` with `Tensor` and every embedding `p` of `Grand.Sht`
  in `Ω`, there is a real `u` such that no endomorphism `F` of `Ω` has both `F ∘ p = p ∘ Sht.flow u`
  and `F (p (leg₁ Z)) = p (leg₁ Z)` for every `Z` in the leg field. `not_exists_partial_of_leg₂` is the
  same with `leg₂`. So in every such model, for some time `u`, no endomorphism acts as `Sht.flow u` on the
  copy of `Grand.Sht` while holding a leg of that copy fixed; at `u = 0` the identity does.
- `Joined.not_exists_partial_left`: for every `J : Joined L n`, there is a real `u` such that no
  endomorphism `F` of `J.Ω` has `F ∘ J.left = J.left ∘ Sht.flow u` and `F ∘ J.right = J.right`. The
  proof uses `J.leg₁`: the two factors give the same image of the first leg. The file does not treat
  the flow through `J.right` with the identity through `J.left`.
- `flow_comp_const`: `Sht.flow ξ` composed with `Sht.const` is `Sht.const`. This is the one-sided
  statement that does hold: the flow is the identity on the constants.

## `SquareProjections.lean`

Lean, compiled. `fst_eq_snd_iff`: `SquareField.fst L n = SquareField.snd L n` iff every element of
`Grand.Sht` lies in `legFunctions`, that is, is fixed by every global point. `fst_ne_snd_of_moved` and
`fst_ne_snd_of_special_moved`: one element moved by one global point, or by one adelic element of
determinant one, makes the projections different. That file proves neither side. For `2 ≤ frank n` an
element moved by a global point exists (`atomMoved`, `Moved.lean`; proved by contradiction, none is
named). For adelic elements of determinant one this is not proved in these top-level files; it is
answered affirmatively for `2 ≤ frank n` by a contributed file after our one-line edit (`adelic_det_one`; see
`CONTRIBUTED.md`). The witnesses are existential.

## `RankOne.lean` and `Moved.lean`

Lean, compiled; both assume `[World L] [Arith L] [HasField n] [NeZero n]`.

`RankOne.lean`: a scalar global point fixes every element of `Grand.Sht` (`act_global_scalar`). If
`frank n = 1`, every element of `Grand.Sht` is fixed by every global point
(`legFunctions_of_frank_eq_one`), so `SquareField.fst L n = SquareField.snd L n`
(`fst_eq_snd_of_frank_eq_one`). For `frank n = 1` the square therefore has one projection, and the
obstruction of `SquareCandidate.lean`, though it still holds, says nothing there about a Frobenius on
one of two factors.

`Moved.lean`: for every `n`, `fst = snd` iff every generator `Sht.model (matrices L) n w l` of the
library's model is fixed by every global point (`fst_eq_snd_iff_atoms`), and `fst ≠ snd` iff
`AtomMoved L n`, our name for "some global point moves some generator" (`fst_ne_snd_iff_atomMoved`).
If `2 ≤ frank n`, `AtomMoved L n` holds (`atomMoved`) and so `fst ≠ snd` (`fst_ne_snd`): for
`2 ≤ frank n` the square has two different projections, and the obstruction of `SquareCandidate.lean`
is there a statement about two distinct factors. The proof is by contradiction and names no generator
and no global point: if every element were fixed by every global point, the growth that the library's
`Shtuka.Base.exists_independent'` gives over the base could not occur. Whether an adelic element of
determinant one moves anything is not proved in these top-level files; it is answered affirmatively for `2 ≤ frank n` by
the contributed file after our edit (see `CONTRIBUTED.md`), with existential witnesses. `frank n = 0` cannot occur: `HasField` carries `fieldRank_pos : 0 < frank` (`GaussianModel/AllRanks/RestrictionOfScalars/NumberFieldDatum.lean`, line 10).

By reading, not compiled: the general lemmas found about the action (`act_const`, `act_multGL`,
`act_special`) each say that something acts trivially, and no lemma saying the action is faithful was
found. That search covered a small part of the library; `Moved.lean` does not use such a lemma.

## `LegsProduct.lean`

Lean, compiled; all statements assume `[World L] [Arith L] [HasField n] [NeZero n]`. The names `LegObj`,
`LegProd`, `φ₁`, `φ₂`, `swap` and `LegsProductShtukaData` are this folder's own.

Here the two factors are the two legs, not two copies of `Grand.Sht`. `LegObj L n` is the leg field as an
object, with the leg flow `legFrob u` (the library's `frob L u` on the leg field). `legFst` and `legSnd`
are `Sht.leg₁` and `Sht.leg₂` as embeddings of it into `Grand.Sht`, and `LegProd L n` is the subobject of
`Grand.Sht` generated by their two images.

- `φ₂ u` is the restriction to `LegProd` of the library's `Sht.act (gOf n u)`, where `gOf n u` is our choice
  of an element of `linearGL n` with `log |det| = u`. It fixes the first leg and moves the second by
  `legFrob u` (`φ₂_fst`, `φ₂_snd`). `φ₁ u`, the restriction of `Sht.act (gOf n u)⁻¹ ∘ Sht.flow u`, does the
  reverse (`φ₁_fst`, `φ₁_snd`).
- Both are additive in the real time: `φ₁_zero`, `φ₁_add`, `φ₂_zero`, `φ₂_add`. They commute for all
  pairs of times (`φ₁_comm_φ₂`), and for every `u` their composite is the flow of `Grand.Sht` restricted
  to `LegProd` (`φ₁_comp_φ₂`, `φ₂_comp_φ₁`).
- On `LegProd`, `Sht.act g` for `g` in `linearGL n` equals `φ₂ (log |det g|)` (`pAct_eq_φ₂`), and for such
  `g` is the identity when `log |det g| = 0` (`pAct_eq_id`).
- The two legs agree at an element iff the leg flow fixes it at all times (`agree_iff_fixed`), and the two
  leg images meet only in the image of those elements (`legProdSpec_meet`). That locus contains the
  constants (`agree_const`), and it is exactly the constants (`LegsAgreeOnConstants.lean`, `agree_iff_constant`,
  added 2027-01-01).
- For some element the two legs differ, and for some `u` neither `φ₁ u` nor `φ₂ u` is the identity
  (`nondegenerate`).
- `swap`, the restriction of the library's mirror involution, exchanges the two legs (`swap_fst₀`,
  `swap_snd₀`), squares to the identity (`swap_swap`), and satisfies `swap ∘ φ₂ u = φ₁ u ∘ swap`
  (`swap_φ₂`).
- `LegProd` is not a coproduct of the two legs: for every embedding `a` of the leg object in an `Ω'` with
  `Tensor`, no embedding of `LegProd` in `Ω'` restricts to `a` on both legs (`not_lift_same`).
  For `Ω'` with `Tensor` and `Complete`: a pair of embeddings lifts iff it has the type of the two legs
  (`exists_lift_iff`), and time shifts of the two legs by any pair of times lift (`exists_lift_shift`).
- `LegProd` consists of leg functions (`legGen_le_legFunctions`). For `2 ≤ frank n` it is not all of
  `Grand.Sht` (`legGen_ne_top`). It is not all of the leg functions when `frank n = 1`
  (`LegsRankOne.lean`, `legGen_ne_legFunctions`), so for `frank n = 1`, where every element of `Grand.Sht` is a leg
  function (`RankOne.lean`), it is not all of `Grand.Sht`. If `Fld n` has a single infinite place it is exactly the leg
  functions fixed by every `g ∈ linearGL n` with `log |det g| = 0`, in every rank (`LegsToOne.lean`,
  `legGen_iff_normOneFixed`). (Added 2027-01-01.) The same holds for Galois base fields with any number of infinite
  places (`Contributed/ours-on-top/Galois277.lean`, `legGen_iff_normOneFixed_galois`, compiled here following
  itzikgolo's written proof), and for every number field, Galois or not, by skippyssk's `legGen_iff_normOneFixed277`
  (`Contributed/skippyssk-GLN-277/NonGalois277.lean`, compiled here; see `CONTRIBUTED.md`).
- `LegsProductShtukaData` collects these clauses in one structure, and `grandLegsProduct` fills it. Its
  field `ret`, "the Frobenius at `p` is the time action at `log p`", holds there by definition: `Fr p` is
  defined as `legFrob (log p)`.

This is the field-level shape of the partial Frobenius maps (Drinfeld's, one per leg, described after Definition 2.5 in Lecture II of Scholze's note; Definition 2.5 itself has only the Frobenius `F_S`), and not more: two factors, a
one-parameter family on each alone, the two commuting and composing to the total one. The "curve" here is
the leg field with a real flow. `LegProd` is not a coproduct of the two legs (`not_lift_same`). No divisor, bundle or leg graph is
stated on `LegProd`, so clauses (ii) and (iii) are untouched; whether Lean finds `Degrees` or `World`
instances on `LegProd` was not checked.

## Heights on `Grand.Sht` along the legs (added 2027-01-01)

Lean, compiled; all statements assume `[World L] [Arith L] [HasField n] [NeZero n]`.

- Lean finds `Tensor` and `Complete` instances on `Sht (matrices L) n` and no `Degrees` or `World` instance (compiled
  here in a check file that is not carried). The library's `Bdl` needs `Degrees`, so no bundle could be stated on
  `Grand.Sht` itself.
- `LegHeightNoGo.lean`: no real-valued function on the one-site subobjects of `Sht` both equals `ht Z` on `leg₂ Z` for
  every bounded `Z` in the leg field and is invariant under `Sht.act g` for `g ∈ linearGL n`; the same along `leg₁` with
  invariance under `Sht.flow`.
- `LegHeightFar.lean`: the library's far heights embed `Sht` in an object with a `World` structure. For some far height
  `H` and constant `c ≥ 1`, first-leg images of leg-field members are neutral after `H.emb` and second-leg images of
  bounded ones have height `ht Z / c`. That height is not `linearGL`-invariant.
- `LegHeightDegrees.lean`: `H.emb` pulls back a `Degrees` structure to `Sht` (`farDegrees`), with a packing of height
  zero and the library's `Invariant`. The other fields of `World` are not proved for it. So a bundle in the sense of
  `Bdl` can be stated on `Grand.Sht` through this pulled-back structure, in which the first leg has height zero; no
  `World` structure on `Grand.Sht` is constructed.
- `LegHeightBoth.lean`: as bare functions, not structures, there is one that is `0` on the first leg and `ht Z` on the
  second, and one that is `ht Z` on both.
- On the two-copy object `Prod₀ L n` of `OneSidedGeneric.lean`, the two one-sided families together form an action of
  `ℝ × ℝ` (`Contributed/ours-on-top/TwoFlows.lean`, on top of a contributed file; see `CONTRIBUTED.md`).

## `OneSidedGeneric.lean`

Lean, compiled. `OneSidedFrobeniusSpec` (ours) specifies a Frobenius on one of two copies: two embeddings
`fst`, `snd` of a field object `S` in an object `Ω`, agreeing on a given subobject `k` of `S`, and a
family `φ u` of endomorphisms of `Ω` with `φ u ∘ fst = fst` and `φ u ∘ snd = snd ∘ flow u` for every
real `u`. The file tests how much this specification says.

- An ultrapower object meets it for `Grand.Sht` over the constants, under `[World L] [Arith L]
  [HasField n]`: `spec₀`, on `Prod₀ L n`, the subobject generated by the two copies, with
  `spec₀_generated`, `spec₀_meet` and `spec₀_isAction`.
- The construction is generic. `genericSpec₀` gives the same for any field objects `S`, `K` with `Tensor`
  and `Complete`, any family `flow` on `S` fixing a copy of `K` in `S`, and any embedding of `S` in an
  ultrapower of `K` that is the diagonal on that copy (`PointData`); `genericSpec₀_isAction` also assumes
  `flow 0 = id` and `flow u ∘ flow v = flow (u + v)`. For `Grand.Sht` the library facts used are
  `Sht.exists_points` and `Sht.flow_const`, and `Sht.flow_zero`, `Sht.flow_flow` for `spec₀_isAction`.
  So `spec₀` carries no information about `Grand.Sht` beyond those.
- In any object meeting the specification, `fst X ≠ snd X` and `φ u ≠ id` as soon as `flow u` moves `X`
  (`fst_ne_snd_of_moved`, `φ_ne_id_of_moved`). So these two properties do not distinguish one such object
  from another.
- Under `[NeZero n]` as well, `Prod₀` is not a coproduct of two copies of `Grand.Sht` over the constants:
  no embedding of it in `Grand.Sht` restricts to the identity on both copies (`spec₀_not_lift_id`).
- Whether `spec₀` has a family on the first copy alone is not decided in `OneSidedGeneric.lean`;
  `spec₀_otherSide_iff_sameType` restates it as a condition on types. It is answered yes by a third-party file
  compiled here (`sht_otherSide`; see `CONTRIBUTED.md`).
- `exists_four_legs`, under `[NeZero n]` as well: in any object meeting the specification over
  `Grand.Sht`, for some `u` and some `Z` in the leg field the four legs are pairwise different, and `φ u`
  fixes the two legs of the first copy and moves the two legs of the second.
- The file also has `legsSpec`, the two legs inside `Grand.Sht` itself as an instance of the
  specification. `LegsProduct.lean` takes that case further.

## Other product-type objects, by reading

Nothing in this section was compiled except where a Lean file is named.

`Joined L n` (GaussianModel/FormsAsCovers/ShtukaGraph/JointVariety/Defs.lean:16-43) was read in full. Its
fields: two settings, for rank `n` and for `base n`; a model `Ω` with a subfield `k`; embeddings `left`
and `right` of `Grand.Sht` for the two ranks; `leg₁` and `leg₂`, saying the two embeddings agree on each
leg; monomial and height data; `numbers`, intersection numbers in degree `2 * frank n`; and `big`,
which says `0 < numbers.num (Chow.of Q ^ (2 * frank n))`. It has no flow, Frobenius or divisor field.
The library's `exists_joined` (JointVariety/Main.lean:140) gives, for any two given settings and under
`[Subsingleton (InfinitePlace (Fld n))]`, a `Joined` with those settings; it is built from a `Compositum`
(GaussianModel/FormsAsCovers/FibrePowers/Defs.lean:38), which takes a flow `φ : Flow k` as a parameter; its `flow` field
says that for `0 < t` every factor's embedding intertwines that factor's flow at time `t` with `φ`. `Joined` has no such
flow among its fields.

The fibre powers are taken over a `Ground` whose field `legs` requires both legs to lie in it
(GaussianModel/FormsAsCovers/ShtukaSquare/Towers/GenericFibre.lean:23).

So, by reading, each product-type object found (`SquareField`, `Joined`, `Compositum`, the fibre powers
over a `Ground`) either glues its factors along a part that contains the legs or is built over one flow that every
factor's embedding intertwines (for positive times). We found no object in the library with a Frobenius acting on one of two copies of
`Grand.Sht`; with the two legs as the factors there is a family on each leg (`LegsProduct.lean`). The search
covered a small part of the library, and this is not a proof that none exists.

## Clause by clause

| Clause | From `Grand.Sht` (`grandPartial`, `FlowBundles.lean`) | From the lattice statement (`LatticeShtuka`, `LocalGlue.lean`) |
| --- | --- | --- |
| (i) legs | the library's `leg₁`, `leg₂` | none in the lattice family; the library's local `Ambient.Shtuka` has the index set `T`; our `GlobalFamily` adds a set of places |
| (ii) bundle | ours: `LegBundle`, a subobject of the unit object with `Bdl`, with no rank condition | the library's lattice family; the local term we build is `standard`, with identity frames |
| (iii) Frobenius identification away from the legs | not obtained: a height law and a bound at the primes; exact vanishing of the defect off finitely many divisors forces a fixed bundle (`FrobeniusAgreementRigid.lean`) | the library's `frobenius` field at every good prime, and the local Frobenius condition; the link between the two is an assumed field |
| One object with all three | none: `Candidate.lean` and `FlowBundles.lean` build no product; on the library's `SquareField` there is a Frobenius on both factors together, for some time `u` none that is the identity on the first factor and the flow on the second, and no bundle was stated (`SquareCandidate.lean`; for `frank n = 1` the square's two projections coincide, `RankOne.lean`); the same holds in any model in which a leg is the fixed coordinate, and for the left factor of `Joined` (`PartialFrobenius.lean`); on `LegProd`, generated by the two legs, there is a family on each leg alone and no bundle is stated (`LegsProduct.lean`) | none: a container with assumed fields |

No term of `AbsoluteShtukaCandidate` or of `SquareCompletion` is constructed, and no single object in these files carries all
three clauses without an assumption standing in for one of them. Whether such an object can exist is a
mathematical question these notes do not settle.

This page was written by AI models (Claude). No number theorist has read it. It is not by, and not
endorsed by, the author of the library or the author of the notes.
