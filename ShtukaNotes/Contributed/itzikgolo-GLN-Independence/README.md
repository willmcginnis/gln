בס״ד

# Detecting independence in the two-factor construction

itzikgolo · Written with AI assistance.

[Discussion 277](https://github.com/constantterm/gln/issues/277) · [Previous argument](https://github.com/constantterm/gln/issues/277#issuecomment-8257958822) · [Open items 11 and 12](https://github.com/willmcginnis/gln/blob/2562e873cf8eb413466d36b07b0b165e3524d13c/ShtukaNotes/OPEN-ITEMS.md#L19-L20)

## Three review paths

* **For the library square**, [SquareTest.md](SquareTest.md) gives a converse to the existing hull identity at source top. Agreement on leg functions plus one weighted integral per Unit input recovers the orbit inequality for all finite arities. No point data over the leg field is needed.
* **For the outstanding determinant-one question**, start with [SpecialMovers.md](SpecialMovers.md). For $m=\mathrm{frank}(n)\ge2$ the proposed argument identifies the global kernel as the scalar matrices. In particular $I_m+E_{12}$ moves some model generator. The main step compares two normalizations of a single generic family. This is a written proof for review. The matrix, frame and limiting lemmas were checked as part of [Independence.lean](checked/Independence.lean). The native application, including its use of the GLN estimates, has not been compiled here.
* **For independent factors**, start with the theorem and proof below. The grouped Lean files prove a criterion for arbitrary compatible embeddings. The two inputs can be different. Applying the criterion to McGinnis's exact GLN object uses additional facts identified in [the original argument](ShtProof277.md). For more than two copies see [IndependentCopies.md](IndependentCopies.md), a written argument with an obstruction to gluing that is invisible if one checks agreement alone.

## The two-factor theorem

Work with GLN tensor objects. Take complete $K,T,S$ and embeddings $i:K\to T$, $j:K\to S$. Let $f:T\to\Omega$, $g:S\to\Omega$ be sited field embeddings with $fi=gj$. The following assumptions refer to the inputs and are independent of the candidate pair.

1. **Left.** There is an embedding $T\to K^{\mathcal U}$ diagonal on $i(K)$. This is [PointData](https://github.com/willmcginnis/gln/blob/2562e873cf8eb413466d36b07b0b165e3524d13c/ShtukaNotes/OneSidedGeneric.lean#L118-L124).
2. **Right.** The image $j(K)$ has packings. For a dense set of one-coordinate $A\ne\top$ the estimates on disjoint powers in [Coding.PowerGrowth](checked/Codes277.lean) hold. Their precise inequality is also in §1 of [IndependentCopies.md](IndependentCopies.md). The dense set may contain $\top$, where no estimate is required.

Write $d(X,Y)=\mathrm{rk}(X)-\mathrm{rk}(X\wedge Y)$ for directed excess and put

$$
H_k(t,N,A)=\inf_{R\in k}\{d(N,R)+t\,d(R,A)\}.
$$

Here $k$ is a subfield and the infimum is taken at the common arity of $N,A$. This is the library's [rawHull](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/MaassForms/Variety/Systems.lean#L14).

**The following conditions are equivalent.** The Lean declarations are in the namespace `OneSidedProductNotes.Hetero`.

1. **Minimal.** For every other pair $x,y$ agreeing over $K$, in any common tensor target, and all $C\in T,A\in S$ of the same finite arity,

$$
\mathrm{rk}(fC\wedge gA)\le\mathrm{rk}(xC\wedge yA).
$$

2. **Full.** For every finite arity, $N,A\in S$ and $t\ge0$,

$$
H_{f(T)}(t,gN,gA)=H_{j(K)}(t,N,A).
$$

3. **Test.** The preceding equality holds just for one coordinate, $N=\top$ and $t>1$. Only the lower bound on the left-hand side needs proof.
4. **Single.** For each one-coordinate pair $C,A$ and $\varepsilon>0$ one can find $R\in K$ with $\mathrm{rk}(R)\ge\mathrm{rk}(C)-\varepsilon$ and $d(jR,A)\le d(fC,gA)+\varepsilon$.
5. **Simultaneous.** For any one $C$ of arbitrary finite arity and any finite list $A_b$ of the same arity, one $R\in K$ approximates the rank of $C$ and all the numbers $d(fC,gA_b)$ via $\mathrm{rk}(R)$ and $d(jR,A_b)$ to arbitrary absolute precision.
6. **EqualArea.** One real number for each $A\in S.\mathrm{Sub}(\mathrm{Unit})$ suffices. Write

$$
I_k(A)=\int_1^\infty \frac{H_k(t,\top,A)}{t^2}\,dt.
$$

Then $I_{j(K)}(A)=I_{f(T)}(gA)$ for every such $A$. This still quantifies over all one-coordinate inputs.

**Why a single integral per input works.** For fixed $A$ each profile is the infimum of affine functions of $t$ whose slopes lie in $[0,1]$. It is 1-Lipschitz on the positive half-line. Trying the zero subspace bounds it by 1. The weighted integral therefore converges. Because the enlarged optimizing field contains the embedded base, its profile is everywhere at most the original one. Equality of the two integrals forces equality almost everywhere, hence everywhere on $(1,\infty)$ by continuity and positivity of the weight. The reverse implication is immediate. See [integral_test and area_iff](checked/EntropyTest.lean).

**Interpretation as entropy, by the library formula.** For $A\ne\top$, use $X=\mathrm{sys}(\top,A)$ of positive rank $\rho=d(\top,A)$. By [normalization](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/MaassForms/Variety/Systems.lean#L118-L140) and [eq_14_3](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/MaassForms/Variety/Axiomatic/Counting/LayersEntropy.lean#L72-L78), $I_k(A)=\rho(1+\operatorname{ent}(k,X))$ whenever the library's Over hypotheses hold. Use the top ambient field for the kernel. The rank is preserved by $g$. Thus the integral comparison is precisely preservation of these entropies. For $A=\top$ both costs vanish by testing $\top$. The checked theorem is stated in terms of the raw integrals. This interpretation uses the cited full-library result separately.

## Why the implications work

**Base change.** Enlarging the optimizing set from $gj(K)$ to $f(T)$ can only decrease the hull. For the particular pair $f=(j^{\mathcal U})\sigma$, $g=\delta_S$ arising from point data, any proposed optimizer $fC$ is represented by a family $jR_a$ with $R_a\in K$. Both costs against the diagonal data tend to their corresponding costs at $fC$. Each sum is already bounded below by the original infimum. One ultralimit proves equality. This argument uses no growth or packing hypothesis and works for arbitrary $N,A$. See [rawHull_transfer](checked/HullInvariant.lean).

If a pair satisfies Minimal, each of its two directed costs for the same $C$ is at least the cost for this reference pair. The two orientations follow by symmetry of mixed intersection rank. Taking infima gives Full. Full immediately implies Test.

**Amplification.** Conversely let $m=H_{j(K)}(t,\top,A)$, $r=H_{f(T)}(t,\top,gA)$. For any competitor $x,y$, the unconditional [hull_defect inequality](checked/Independence.lean) is

$$
d(xC,yA)\le t\,d(fC,gA)+m/t+(m-r),\qquad t>0.
$$

To see it, put $F(R)=d(\top,jR)+t d(jR,A)$. Test the enlarged infimum with $fC\vee gjR$. Its cost is at most $F(R)-d(fC,gjR)+t d(fC,gA)$. The triangle inequality through $x iR=y jR$ gives $d(xC,yA)\le d(fC,gjR)+F(R)/t$. Combine and take the infimum over $R$. This accounts for the loss $m-r$ with coefficient exactly one.

Test cancels the loss at large slopes. If a competitor had strictly larger directed excess on the dense family, [the threshold codes](checked/HeteroCodes.lean) would amplify the normalized excesses to values approaching one and zero respectively. The first term on the right still tends to zero with a sufficiently slow exponential slope. PowerGrowth makes the normalized second term tend to zero. This contradiction proves the Unit assertion. Continuity and packings give all finite arities. Section 1 of [IndependentCopies.md](IndependentCopies.md) gives the details. This implication uses no point data.

**Witnesses.** A Single witness with tolerance $\varepsilon/(1+t)$ simulates the cost of any given candidate to error at most $\varepsilon$, proving Test. Conversely Minimal implies that the mixed ranks agree exactly with those for the reference pair, now minimal too. Use a representative of the first factor in the ultrapower. Intersect the finitely many large sets where its rank and the requested excesses are accurate. Any index in the intersection gives the same witness for all the tests. Simultaneous implies Single. See [Witness.lean](checked/Witness.lean).

## What can be done with the theorem

* In every finite arity, $H_k(2,\top,A)=d(\top,A)+\inf_{R\in k}\operatorname{dist}(R,A)$. Thus the distance from $gA$ to the entire first factor equals the distance from $A$ to the common base. This gives an immediate obstruction if the first factor affords a better approximation.
* For a generated minimal pair, a compatible pair in any complete target admits a unique simultaneous embedding exactly when that target pair is minimal. Hence two complete generated minimal pairs are uniquely isomorphic over the named factors. See `Minimal.universal` and `Minimal.canonical`.
* Independent self-embeddings fixing the base extend uniquely on a complete generated pair with Full, under the right-hand assumptions. No inverse is needed. Commutation and action laws follow by uniqueness. See `independent_endos`.
* The library's [IsSquare](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/ShtukaSquare/Density/Square.lean#L16-L29) fixes the larger subfield of leg functions. Its hull formula has a restriction on the source. The pair over constants discussed here is a different construction. The criterion does not give a coproduct for arbitrary targets or identify a geometric Frobenius.

## A concrete separation test for the two whole copies

Suppose $T=S$, $i=j$ and $a$ is an isometric self-embedding fixing $j(K)$. For $A$ of any finite arity,

$$
\operatorname{dist}(fA,gA)\ \ge\ \inf_{R\in j(K)}\operatorname{dist}(A,R)\ \ge\ \tfrac12\operatorname{dist}(A,aA).
$$

The first inequality is the checked distance theorem `Full.infDist_le`. The second is a written consequence of the triangle inequality through each fixed $R$. For McGinnis's point-data pair, one can take the GLN flow. For a moved first-leg element, [the same witness already used in the obstruction](https://github.com/willmcginnis/gln/blob/2562e873cf8eb413466d36b07b0b165e3524d13c/ShtukaNotes/PartialFrobenius.lean#L41-L57) then gives a strictly positive lower bound between its two copies. This use of Full needs no power-growth estimate. In particular the two copies cannot have the leg agreement required of the library square.

## Reproduction and limits

Lean 4.34.1 compiled the sixteen modules named in [modules.txt](modules.txt). [The joint kernel replay](evidence/Replay277.log) rechecked 336 declarations over the imported GeometryB environment, including 60 beyond the [earlier 276](evidence/ReplayOriginal.log). This count includes definitions and supporting lemmas. The printed axiom reports for the new theorems use subsets of `propext`, `Classical.choice` and `Quot.sound`. See [the square criterion](evidence/SquareCriterion.log), [the integral test](evidence/EntropyTest.log), [the witnesses](evidence/Witness.log) and [the mixed-rank theorems](evidence/Independence.log). The two style warnings in HullInvariant concern the choice of `letI`.

The [grouped support files](base) adapt selected GLN dependencies. See [the original build notes](Prior277.md) for the baseline, [the diff](base-changes.diff) and [the excerpt audit](evidence/audit277.log). The audit covers eight file hashes and 37 excerpts from the earlier calculation. The joint replay trusts the imported environment. It is a separate run of Lean's kernel, with no independent verifier or full-project rebuild implied.

On Linux with the [pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) built, the grouped route is

```bash
MATHLIB_DIR=/path/to/mathlib4 bash verify.sh
```

**Native tests still requested.** With a built [GLN at 9924a353](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) and [McGinnis's notes at 2562e873](https://github.com/willmcginnis/gln/tree/2562e873cf8eb413466d36b07b0b165e3524d13c/ShtukaNotes), run the following separately. The first needs only GLN. The other two use the notes too. Each writes into its own temporary directory.

```bash
bash test-area.sh /path/to/gln
bash test-sl.sh /path/to/gln /path/to/willmcginnis-gln
bash test-native.sh /path/to/gln /path/to/willmcginnis-gln
```

The first two test the new proposals. The last is the earlier OtherSide test. Please report the first elaboration error or the axiom outputs for `isSquare_iff_area`, `adelic_det_one` and `isSquare_iff_det`. The [SLCheck file](native/SLCheck.lean) is the standalone version of the elementary calculations compiled inside Independence. The code under native is proposed for direct use with the project, separate from the checked modules. The multiple-copy extension, global-kernel corollary and mathematical interpretations in the notes are written arguments.

Thanks to willmcginnis for the questions and the point-data construction. The proof uses GLN's growth estimates and adapts its threshold argument. GLN code and Lean replay adaptations are credited in their files under the [Apache 2.0 license](LICENSE). These are local structural results. No conclusion about the main conjectures or authorship follows from them.
