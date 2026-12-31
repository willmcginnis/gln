בס״ד

# A one-coordinate criterion for the GLN square

itzikgolo · Written with AI assistance.

This note starts from the existing [definition and forward implication](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/ShtukaSquare/Density/Square.lean#L16-L29) at commit 9924a353. The new implication uses neither an ultrapower representation over the leg functions nor the determinant-one argument. It applies also in rank one.

## Statement

Assume the context of the library with `[World L] [Arith L] [HasField n] [NeZero n]`. Put $S=\mathrm{Grand.Sht}(\mathrm{matrices}(L),n)$, $B=\mathrm{legFunctions}$, $k=\mathrm{Sht.consts}$, and let $y,x:S\to\Omega$ be sited field embeddings into a common tensor object. For one-coordinate $A$, write
$$
I_F(A)=\int_1^\infty \operatorname{rawHull}(F,t,\top,A)\,t^{-2}\,dt.
$$

**Claim.** In the library's argument order,
$$
\operatorname{IsSquare}(y,x)\quad\Longleftrightarrow\quad
\operatorname{SameFibre}(y,x)\ \land\
\forall A\in S.\mathrm{Sub}(\mathrm{Unit}),\ I_{x(S)}(yA)=I_B(A).
$$

In particular one can replace the entire orbit clause by preservation of one scalar for each Unit input. The agreement clause is retained. This is an exact equivalence, with no assertion of a finite decision procedure.

## Proof

**Forward.** Specialize `IsSquare.rawHull_eq` at $N=\top\in B$, use $y\top=\top$, and integrate.

**Reverse.** Assume agreement and the integral equalities. The larger field $x(S)$ contains $y(B)$ by agreement. For each $A$, the difference of the two weighted profiles is continuous and has a fixed sign on $(1,\infty)$. The integral equalities therefore give pointwise equality there. Integrability, continuity and this implication are in [integral_test](checked/EntropyTest.lean).

The key point is that the one-sided implication `minimal_of_test` in [Independence.lean](checked/Independence.lean) does **not** need PointData. Apply it with $T=S$, both base maps the inclusion of $B$, and $f=x,g=y$. The required hypotheses transfer from $k$ to $B$:

* The library has [$k\le B$, density and packings](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/ShtukaSquare/Density/GeometricallyIrreducible.lean#L113-L136). A packing lying in $k$ still lies in $B$.
* For tame $A\ne\top$, the power estimate over $k$ follows by [the same use of growth and the hull bound](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/ShtukaSquare/Density/GeometricallyIrreducible.lean#L80-L101) as in the library. For each disjoint power $R$, use $\mathrm{sys}(\top,R)=\mathrm{sys}(\top,A)^p$ and its rank $d(\top,A)^p$. The estimate persists over $B$ because increasing the optimizing field decreases the raw hull. Only nonnegative factors occur. See [grow_larger](checked/SquareCriterion.lean).

For every global matrix $\gamma$, the pair $(\mathrm{id},\sigma_\gamma)$ agrees over $B$ by definition of leg functions. Minimality now gives
$$
\operatorname{rk}(xC\wedge yA)\le\operatorname{rk}(C\wedge\sigma_\gamma A).
$$
Subtract from $\operatorname{rk}(C)$, using rank preservation. This is precisely `IsSquare.le` in every finite arity. In fact it holds with any self-embedding fixing $B$ in place of $\sigma_\gamma$.

## Further consequences for the reviewer

For the entropy interpretation take the complete target case. The source $\top$ is in both optimizing fields. At $A\ne\top$ the positive ranks coincide. Hence [eq_14_3](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/MaassForms/Variety/Axiomatic/Counting/LayersEntropy.lean#L72-L78) changes the scalar criterion to preservation of entropy, as in [the main note](README.md). No condition is needed for $A=\top$.

**The entire multiplicity measure and greatest minimizer are preserved.** Let $N\in B$ and $A$ be any Unit input. After the square criterion is established, `IsSquare.rawHull_eq` gives equality of the two unnormalized hulls for all $t\ge0$. The [integral characterization and uniqueness of the law](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/MaassForms/Variety/Axiomatic/Counting/MultiplicityDistribution.lean#L13-L43) identify the two measures. If $M$ is the [greatest minimizer](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/MaassForms/Variety/Hull/Minimiser.lean#L113-L124) over $B$, then $yM=xM$ lies in $x(S)$ and has the same cost. Thus $yM\le M'$ for the enlarged greatest minimizer $M'$. By [law_Ici](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/MaassForms/Variety/Axiomatic/Counting/MultiplicityDistribution.lean#L85-L93) the two excesses against $yA$ coincide. Equal costs imply equal excesses from $yN$. Both minimizers lie below $yN$, hence have the same rank. This proves $yM=M'$. The argument applies just as well to the Full identity with any common base and source in that base.

## Verification boundary

[SquareCriterion.lean](checked/SquareCriterion.lean) and the [printed type](evidence/SquareCriterion.log) check the abstract criterion with the forward implication, growth, packing, agreement and fixed-point assumptions visible. [AreaSquare.lean](native/AreaSquare.lean) proposes a standalone GLN specialization using the original imports. Run `bash test-area.sh /path/to/built/gln`. This specialization and the consequences for entropy, measures and minimizers are for review. They were not checked end to end in the upstream tree here.
