בס״ד

# A determinant-one mover for the square

*itzikgolo. Written with AI assistance.*

**Question.** The remaining subquestion in Will McGinnis’s [item 12](https://github.com/willmcginnis/gln/blob/2562e873cf8eb413466d36b07b0b165e3524d13c/ShtukaNotes/OPEN-ITEMS.md#L20) asks whether an adelic element of determinant one moves anything. His [atomMoved](https://github.com/willmcginnis/gln/blob/2562e873cf8eb413466d36b07b0b165e3524d13c/ShtukaNotes/Moved.lean#L146-L154) already supplies a model generator moved by some global element. The argument below lets us prescribe the determinant of a mover **on that same generator**. The determinant-one instance also answers the adelic question by the diagonal embedding.

Assume [World L], [Arith L], [HasField n], [NeZero n] and $m=\mathrm{frank}(n)\ge2$. Write $F=\mathrm{Fld}(n)$, $W=\mathrm{matrices}(L)$, $S=\mathrm{Grand.Sht}(W,n)$ and $\rho(U)=\mathrm{resGL}_n(\mathrm{global}(U))$. Write $T_g$ for $\mathrm{Sht.act}(W,g)$.

## Short proof of the mover statement

Suppose $X$ in $S$ is fixed by every $\rho(U)$ with $\det U=1$. Fix $\gamma\in\mathrm{GL}_m(F)$. We show $T_{\rho(\gamma)}X=X$.

1. **Choose a central generic point.** We may take a [generic point](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/ShtukaField/Defs.lean#L32-L71) supported on pairs $x_i=(g_i,\alpha_i)$ with $g_i=\mathrm{shrink}(n,t_i)$ and $\alpha_i$ nonzero integral directions. Indeed, for any generic eventual condition, [eventually_most](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/ShtukaField/Genericity.lean#L32-L46) gives it eventually in directions over sufficiently receding stable frames. Use [shrink](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/ShtukaField/ChangeOfBasis.lean#L82-L85), intersect with the [nonvanishing site condition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/ShtukaField/GenericDirections.lean#L75-L83) at the nonzero vector of ones, and [choose an integral direction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/ShtukaField/GenericDirections.lean#L41-L58). Apply GenericPoint.exists_of_frequently. The transformed family $x_i'=(\rho(\gamma)^{-1}g_i,\alpha_i)$ tends to the generic filter by tendsto_generic_mul. For a value representative $Y$ of $X$, [emb_eq and emb_act](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/ShtukaField/FarValues.lean#L117-L123) identify the two embedded elements with the ultralimits of $Y(x_i)$ and $Y(x_i')$.

2. **Normalize the two directions.** In [Finer.exists_model](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/ShtukaSquare/Density/Values.lean#L95-L115), the only choice of a global normalizer is $bU=e_a$ for a nonzero row $b$. For any $r\in F^\times$, take one solution $U_0$ and right-multiply by a diagonal matrix with entry $(\det U_0)^{-1}r$ at $j\ne a$ and ones elsewhere. This preserves $e_a$ and sets $\det U=r$. Here both frames belong to linearGL, so take the auxiliary rational change of basis to be the identity. Obtain the same two models in the respective standard frames

$$G_i=g_i\rho(U_i),\qquad H_i=\rho(\gamma)^{-1}g_i\rho(V_i),\qquad \det U_i=1,\quad \det V_i=\det\gamma.$$

3. **Compare in the correct order.** By [centrality of shrink](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/ShtukaField/LatticeEquidistribution.lean#L31-L32) and the [action laws](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/ShtukaField/Defs.lean#L251-L258),

$$G_iH_i^{-1}=\rho(U_iV_i^{-1}\gamma),\qquad
d(T_{G_i^{-1}}X,T_{H_i^{-1}}X)=d(X,T_{\rho(U_iV_i^{-1}\gamma)}X)=0.$$

   The product inside $\rho$ has determinant one. No normalizer is required to fix $X$ separately.

4. **Pass to the limit.** For $\eta>0$, choose a formula $e$ with $\mathrm{gap}(X,e)<\eta$. Use [Finer.dist_le](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/ShtukaSquare/Density/Values.lean#L69-L93) with error parameter $\eta$. Its receding set works for both normalized frames eventually, since global changes of basis restrict to rational ones and [the good-set argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/ShtukaSquare/Density/Values.lean#L121-L129) is uniform over all rational right changes. Genericity also makes both pointwise gaps and both absolute irregularities less than $\eta$. Hence eventually

$$d(Y(x_i),Y(x_i'))\le 2\eta+2\eta+2\eta+0+2\eta=8\eta.$$

   Since the generic embedding is isometric and $\eta$ was arbitrary, $d(X,T_{\rho(\gamma)}X)=0$. This proves the fixed-point implication. Its contrapositive applied to McGinnis’s generator supplies the determinant-one global mover. The converse direction for the adelic action is the library’s [act_special](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/ShtukaSquare/Density/FarCycles.lean#L46). Thus the fixed sets of global GL, global SL, and adelic SL agree under these assumptions.

## Extension to the square test

For $C,A$ of the same finite arity in $S$ and any $r\in F^\times$, the following two families have the same real upper bounds.

$$\{d(C,T_{\rho(U)}A):\det U=r\},\qquad
\{d(C,T_{\rho(\gamma)}A):\gamma\in\mathrm{GL}_m(F)\}.$$

Use $\det U_i=r$, $\det V_i=\det\gamma$ in step 2. Then step 3 gives $d(C,T_{\rho(U_iV_i^{-1}\gamma)}A)\le B$ for any upper bound $B$ on the first family. For step 4 take separate approximants $e,f$ for $C,A$. In the proof of Finer.dist_le use the domain of $e\wedge f$ in [genericCount_le](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/ShtukaSquare/Density/Refinement.lean#L171-L182). Its left and right slots receive $G_i,H_i$ respectively. In [exists_apart_eq](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/ShtukaSquare/Density/Values.lean#L18-L25), the coefficient of the joint-domain count is $-2$. Thus the apart value at the standard model exceeds the generic one by at most the sum of the two irregularities plus $2\eta$. The two gap bounds at the generic model contribute $\mathrm{gap}(C,e)+\mathrm{gap}(A,f)$ plus the transformed distance, and the comparison at the standard model contributes the two pointwise gaps. This gives $B+8\eta$ and the ultralimit argument applies again. No change to Finer.dist_le is needed for the mover proof above.

Since $d(C,T_{\rho(U)}A)=2\,\mathrm{exc}(C,T_{\rho(U)}A)+\mathrm{rk}(A)-\mathrm{rk}(C)$, the same holds for excess. In the [IsSquare definition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/ShtukaSquare/Density/Square.lean#L16-L20), **one prescribed determinant fibre suffices** for the orbit inequality. The SameFibre clause is unchanged.

## An explicit mover and the global kernel

The fixed-point result also determines the kernel of the **global** action. It is exactly $F^\times I_m$. In particular, one can specify the matrix in item 12 as $I_m+E_{12}$ (one-based indexing). Indeed, *every* nonscalar global matrix moves some model generator.

Let $K$ be the kernel of the global action on all finite arities. It is a normal subgroup of $\mathrm{GL}_m(F)$ by the action laws. Scalar matrices belong to it by [ideleGL_diag](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/RestrictionOfScalars/Adeles.lean#L100-L110) and [act_multGL](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/ShtukaField/Defs.lean#L282-L284). By the mover statement, $K$ does not contain $\mathrm{SL}_m(F)$.

Suppose $A\in K$ is nonscalar. Choose $v,w=Av$ linearly independent, possible since a linear map preserving every line is scalar. Choose $B$ doubling $v$ and fixing all other vectors of a basis beginning with $v,w$. Then $D=ABA^{-1}B^{-1}\in K$, $\det D=1$ and $Dw=2w$. For any linear functional $f$ annihilating $w$, take $R=I+wf$ in column-row notation. Direct multiplication gives

$DRD^{-1}R^{-1}=I+w(2fD^{-1}-f)\in K.$

If this is always the identity, then $fD=2f$ for all such $f$. Consequently $D$ acts by $2$ both on $Fw$ and on the quotient by $Fw$, forcing $\det D=2^m\ne1$ since $F$ has characteristic zero. Thus $K$ contains a nontrivial transvection.

Every nontrivial transvection is conjugate in GL to $I+E_{12}$ by taking a basis adapted to its image line and kernel hyperplane after subtracting the identity. Consequently $K$ contains every elementary transvection. These generate SL by [elementary reduction](https://github.com/leanprover-community/mathlib4/blob/v4.34.1/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L708-L727). For clarity, the remaining determinant-one two-coordinate diagonal $\operatorname{diag}(a,a^{-1})$ factors as $W(a)W(-1)$ on those coordinates, where $W(a)=(I+aE_{12})(I-a^{-1}E_{21})(I+aE_{12})$, as in [diag2_decompose](https://github.com/leanprover-community/mathlib4/blob/v4.34.1/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L777-L786). This contradicts the SL mover.

Finally, if an action fixed every model generator, its [equalizer with the identity](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Galois/Field.lean#L111-L116) would contain all generators and the constants by [act_const](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/ShtukaField/Defs.lean#L242-L244). The [same invariants_le argument](https://github.com/willmcginnis/gln/blob/2562e873cf8eb413466d36b07b0b165e3524d13c/ShtukaNotes/Moved.lean#L61-L71) used by McGinnis would then give the whole object. This proves the assertion about generators. The resulting action of $\mathrm{PGL}_m(F)$ is faithful.

**Scope.** For a specified nonscalar matrix the generator remains existential and can depend on the matrix. No equality of orbits, attainment of a supremum, or description of the full adelic kernel is claimed. The argument uses $m\ge2$ for the spare coordinate. It concerns the action on Grand.Sht independently of any product constructions. SLCheck.lean isolates the matrix, group and limit calculations. SLNative.lean is a proposed full-library port of the determinant-fibre bound, square test, and existential mover. Its complete elaboration against the pinned GLN tree remains to be checked. The global-kernel corollary above is a mathematical argument.
