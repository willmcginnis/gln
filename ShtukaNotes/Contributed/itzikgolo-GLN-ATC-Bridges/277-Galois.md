בס״ד

# A simultaneous Chebotarev argument for issue 277

**Status.** Proposed mathematical proof for Galois base fields in every rank in the GLn framework, subject to review. The two main abstract steps, normality and the simultaneous test, and the formula transport and normalizer calculations are checked in `Orbit277.lean` and `Pack277.lean`. The specialisation to all of GLn below is a written argument. No claim of a compiled proof of the full library statement. Written with AI assistance.

**Target.** Use the notation of [the last question on issue 277](https://github.com/constantterm/gln/issues/277#issuecomment-8275595562), the hypotheses there, and GLn commit [9924a353](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). Assume that $K=\mathrm{Fld}(\mathrm{base}\ n)$ is Galois over $\mathbb Q$. Then the proposed conclusion is

$$
X\in \mathrm{legGen}\quad\Longleftrightarrow\quad X\in\mathrm{legFunctions}
\ \text{and}\ X\ \text{is fixed by all }g\in\mathrm{linearGL}\ n\text{ of }\log|\det g|=0.
$$

This includes real quadratic and higher Galois fields. The proof only addresses the Galois case. The extension to a nonnormal field is a separate question. The term “radial” below always means fixed by the norm-one idèle classes in the rank-one model.

## 1. The point where index two is used

All paths with no further qualification are under [Cover/ClassField](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/Cover/ClassField). In Abelian.lean, second_bar concludes by covering a subgroup by two subgroups. This step cannot simply be iterated. In $A_4$, the normal Klein four group $V$ has index three and is covered by the three conjugates of a single order-two subgroup $J\lhd V$. Each element of $V$ has *some* conjugate in $J$, but $J\ne V$. This illustrates a gap in that proposed extension strategy, not a counterexample to the GLn statement.

Use the absolute Weil group from the library. Put $G=(\mathrm{absolute}\ L).Z.\mathrm{ker}$, $H=\mathrm{overLeg}(\mathrm{base}\ n)$, and let $i$ denote the square embedding of receives_bar. For $a$ in the square write

$$
D_x a=\mathrm{pair}(x,x)a,\qquad U_g a=\mathrm{pair}(1,g)a.
$$

These are **right actions** in the notation of Square.lean, so $D_yD_x=D_{xy}$ and $U_yU_x=U_{xy}$. Write $R$ for the images $i(X)$ with $X$ radial, allowing any finite arity. We will prove $U_g a=a$ for every $a\in R$ and $g\in H$.

## 2. Why every diagonal conjugate is still radial

Here are the details needed in addition to the statement of exists_conjugate in Abelian.lean. Fix $w\in G$ and a rank-one $X$. Repeat its proof retaining the multiplication identity in the third output of exists_coord (FibrePowers/Points/RankOne.lean). It gives a rational coordinate isomorphism $c$ with $c(M_bv)=b\,c(v)$. The Galois assumption gives the automorphism $\kappa$ of $K$ in that proof, and the rational matrix $\gamma$ satisfies $c(\gamma v)=\kappa(c(v))$. Denote its adèlic image by $r$. Consequently

$$
r M_b=M_{\kappa b}r.
$$

This follows by applying $c$ to both sides over $\mathbb Q$ and extending scalars. By mem_linearGL (AllRanks/RestrictionOfScalars/Defs.lean), $r^{-1}gr$ belongs to linearGL for every $g$ in linearGL. Its determinant is the same as that of $g$. No membership of $r$ itself in linearGL is used.

Write $e^r$ for Formula.act on a test formula, and $Q_X(e)$ for Sht.gap. The witness $Y$ produced by exists_conjugate satisfies the stronger identity

$$
\boxed{\quad Q_Y(e^r)=Q_X(e)\quad\text{for every }e.\quad} \tag{1}
$$

To check this, take the local equality called “new” in that proof, specifically the equality of the conjugate standard model with the original model acted on by $r$. For the very same $k,i,f,\alpha,\gamma$ and every sample $j$, apply Conjugates.gap_conj to the value of $X$ and the **arbitrary** test $e$. Its field membership is the statement called “m” in the proof, independent of $e$. Rewriting by “old”, “new”, Formula.gap_act and the identity called “conj” gives

$$
\mathrm{gap}_{T_j}(e^r,w\,\mathrm{value}_j X)=
\mathrm{gap}_{T_j}(e,\mathrm{value}_j X).
$$

The limit of the right side is $Q_X(e)$ by tendsto_gap and graphs.tendsto. GenericPoint.tendsto_gap gives the limit on the left at the transformed ultralimit. The existing proof applies uniqueness of this limit to one approximating formula at a time to get invariance. Keep the equality for each test. Once the transformed ultralimit is represented by $Y$, IsGeneric.gap_emb identifies its limit with $Q_Y(e^r)$. This proves (1) with the same $Y$ for all $e$. The last step of Receives.exists_diag, using ext_legs, toPow_emb and the commutation with flow, identifies $i(Y)=D_w i(X)$ for the absolute group. In this absolute case take the restriction map to be the identity. No appeal to the instance for a single infinite place is needed here.

Suppose now $X$ is radial and let $g$ be a norm-one action matrix in rank one. Put $u=r^{-1}gr$. It also acts trivially on $X$. Indeed, exists_idele identifies every rank-one linearGL matrix with multiplication by an idèle. Its log density is the idèle position by log_density_ideleGL, and conjugation preserves it. Use shift_mk on the inverse idèle to account for the inverse in that lemma. Thus $Q_X(e^u)=Q_X(e)$ by Sht.gap_act.

The two tests $(e^r)^g$ and $(e^u)^r$ have equal gap on any fixed object. Twice applying Formula.gap_act to the model $T$ gives $(T.\mathrm{act}\ g).\mathrm{act}\ r=T.\mathrm{act}(gr)$ on the first side and $T.\mathrm{act}(ru)$ on the second by FarModel.act_act. The products agree. This checks the order of multiplication and requires no syntactic identity of formulae. It follows that

$$
Q_{gY}((e^r)^g)=Q_Y(e^r)=Q_X(e),\qquad
Q_Y((e^r)^g)=Q_Y((e^u)^r)=Q_X(e^u)=Q_X(e).
$$

By Sht.dist_le_gap we have $d(gY,Y)\le 2Q_X(e)$ for every $e$. Use Sht.exists_gap_lt and let the gap tend to zero. Hence $gY=Y$, proving $D_w R\subset R$. The elementary metric argument is Orbit277.transfer. Orbit277.normalizer is the centraliser computation.

## 3. Recover normality, then use a single labelled product

By Receives.pair_diag, $D_h$ is the identity on $R$ for $h\in H$. Conversely, if $t\notin H$, Weil.mem_overLeg supplies an object $Z$ of the leg field moved by $t$. Its second leg $b$ in the square is radial by radial_leg₂ and emb_leg₂. By pair_leg₂ and injectivity of that leg, $U_t b=D_t b\ne b$ while $U_h b=b$ for all $h\in H$. It follows that $H$ is exactly the pointwise diagonal stabilizer of the invariant family $R$, hence normal. This proves normality before using Stage.chebotarev.

By Weil.index_overLeg the index of $H$ is $[K:\mathbb Q]$. Choose a finite set $T$ such that $G=HT$. Fix $a=i(X)\in R$. Form one finite **labelled product** consisting of

* all $D_t a$ for $t\in T$, using the radial representatives just proved to exist,
* one second-leg marker $b_t$ as above for each $t\in T\setminus H$.

Use successive Lin.Sub.prod on the disjoint sums of the finite arities. Class.prod gives a radial representative. Start from the first orbit component, as $T$ is nonempty. Preservation of prod and projection to both summands show that fixing this object is equivalent to fixing every labelled component. This is a product of subobjects with labelled coordinates, not their join or the unordered set of their translates.

If $U_z$ fixes the product, write $z=ht$ with $h\in H$. For $t\notin H$, $U_z b_t=U_tU_h b_t=U_t b_t\ne b_t$. Thus $z\in H$. To pass between the square and Stage, use the equality called “key” in second_bar, whose proof uses only the two leg formulas for the Stage, cover_ext and ext_legs. Its proof does not use the one-place assumption. Apply Stage.chebotarev (RankOneShtukas.lean) once to this product with subgroup $H$. For any $g\in H$ this gives one $x\in G$ such that $U_{xgx^{-1}}$ fixes every component.

Since $x^{-1}=ht$ for some $h\in H,t\in T$, the component $D_{x^{-1}}a=D_tD_h a=D_t a$ occurs. Therefore

$$
U_g a = D_x U_{xgx^{-1}}D_{x^{-1}} a
       = D_x D_{x^{-1}}a=a.
$$

The first equality is exactly Weil.pair_pair, since $(x^{-1},x^{-1})(1,xgx^{-1})(x,x)=(1,g)$. These arguments are formalized at the group level as Orbit277.Square.normal and Orbit277.Square.simultaneous. Pack277.lean verifies the reduction to a single-object test, using an empty object and a labelled product. The empty object can be a second-leg constant.

## 4. Return to every rank

This is second_bar under the Galois hypothesis. In radial_le the only place requiring a one-place result is the invocation of second_bar, after applying mem_of_fixed and pair_emb. Substitute the preceding result there. The converse inclusion uses radial_leg₁ and radial_leg₂, as in radial_eq. Finally use the all-rank map genToOne in the questioner's LegsToOne argument. Its range contains both rank-one leg images by toOne_legs. The new radial_le puts the radial image of a norm-one fixed leg function in that range. Injectivity of toOne on leg functions then puts the original function in legGen. The other direction is normOneFixed_of_legGen from the question.

**Limitations.** The new step is the simultaneous use of all radial conjugates. It depends on normality of the field extension in step 2 and on the existing Galois version of Stage.chebotarev. No descent from a normal closure is asserted. This argument is internal to GLn. The use of the OpenAI scalar period concerns the independent return test in issues 289 and 290.
