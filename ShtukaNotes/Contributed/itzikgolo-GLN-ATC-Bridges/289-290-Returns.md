בס״ד

# A local converse to theta congruence

A proposed answer to [GLn #289](https://github.com/constantterm/gln/issues/289) and a marked construction for [#290, item 3](https://github.com/constantterm/gln/issues/290). Written with AI assistance.

## Result in the language of the question

Put $P_p=\log p$, write $A(t)=\Theta.A(t)$, and let

$$
D_p(r;s,t)=\mathrm{distAt}(r\cdot\Theta.\mathrm{primes.div}(p),A(s),A(t)),
 \qquad d(s,t)=\mathrm{dist}(A(s),A(t)).
$$

In Will McGinnis's FlowBundles.lean, $D_p(r;t+\xi,t)$ is exactly the defect of the twist of the bundle theta at $t$ by time $\xi$, by theta_twist. We take limits in the cofinite filter on rational primes.

Fix $t\in\mathbb R$. Let $j_p$ be arbitrary nonnegative integers, let $\delta_p$ be eventually bounded real numbers, and let $0<r_p\le 1$. Then

$$
\boxed{\quad
 D_p(r_p;t+\delta_p+j_p P_p,t)\longrightarrow 0
 \quad\Longleftrightarrow\quad
 \delta_p\longrightarrow 0.\quad} \tag{1}
$$

Even with no upper bound on thickness, every fixed $\xi\ne0$ satisfies a uniform obstruction

$$
\exists b_\xi>0,\quad \forall^{\rm cof}p,\quad
\forall t\in\mathbb R,\quad \forall r>0,\qquad D_p(r;t+\xi,t)\ge b_\xi. \tag{2}
$$

This includes depths $1/p^2$ and much smaller. It is specific to theta. It does not prove rigidity for every leg bundle at summable depths. Depth zero is deliberately excluded.

**Example.** At depth one, $j_p=p$ and $\delta_p=1/\log p$ give a moving twist with defect tending to zero. Replacing the perturbation by $1$ bounds the defect away from zero. Neither twist fixes the original bundle at any prime. Condition (1), with its converse for all bounded perturbations, is the proposed stronger notion of agreement. It tests the shape of the small-defect locus, not just the prescribed return times.

## What connects the two projects

[OpenAI paper I](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L25429-L25447), subsection “The period at a rational prime”, lemma labelled points:primeplace, describes a scalar time orbit of least positive period $P_p$. On that orbit use the unnormalized time distance

$$
\rho_p(x,y)=\inf_{m\in\mathbb Z}|x-y-mP_p|.
$$

This is a distance on the quotient of the time line. No identification with a rank metric on the OpenAI space is assumed. Its vanishing scale is *absolute time*. Dividing the distance by $P_p$ would cause a fixed offset to become invisible.

Write $x_p=s_p+j_pP_p$, $y_p=t_p+k_pP_p$ with $j_p,k_p\in\mathbb N$ arbitrary. Assume

$$
|s_p-t_p|\le R\text{ eventually},\qquad r_p>0\text{ eventually},\qquad
 {r_p\over e^{\min(s_p,t_p)} P_p}\longrightarrow0.
$$

Then

$$
D_p(r_p;x_p,y_p)-d(s_p,t_p)\longrightarrow0,\qquad
 D_p(r_p;x_p,y_p)\longrightarrow0\ \Longleftrightarrow\
 \rho_p(x_p,y_p)\longrightarrow0. \tag{3}
$$

Indeed, $\rho_p(x_p,y_p)=|s_p-t_p|$ as soon as $2R\le P_p$. This identifies the two **tests of convergence** in bounded windows about the return lattice. It makes no assertion about the middle of an expanding period. The scalar orbit statement from paper I motivates the comparison. The proof of (3) uses only GLn estimates and the explicit quotient distance, so it is independent of the validity of the rest of paper I.

## Proof of the quantitative estimate

Time translation along $A$ is isometric, by the action of any Integers.Above on the theta field. In GLn one may take the Above underlying Theta.cover. The original theta family is nonconstant, uniformly continuous, and satisfies $\mathrm{ht}(A(t))\le K e^t$. Its height is positive everywhere. Otherwise a height-zero bounded object is neutral and is fixed by every translation, contradicting nonconstancy. If two different times gave the same object, translation by arbitrary times would give a positive period $a$. Rewinding by $ma$ and letting $m$ tend to infinity would give zero height. Thus $A$ is injective and $d(s,t)=F(s-t)$ with $F$ continuous and $F^{-1}(0)=\{0\}$.

Take $B=2|K|$ and choose $C\ge0$ from Theta.congruent. Fix $h>0$ **before** taking a cofinite set of primes. For each prime in that set and every real $t$ and natural $j$, depth monotonicity gives

$$
0<r\le h e^t P_p\quad\Rightarrow\quad D_p(r;t+jP_p,t)\le Ch.
$$

Here $j=0$ uses the self-distance identity. GLn's distAt_liouville and degree-one normalization give

$$
r\big(d(s,t)-D_p(r;s,t)\big)\le B(e^s+e^t).
$$

Write $x=s+jP_p$, $y=t+kP_p$, $a=h e^{\min(s,t)}P_p$. For $0<r\le a$ the two jump bounds and the local triangle inequality give $D_p(r;x,y)\le d(s,t)+2Ch$.

**Rewind both points for the converse.** For an arbitrary $r>0$, choose $m\ge0$ so $w=a e^{-mP_p}\le r$. Put $u=-mP_p$. The distances from $x$ to $s+u$ and from $y$ to $t+u$, measured at depth $w$, are bounded by $Ch$, using respectively $j+m$ and $k+m$ jumps. Therefore

$$
\begin{aligned}
D_p(r;x,y)&\ge D_p(w;x,y)\\
&\ge D_p(w;s+u,t+u)-2Ch\\
&\ge d(s,t)-2Ch-\frac{B(e^s+e^t)}{h e^{\min(s,t)}P_p}\\
&=d(s,t)-2Ch-\frac{B(1+e^{|s-t|})}{hP_p}.
\end{aligned}
$$

The common factor $e^u$ cancels. This avoids division by the original, possibly extremely small, thickness. The Lean proof uses the slightly weaker uniform numerator $2B e^R$. For each tolerance choose $h$ small and fixed, then exclude finitely many primes. The congruence alone gives no uniform threshold for varying $h$, so this does not assert an unconditional convergence rate in $p$.

The compact minimum of $F$ on $\{\varepsilon\le |v|\le R\}$ is positive when that set is nonempty. The lower bound therefore rules out all false returns in that annulus, uniformly in the base time and both winding numbers, for every positive depth. Continuity at zero gives the other implication under the stated depth cutoff. This proves (1)–(3). In particular (2) follows with $j=k=0$.

## Two independent flows on a marked orbit

Write $T$ for a TwoFactor as in issue 290. In the ambient field $\Omega$ take the two maps

$$
f(s)=T.\mathrm{fst}(\mathrm{leg}_2(A(s))),\qquad
 g(t)=T.\mathrm{snd}(\mathrm{leg}_2(A(t))).
$$

Both are injective. Membership in the leg field follows from intField_le_legField and fieldOf_self. Use injectivity on that field, then injectivity of the two embeddings. Equivariance follows by composing the two defining action identities of TwoFactor with flow_leg₂ and closedFlow.theta. These are exactly the inputs Rays retains from the product.

The labelled object $B(s,t)=f(s).\mathrm{prod}\,g(t)\in\Omega.\mathrm{Sub}(\mathrm{Unit}\oplus\mathrm{Unit})$ recovers both coordinates by prod_inj. The action sends it to $B(s+u,t+v)$, moving it for every nonzero pair. On the range of these objects define the pullback by $B(s,t)\mapsto A(s).\mathrm{prod}\, A(t)$ over $L$. This is well-defined and uses the marked presentation. Evaluate distAt there. By distAt_prod this is exactly the sum of the two one-coordinate defects, so no cancellation is possible. For a fixed marked object, bounded $\delta_p,\eta_p$ and $0<r_p\le1$, the defect of the twist by

$$
(\delta_p+j_p P_p,\ \eta_p+k_p P_p)
$$

tends to zero exactly when both perturbations tend to zero. This gives a non-fixed example for item 3 in a **marked** sense. The local distance is pulled back from the base. There is no claim of a global reduction functor or a World height on all of $\Omega$, an ambient boundedness assertion, or a Scholze shtuka. Requirement 2 of issue 290 remains open.

## Correspondence with the proof files

* ReturnKernel.lean proves the lower and upper estimates and their uniform quantifiers. Phase.lean proves profile recovery and compact separation. Circle.lean models the quotient distance. Twists.lean specializes to (1) and (2).
* ThetaGLN.lean constructs the estimates and proves injectivity from the native definitions. Marked.lean uses actual labelled subobjects and evaluates the defect on their range.
* Questions.lean instantiates the marked construction against the TwoFactor signature. Canonical.lean instantiates the theta result against GLn’s own cover and reduction constructions.
* The high-level application to the extra definitions in McGinnis's notes is separate from the foundational GLn check. See the verification record.
