בס״ד

# From one nonzero height to every interior rank and every finite height

This note concerns [issue 238](https://github.com/constantterm/gln/issues/238). It is an AI-assisted follow-up for itzikgolo. All statements concern finite nonempty domains. All images in each statement use one fixed embedding.

## What the elementary argument proves

Let `I` embed the underlying system of a heighted place system into the ambient world. Assume its height equation. Exactly one of these cases holds.

1. All heights vanish.
2. For every real rank $0<q<1$ and every finite real $t\ge0$, some object has rank $q$ and height $t$.

The domain may depend on the two targets. The statement does not assert surjectivity on a given domain. In particular, already prescribing rank $1/2$ and testing whether height $1$ occurs suffices to distinguish the alternatives. For the proof specific to this dichotomy, read `Dichotomy238.lean` from the bottom up. The checked local twin is `Mini238.lean`.

### Step 1. Obtain a finite witness

A nonzero extended height might be infinite. Lower semicontinuity makes the strictly positive locus open. The density of the finite-height locus in the same domain then gives an object of finite positive height. The embedding equation identifies it with a bundle of strictly positive real height.

### Step 2. Take independent products inside the image

Write $P(r,h)$ if a bundle of rank $r$ and height $h$ occurs in this image on some finite nonempty domain. Given $P(r,h)$ and $P(s,k)$, use the left and right copies in the product domain. Their meet and join give

$$
P(rs,sh+rk),\qquad P(r+s-rs,(1-s)h+(1-r)k).
$$

Here $rk$ in the first formula denotes $r$ times $k$. The independence comes from the embedding's product field. The rank follows from tensor independence and modularity. The height follows from the two tensor identities of the ambient world evaluated at the zero divisor, after showing that the common automorphism and the two site moves preserve height. This avoids assuming either product formula as an extra law.

### Step 3. Amplify

Take two independent copies of the same input. The two height multipliers are $2r$ and $2(1-r)$. Below rank $2/5$ use a join, above $3/5$ use a meet. In the middle, first choose the multiplier at least one, using a meet when $r\ge 1/2$. The resulting rank lies below $2/5$ or above $3/5$ respectively. Thus at most two operations raise any positive height by a factor of at least $6/5$. Iteration passes any finite threshold.

### Step 4. Tune both coordinates

A neutral chart on a two-element domain has a flag with a nondegenerate Gaussian law. The continuity of its distribution function supplies steps of every rank strictly between zero and one, all at height zero.

For $t>0$, use Step 3 to choose $(x,H)$ with

$$ H>\max(t/q,\ t/(1-q)). $$

Set $u=t/H$, $b=q-xu$, and $c=u/(1-b)$. Since $0\le x\le1$ and $0<u<\min(q,1-q)$, both $b$ and $c$ lie strictly between zero and one. Meet with an independent neutral of rank $c$, then join with a fresh neutral of rank $b$. The result has

$$ \text{rank}=b+(1-b)cx=q,\qquad \text{height}=(1-b)cH=t. $$

For target zero the neutral chart alone suffices.

## A single domain for a whole rectangle

The separate theorem `uniform_original` gives a stronger order of quantifiers. For each $0<δ<1/2$ and $B≥0$, choose one object of rank $1/2$ with height $H=B/δ+1$. This one witness works in Step 4 for **every** pair in $[δ,1-δ] × [0,B]$. At $t=0$ take the bottom element for the first neutral multiplier. The final domain is always $(Ω × \operatorname{Fin}(2)) × \operatorname{Fin}(2)$. It is picked before the requested pair. The argument gives no universal cardinality bound independent of the rectangle.

## The HN question

With the height and HN equations, once the second alternative holds, fix any input rank strictly between zero and one and any finite bound $M$. A single object of this rank and height $\max(M,0)+1$ works. At every sufficiently large scale, for every weight, a step of the embedded HN output has finite height strictly above $M$. Its index and the output object may vary. This is `arbitrary_hn_bound`, using `hn_step_above` from the earlier package. The prescribed rank belongs to the input. These inputs may have positive height.

The separate neutral-input result produces a finite strictly positive HN output from wholly neutral inputs when a compatible auxiliary realization exists. No assertion of arbitrarily high outputs from neutral inputs is made here.

## What chooses the second branch

[Our earlier arithmetic argument](https://github.com/constantterm/gln/issues/238#issuecomment-8253072037) supplies the witness on any system satisfying D. The present dichotomy then gives every finite height at every interior rank on that same system. For the generic construction the significant step is to keep the given embedding while choosing auxiliary places. The source and build status of that step are specified in the README. The dichotomy alone cannot rule out the zero branch of an arbitrary bare embedding.
