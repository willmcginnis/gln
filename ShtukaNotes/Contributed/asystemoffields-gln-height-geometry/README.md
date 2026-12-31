# Height geometry in GLN

Can every object in a heighted place system with an embedding have height zero? **Yes.** With the additional representation hypothesis from GLN, the height function must attain **every value from zero through infinity** at every interior rank on suitable finite alphabets.

These Lean 4 proofs address [constantterm/gln #238](https://github.com/constantterm/gln/issues/238) at [revision `9924a353`](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). The two results have different hypotheses.

| Result | Lean entry point | Research note |
| --- | --- | --- |
| A generic system with zero height everywhere | [`Flat.exists_zero_in`](proof/Motives/AbelianVarieties/Shtukas/Flat/Example.lean#L35) | [Construction and embedding](docs/Zero-height-world.pdf) |
| All heights at each interior rank, for every coefficient prime | [`AnyPrime.public_strata`](proof/Motives/AbelianVarieties/Shtukas/AnyPrime/Headline.lean#L26) | [Statement and argument](docs/All-prime-strata.pdf) |
| Prescribed heights in the image of a given embedding | [`AnyPrime.image_strata`](proof/Motives/AbelianVarieties/Shtukas/AnyPrime/Headline.lean#L37) | [Proof guide](docs/Proof-guide.md) |

## A zero-height example

`GaussianFoundations.Flat.exists_zero_in` constructs the world, places, Gaussian registers, system `W` and embedding `I : W.In S`. It has no input world or arithmetic base. For every alphabet and every point `X` it gives both `W.ht X = 0` and `Neutral (I.sub X)`. The construction uses GLN's `insideGeneric`.

The [embedding equation](upstream/Motives/AbelianVarieties/Shtukas/Model/Defs.lean#L19) fixes height once the ambient extended height and map are fixed. The construction changes the degree theory and place data. It can [keep the underlying system and subobject map](proof/Motives/AbelianVarieties/Shtukas/Flat/ZeroCategory.lean#L59). This example makes no claim of vanishing in a prescribed arithmetic base.

## Full range under the representation hypothesis

Fix `W` satisfying [`Statement.RepresentationHasShtuka W`](upstream/Motives/AbelianVarieties/Shtukas/Statement/RepresentationHasShtuka.lean#L49). Write $h=W.\mathrm{ht}$ and $X_r(\Gamma)=\{X\in W.L(\Gamma)\mid \mathrm{rk}(X)=r\}$.

For **each prime** $\ell$, including $2$, there is an exponent $N$ such that **every** nonempty finite alphabet $\Gamma$ with $\ell^N\mid |\Gamma|$ satisfies

$$
h\bigl(X_r(\Gamma)\bigr)=[0,\infty] \qquad (0<r<1).
$$

The exponent can depend on $W$ and $\ell$. It is chosen before the alphabet, rank and target height. Divisibility matters.

Within any of these rank strata, every neighborhood of a finite-height point contains points of every strictly larger finite height. The infinite-height points form a dense $G_\delta$ and the finite-height points are also dense. More precisely, for every $a\in[0,\infty]$,

$$
\overline{\{X\in X_r(\Gamma)\mid h(X)=a\}}
=\{X\in X_r(\Gamma)\mid h(X)\le a\}.
$$

The proof also realizes [families of bounded functions](proof/Motives/AbelianVarieties/Shtukas/Law/Families.lean#L22) at one rank. Heights are their integrals and rank distances are a common positive multiple of their $L^1$ distances.

The representation clause is an **explicit hypothesis**. The result [`with_strata`](proof/Motives/AbelianVarieties/Shtukas/AnyPrime/Headline.lean#L49) takes the proposition in GLN's [assembly statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/ClassicalResults/Assembly/MainTheorems/Shtukas.lean) as a premise and keeps its witnesses. These proofs do not establish that premise.

## Check the files

With Git and Python 3.10 or later, run these two offline checks from the repository root.

```sh
python3 verify.py --stage flat --check-only
python3 verify.py --stage headline --check-only
```

They verify source digests, imports and the two additive patches. For Lean compilation, axiom checks and kernel replay over the pinned Mathlib environment, see the [reproduction instructions](docs/Verification.md) and [recorded output](Verification.txt).

## Credits and scope

This is an independent, AI-assisted contribution. [Will McGinnis](https://github.com/constantterm/gln/issues/238) posed the question and identified the obstruction to changing the height alone. The arithmetic argument draws on [jaradfor's relative-anchor idea](https://github.com/constantterm/gln/issues/238#issuecomment-8244314677), [itzikgolo's depth and gap argument](https://github.com/constantterm/gln/issues/238#issuecomment-8247320357) and [manuel-84's two-Frobenius approach](https://github.com/constantterm/gln/issues/238#issuecomment-8250831167). See the [proof guide](docs/Proof-guide.md) for a comparison with the later fixed-image results.

The Lean proofs, notes and supporting tools were developed with OpenAI Codex. The formal checks concern the stated Lean propositions. Mathematical interpretation and originality remain open to review. See [NOTICE](NOTICE) and the [Apache 2.0 license](LICENSE).
