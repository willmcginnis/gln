בס״ד

# Why Theorem D forces a finite, strictly positive height

The question is [constantterm/gln #238](https://github.com/constantterm/gln/issues/238). Fix a heighted place system $W$ and assume [Theorem D][D] holds on **this same system**. The inference does not assume that the height is nonzero. We want a finite, nonempty $Ω$ and a step $X$ with $0<h_W(X)<∞$.

## Arithmetic

Take $E:y^2=x^3-x$ over the rationals and $ℓ=3$. Its discriminant is $64$. For every place of norm $p>3$, the discriminant is a unit locally and $p≠3$. The project supplies both the [Tate representation][tate] and [the good-reduction theorem][red]. Keep the covariant representation, so Frobenius reduces as $x↦x^p$. On extending scalars from the 3-adic integers to the 3-adic field, its characteristic polynomial is

$$X^2-a_p X+p,\qquad a_p=p+1-\#E(\mathbb F_p).$$

Here the project uses an ideal quotient, whereas the test in the earlier comment lists ordinary integer residues. `Count238.lean` identifies the quotient field with $\mathbb Z/p\mathbb Z$, proves that each affine solution is listed once, and includes the point at infinity. `Tate238.lean` converts the project’s [local trace formula][trace] to the test polynomial for **all** Frobenius lifts. Its inertia statement is proved for every ideal in the definition of `IsInertiaAt`. Continuity is checked against linear functionals. A count of at most $p^2$ affine pairs suffices for the small-trace hypothesis. There is no appeal to a bound on the image of the Galois group.

At 5 and 11 the point counts, including infinity, are 8 and 12. The corresponding matrices $B,A$ have characteristic polynomials $X^2+2X+5$ and $X^2+11$. The first is irreducible modulo 3 and forces the representation to be irreducible. The second has two distinct simple roots modulo 3, hence two eigenlines over the 3-adic field. A commuting $B$ would preserve both lines. Thus $A$ and $B$ do not commute.

In the actual image-generated order $R$, Cayley–Hamilton gives

$$H=B^{24}=-88883495I-121008888B\equiv I\pmod{9R}.$$

The coefficient of $B$ is nonzero. Thus $H$ still moves $A$ by conjugation. This argument requires no chosen complex multiplication operator. `ArithmeticClosed.lean` supplies the arithmetic input to the earlier gap theorem.

## From a moving conjugate to height

Write $U=\mathrm{Ad}(H)$ and $D_0=U(A)-A$. Since $R$ is a finite free 3-adic module, the nonzero difference has a finite exact depth $d$, meaning it is divisible by $3^d$ but not $3^{d+1}$ in $R$. Now $U-1$ raises depth by at least two, so

$$U^3(A)-A=\sum_{j=0}^2 U^j(D_0)\equiv 3D_0\pmod{3^{d+2}R}.$$

Iteration attains every sufficiently large depth. The [relative-anchor idea][anchor] selects two good observations differing at precisely a prescribed depth. Here is the contradiction in the proof of the stronger gap estimate. If multiplicatively arbitrarily long zero windows existed for a fixed witness of D, select windows $r_i<m≤(i+2)r_i$ with $r_i≥i+1$, and take an ultrafilter at infinity at scale $r_i$. The short-vector condition makes the good anchor set have measure greater than one half eventually. It therefore overlaps its translate by the chosen group element. The two observations can be lifted separately. Simultaneous conjugation preserves the depth of their difference.

Up to depth $r_i$ that difference vanishes in the quotient. Above $r_i$, every admissible modulus is eventually within the window. The [comparison lemmas][comp] then transfer the two fibre morphisms independently to the generic one. Subtracting gives a weight-zero vector of positive normalized depth. The low-lattice condition and the null-vector lemma force it to vanish even modulo $3^{r_i+1}$, contradicting exact depth. For one fixed test representation, `gap_witness` gives actual trace and box witnesses on each system satisfying D. For those boxes there exist $K>1,N$ such that, for every $r≥N$ and **every** scale $s>0$, at least one modulus in $(r,Kr]$ has a step of nonzero height. The constants can depend on the box witness. This controls the gaps between nonzero steps, without bounding their heights away from zero. In particular height cannot vanish everywhere. The proof is in `Review238.lean`, notably `uniform_of_depth`, `test_kernel`, `curve_gap` and `of_arithmetic_input`.

On that finite domain, lower semicontinuity makes strictly positive height an open condition. Finite-height points are dense. Their intersection yields a **finite positive** witness, possibly different from the original one. The result is `positive_of_D`.

## Transfer to the question asked

The [definition of an embedding][in] equates height with the extended height of the image. A finite positive witness therefore maps to a bundle with strictly positive ordinary height, hence a non-neutral image. This is `image_of_D`.

There is a second conclusion using the HN comparison equation. Fix the witness $X$ of positive finite height and the indicator flag of $X$. The average of a constant family of this flag approaches it uniformly in the weights as scale grows. Lower semicontinuity and the capped-input estimate give a finite-height output step above half the height of $X$. The threshold is fixed before choosing scale and weight. The time of the step can vary. `robust_of_D` transfers this step to the ambient HN operation via the same embedding.

For clarity, these weighted indicator inputs may themselves have positive height. The separate `gain_of_shtukas` statement obtains zero-height inputs under the stronger hypothesis `W.HasShtukas`. Neither result provides a numerical lower bound independent of the system.

## Why changing the places can be legitimate

Suppose we have an underlying system $T$, its embedding $J$ and the ambient averaging operation $A$. A different choice of readings can give a heighted extension $V$ with canonical shtukas, the same underlying system, and the same two comparison equations. This is the hypothesis `HasRealisation J A` of [FixedImage238.lean](FixedImage238.lean). Equality of the underlying systems is required. An unrelated existential witness would not suffice.

Apply the neutral-input result on $V$, then use its comparison equations. This supplies a specific family whose embedded inputs are neutral, and a time where the embedded average is a bundle of positive height. This statement, `NeutralGainIn J A`, mentions neither choice of places. If the original system $W$ also realises $J$ and $A$, its own two equations transport the **same** family and output time back into $W$. This gives `FiniteGain W` and thus the quantitative HN conclusion. No invocation of D on $W$ occurs in that transfer.

How to supply the premise for a base $B$ in the full project is a separate integration check. The proposed [adapter](native/Native238.tail) takes the good places from [hasStages][stages], then calls [world and modelInCategory][model] at the given $J$. The definition of [preworld][pre] keeps the underlying system, height, and HN rule. The good choice should give scaling on the replacement model and hence [canonical shtukas][canonical]. This last application to full imports remains uncompiled here.

## Scope in the original project

[The project’s headline][headline] packages an embedding and Theorem D for the same $W$. The argument works for every such witness. The original construction also produces a specific generic embedding via [insideGeneric][generic]. Identifying a given system with that particular embedding requires preserving the choice of $G$ through the construction. The proposed adapter retains this choice through the construction. See README for the exact local build boundary. The arbitrary case with only an embedding and no source of D remains separate.

[D]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Statement/RepresentationHasShtuka.lean#L49-L54
[tate]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/EllipticCurves/TateModule.lean#L33-L40
[red]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/EllipticCurves/GoodReduction.lean#L86-L91
[trace]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/EllipticCurves/LocalFactors.lean#L129-L131
[anchor]: https://github.com/constantterm/gln/issues/238#issuecomment-8244314677
[comp]: https://github.com/willmcginnis/gln/blob/f1fc6a76f98e3454615b5caf63c6736b330683a0/ShtukaNotes/DerivedFlagsClosed.lean
[in]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Model/Defs.lean#L18-L20
[headline]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/ClassicalResults/Assembly/MainTheorems/Shtukas.lean#L7-L14
[generic]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Model/GaussianModel.lean#L117-L135
[stages]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Model/Stages.lean#L97-L105
[model]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Model/CategoryWithReadings.lean#L207-L219
[pre]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Model/CategoryWithReadings.lean#L48-L57
[canonical]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Shtuka/Main.lean#L11-L22
