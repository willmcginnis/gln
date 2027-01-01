# Ours, on top of contributed files

Seven short files of ours. Six import contributed modules unchanged; `GapConj.lean` imports only the library.

- `BaseNonzero.lean`: `ours_in_base_ne_zero`. For every `B : AbelianMotives.Base`, zones `Z'` of `B.L`, sites `S` over
  `Z'.D`, system `W` and `I : W.In S`, some element of `W` has nonzero height. It is the case `q = 1/2`, `t = 1` of
  `Height238.base_original` in `../itzikgolo-GLN-238-Spectrum/ProjectNative238.lean`. Compiled here, by us only: no errors; the axiom
  report lists `propext`, `Classical.choice`, `Quot.sound`.
- `ZeroHeightM84.lean`: `exists_ht_ne_zero_of_theoremD_m84`, a second proof of `exists_ht_ne_zero_of_theoremD`
  (`../../ZeroHeightCurve.lean`) through the arithmetic input of `../manuel-84-Finite-Height-Arithmetic-Witness/proof/`.
  It imports six of the seven modules (all but `Anchors`). Compiled here: no errors; four axiom reports, the same three
  axioms.
- `ZeroExampleBridge.lean`: `ours_zero_lacks_both`. There are sites `S` and a `W` with `Nonempty (W.In S)` and height
  zero on every element for which both `W.HasScaling` and `RepresentationHasShtuka W` fail. It imports
  `Flat/Example.lean` of `../asystemoffields-gln-height-geometry/proof/` and `../../ZeroHeightCurve.lean` together.
  Compiled here, by us only as a file: no errors; the axiom report lists the same three axioms.
- `TwoFlows.lean` (added 2027-01-01): `spec₀_two_flows`. On the two-copy object `Prod₀ L n` of `OneSidedGeneric.lean`
  there is a family indexed by `ℝ × ℝ` that is the flow at time `p.1` through the first copy and at time `p.2` through
  the second, with `Φ 0 = id`, `Φ p ∘ Φ q = Φ (p + q)` and `Φ (0, b) = (spec₀ L n).φ b`. It imports `OtherSide277.lean`
  of `../itzikgolo-GLN-277-Research/native/` and uses its `Mixed277.commuting_action` and `sht_otherSide`; the result
  rests on that contributed file. Compiled here in two automated runs and once more when this version was assembled
  (with `-DsynthInstance.maxHeartbeats=400000`): no errors; the axiom report lists the same three axioms.
- `ThetaReturn.lean` (added 2027-01-01): `LegBundle.theta_defect_tendsto_iff` and `LegBundle.theta_defect_ge`, in the
  `LegBundle.defect` of `../../FlowBundles.lean`, under `[World L] [Arith L] [HasField n] [NeZero n]`. The first: for a
  fixed `t`, an eventually bounded `δ`, natural `j p` and thicknesses `0 < r p ≤ 1`, the defect of `theta L n t` at
  `r p • div p` and time `δ p + j p * log p` tends to zero along the primes exactly when `δ` does. The second: at each
  fixed nonzero time there is a positive constant that, for all but finitely many primes `p`, bounds the defect at
  `r • div p` from below for every `t` and every thickness `r > 0`. It imports `Canonical.lean` of
  `../itzikgolo-GLN-ATC-Bridges/` and uses its `PrimeReturn.GLN.canonical` and `canonical_fixed_time`; both results rest
  on that contributed file. Posted in our reply https://github.com/constantterm/gln/issues/289#issuecomment-8285729971 .
- `MarkedLegs.lean` (added 2027-01-01): `marked_on_second_legs`. For any `PrimeReturn.GLN.TwoFactor` `T` over
  `Sht (matrices L) n` and any pair of times `a`, the rays given by `T.fst` and `T.snd` of the second-leg images of the
  library's theta orbit are moved by `T.Φ u` for every `u ≠ 0` and satisfy the contributed `PairedAgreement` at `a`. It
  supplies the hypotheses `m` and `shifted` of `PrimeReturn.GLN.answer290_marked` (same folder as above): `m` by the
  membership field of `LegBundle.theta`, `shifted` by `flow_leg₂` and `theta_twist`. Posted in our reply
  https://github.com/constantterm/gln/issues/290#issuecomment-8285732141 .
- `GapConj.lean` (added 2027-01-01): `exists_conjugate_gap`, under `[IsGalois ℚ (Fld (base n))]`. It is the library's
  `exists_conjugate` (`GaussianModel/FormsAsCovers/Cover/ClassField/Abelian.lean`) with its gap identity kept for every
  test formula: it returns `γ`, `Y`, a coordinate map `c` and `κ` with `c (M_b v) = b * c v`, `c (γ v) = κ (c v)`, the
  library's equation for `emb Y`, and `Sht.gap Y (e.act (ratGL γ)) = Sht.gap X e` for every `e`. The proof repeats about
  twenty lines of the library's proof of `exists_conjugate` with the formula left arbitrary; the library is Apache-2.0.
  It imports one library module and no contributed file. Posted in our reply
  https://github.com/constantterm/gln/issues/277#issuecomment-8285731087 .

The three files added last were compiled here in one automated run and once more by us, each with
`-DsynthInstance.maxHeartbeats=400000`: no errors; every axiom report lists the same three axioms. For `ThetaReturn.lean`
and `MarkedLegs.lean`, `LEAN_PATH` needs, in this order before the library's own entries, the folder holding
`ShtukaNotes/FlowBundles.olean` and the folder holding the 13 compiled GLN-ATC-Bridges modules (compile those first, in
the order given in `../../CONTRIBUTED.md`, each with `lean -o <File>.olean <File>.lean` and no option). `GapConj.lean`
needs only the library module it imports, `GaussianModel.FormsAsCovers.Cover.ClassField.Square`; the build line in
`../../README.md` does not cover that module, so compile it first.

To check one, compile the imported files first so that Lean can find them (`lean -o <File>.olean <File>.lean` with the
folder on `LEAN_PATH`, inside `lake env` at the repository root), then the file itself. `ProjectNative238.lean` needs
`-DsynthInstance.maxHeartbeats=400000`; the asystemoffields modules were compiled with `-DautoImplicit=false
--tstack=400000`.
