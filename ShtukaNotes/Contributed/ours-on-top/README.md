# Ours, on top of contributed files

Three short files of ours that import contributed modules unchanged.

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

To check one, compile the imported files first so that Lean can find them (`lean -o <File>.olean <File>.lean` with the
folder on `LEAN_PATH`, inside `lake env` at the repository root), then the file itself. `ProjectNative238.lean` needs
`-DsynthInstance.maxHeartbeats=400000`; the asystemoffields modules were compiled with `-DautoImplicit=false
--tstack=400000`.
