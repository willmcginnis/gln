# Our two one-line edits

`native/SLNative.lean` and `native/AreaSquare.lean` are in this archive as shipped. Compiled here against the library at
9924a353 with `-DsynthInstance.maxHeartbeats=400000` (500000 for `AreaSquare`, as in the author's script), each stops at
one error. The two files in this folder are those files with one line changed each; with the change both compile, and
every axiom report lists only `propext`, `Classical.choice`, `Quot.sound`. Everything else in them is the author's.

Each of the two files here also begins with a two-line notice (modified by Will McGinnis on 2026-12-31, which line
changed, where the original is). Because of those two lines the changed lines are 103 and 104 of `SLNative.lean` here and
659 of `AreaSquare.lean` here; the line numbers below are those of the shipped files in `../native/`. The two files were
compiled again with the notices in place, with the same result.

## SLNative.lean, line 101

First error as shipped:

    SLNative.lean:101:9: error: typeclass instance problem is stuck
      HasField ?m.37

Change:

    -  refine GenericPoint.exists_of_frequently (W := matrices L) ?_
    +  refine GenericPoint.exists_of_frequently (W := matrices L) (n := n) (P := fun y => ∃ (t : ℝ) (α : Fin n → 𝓞 (Fld n)),
    +      (⟨shrink n t, intDir α⟩ : FarPoint n) = y ∧ intDir α ≠ 0) ?_

## AreaSquare.lean, line 657

First error as shipped:

    AreaSquare.lean:657:56: error: Application type mismatch: The argument
      m
    has type
      Finite X
    but is expected to have type
      (legFunctions ?m.145 ?m.146).Mem ?m.148
    in the application
      legFunctions_iff.mp m

Change:

    -      (fun X m => s m) (fun γ X m => legFunctions_iff.1 m γ) ?_
    +      (fun X m => s m) (fun γ => fun X m => legFunctions_iff.1 m γ) ?_
