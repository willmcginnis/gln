/- Row 8 of WISHLIST.md. Scholze section 1.5 and Definition 2.5: a shtuka with legs.
gln has several shtuka-named definitions, each carrying part of that definition. This file only
checks that three of them exist under the names the table cites (the fourth, `Grand.Sht`, is in
Row09). Written by an AI model (Claude). Checks against constantterm/gln at 9924a353.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. This file has no instance
arguments on `variable` lines; each statement shows its own binders.
-/
import Results.Clauses.Shtukas.OverIntegers
import Results.Clauses.Defs.Shtuka
import GaussianModel.ArthurParameters.AmbientVariety.Display.Defs

-- leg scaffold: legs, no Frobenius identification
#check @MainClauses.ShtukasOverIntegers.ShtukaCondition
#check @MainClauses.ShtukasOverIntegers.PhiSimple
-- lattice-valued shtuka: no legs
#check @MainClauses.Defs.Shtuka
#check @MainClauses.Defs.St_shtuka_rank
-- local display: a Frobenius identification over one local field
#check @ArthurParameters.Ambient.Setup.Display
#check @ArthurParameters.Ambient.Setup.Display.eq
