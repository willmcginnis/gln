/- Rows 3, 4, 11, 12, 20 and 21 of WISHLIST.md, all classified "analogue only". This file checks
that the gln declarations the table cites exist under those names. It proves nothing.
Written by an AI model (Claude). Checks against constantterm/gln at 9924a353.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. This file has no instance
arguments on `variable` lines; each statement shows its own binders.
-/
import Results.Clauses.RuledForms.PairingOfGraphs
import GaussianModel.Varieties.Statement
import GaussianModel.Arakelov.Statement.ZerosAndHeights
import GaussianModel.Arakelov.Statement.Hodge
import GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.FundamentalExactSequence

-- row 3: a numerical "square" with graph, fibre, cofibre, corner and crossing points
#check @MainClauses.RuledForms.Point
#check @MainClauses.RuledForms.Square
#check @MainClauses.RuledForms.Exponents.Square.Index
-- row 4: a Weil cohomology of varieties with a flow acting
#check @GaussianVarieties.Statement.Theorems
#check @GaussianVarieties.Statement.TateAndRiemannHypothesis
-- rows 1 and 21: flow eigenspaces counted by zeros, and a nondegenerate cup pairing
#check @Arakelov.Statement.First.deningerCohomology
#check @Arakelov.Statement.First.Spectrum
-- row 12: the Weil group of the real numbers at an infinite place
#check @Arakelov.Statement.IsWeil
#check @Arakelov.Statement.HodgeTheoryAtInfinitePlaces
-- row 11: a Fargues–Fontaine curve for one prime
#check @SteinbergForms.Leaf.Roots.fn_dvd
