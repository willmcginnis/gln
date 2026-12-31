/- Row 15 of WISHLIST.md. Scholze section 4.4: local Langlands as an equivalence of categories at
every place. Nearest gln statement: the proposition `LocalCorrespondence.LLC` (the classical
correspondence for GL_n), asserted as the second conjunct of `Results.words`. `Results.Main` is
not built here, so this file checks the proposition, not its proof.
Written by an AI model (Claude). Checks against constantterm/gln at 9924a353.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. This file has no instance
arguments on `variable` lines; each statement shows its own binders.
-/
import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement

#check (LocalCorrespondence.LLC : Prop)
#check @LocalCorrespondence.IsLocalLanglandsData
