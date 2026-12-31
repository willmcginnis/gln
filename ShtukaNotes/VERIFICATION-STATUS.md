# Where the machine checks of the library stand

A tracker, by reading only. We ran none of the checks on this page.

## Sutherland's checks

Andrew V. Sutherland's page, https://math.mit.edu/~drew/gln/ , read 2026-12-31; it says it was last updated
2026-12-30 15:40 UTC. It checks the library at commit 2e2c0bfdd88e against the author's own challenge file and
comparator configuration, with the axioms `propext`, `Classical.choice`, `Quot.sound`.

- Read: 6 of 8 checks passed, 2 gave no verdict, nothing was rejected. The six: the challenge export, comparator,
  con-leche in compare mode, and three kernels rechecking every declaration of the export (Lean's own in paranoid mode,
  nanoda, con-leche). Comparator passed in a run with a memory-allocator setting added for Lean's kernel; the page
  describes it.
- Read: the two without a verdict are con-ron and con-ron in compare mode. Both stopped with
  `declined: arena: expr constructor at capacity`. The page says con-ron accepted a prefix holding 72% of the
  declarations and that "Checking the whole export with con-ron needs it to be split into smaller exports, which has
  not been done."
- Read, in con-ron's source at commit 20a52eab22c5 (its `master` on 2026-12-31), `crates/con-ron-core/src/arena/handle.rs`
  lines 96 and 102: `IDX_CAP = 67108864` (2^26) and `WIDE_CAP = 1073741824` (2^30), constants bounding the index within a
  tier, the first for every expression constructor except application and the second for application. Not read by us: the
  earlier commit that the con-ron bundled with Lean v4.37 is built from. These source constants suggest a checker capacity limit rather than a limit of the machine's memory.
- What the checks cover, in the page's words: "The statements checked are those of the author’s challenge file. Whether
  they say what their names suggest is a separate question, which these checks do not answer".

## Two reported ways around con-ron's limit

Both are their authors' claims, not checked by us, and neither is on Sutherland's page as of the date above.

- https://github.com/leanprover/con-ron/issues/5 (opened 2026-12-31 19:27 UTC): a con-ron patched to a wider arena index
  is reported to return successful verdicts on both whole-export checks. Its author says the patch "has been tested
  empirically but has not been formally reverified".
- https://github.com/constantterm/gln/issues/4#issuecomment-8243721705 (2026-12-31 04:04 UTC): a composition of checks
  with the unmodified con-ron of Lean 4.37.1 is reported to cover all 2,314,919 declarations and all 3,858 requested
  theorems. Its author says it "gives no standalone verdict for the suffix or for the two original unsplit files".

## Outside threads on the library's statements

Read: the opening of each post only; none of it was checked.

- https://github.com/constantterm/gln/issues/235 , "What do the 29 headlines actually state? A full map of Challenge.lean, and
  five questions with their answers". Its opening says that no definition in the challenge file is trivially true or
  constant in its parameters, and that every `sorry` in the file is a comparator stub.
- https://github.com/constantterm/gln/issues/179 , "Independent statement-fidelity & Stage 2 kernel-graph audit". Its scope
  note says it compares challenge definitions with their classical counterparts and complements, and does not replace, the
  kernel and comparator checks.
- https://github.com/constantterm/gln/issues/186 , "Statement-level totalization notes on Challenge.lean". Its scope note
  says that none of its items refutes any `Results.*` theorem.
