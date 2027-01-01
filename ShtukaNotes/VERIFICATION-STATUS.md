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
  tier, the first for every expression constructor except application and the second for application. Read 2027-01-01: Lean's
  build file `src/CMakeLists.txt` at the tags v4.37.0-rc2 and v4.37.1 pins con-ron to commit 45af676e734c, and the same
  file at that commit has the same two constants on the same lines. So the limits hold for the con-ron that Lean ships. These source constants suggest a checker capacity limit rather than a limit of the machine's memory.
- What the checks cover, in the page's words: "The statements checked are those of the author’s challenge file. Whether
  they say what their names suggest is a separate question, which these checks do not answer".

## Two reported ways around con-ron's limit

Both are their authors' claims, not checked by us, and neither is on Sutherland's page as of the date above.

- https://github.com/leanprover/con-ron/issues/5 (opened 2026-12-31 19:27 UTC): a con-ron patched to a wider arena index
  is reported to return successful verdicts on both whole-export checks. Its author says the patch "has been tested
  empirically but has not been formally reverified". Read 2027-01-01: the issue says the patch was tested against con-ron
  `20a52eab`, which GitHub's comparison puts 578 commits after the commit 45af676e734c that Lean v4.37.1 pins. So that run
  used a later con-ron, not the shipped one with wider handles only. Read 2027-01-01, their claim, not run by us: the
  author of con-ron issue 5 publishes the patch, logs and replay steps at
  https://github.com/ZimnyCreative/gln-verification-and-bridges : on two 8-vCPU, 64 GiB hosts the patched con-ron (commit
  20a52eab plus a 40-bit arena index) is reported to exit 0 on both whole-export checks in about an hour each, on files
  whose hashes match Sutherland's list. The author states the patched layout is not covered by con-ron's formal proof.
  The issue has one comment, by a con-ron collaborator (2027-01-01 16:09 UTC), asking whether modular checking would
  unblock the author.
- https://github.com/constantterm/gln/issues/4#issuecomment-8243721705 (2026-12-31 04:04 UTC): a composition of checks
  with the unmodified con-ron of Lean 4.37.1 is reported to cover all 2,314,919 declarations and all 3,858 requested
  theorems. Its author says it "gives no standalone verdict for the suffix or for the two original unsplit files".

## Open, and we are not running it

A full con-ron pass on the whole export with an official con-ron release. From the public record above: Sutherland's page
shows the two con-ron checks without a verdict because the export exceeds con-ron's capacity; con-ron issue 5 reports
a run of a con-ron patched to a wider arena index, which its author describes as not formally reverified; the comment on gln issue 4
reports a composition of checks and no standalone verdict on the original files. A full pass therefore needs con-ron's
limit lifted in a release, or the export split as Sutherland's page describes, or an independent repeat of the patched
run together with a review of the patch. We have run none of these and do not plan to; anyone with the machine time is
welcome to. Such a pass would be one more kernel's verdict on the same export, which Lean's own kernel, nanoda and
con-leche have each accepted according to that page; like them it would say nothing about what the statements mean.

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
