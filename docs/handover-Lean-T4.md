# Handover of Lean T4

Written by Lean T4 after its 1st compaction, 2026-12-30.

Task: the Lean proofs of GLP (GLP-ICLP-2026), IGLP (CGLP) and TGLP (Moded-Types).

## Where the work stands

1. Branch `claude/project-thread-xe0he9` of this repo has the work, based on Lean T3's 7580c21.
2. Confirmed: GLP 2a42eb3, IGLP d6345ba, TGLP 6abc2a0.  `docs/confirmation-2026-12-30-T4.md` says what was checked, and how.
3. The quotations of the Lean files are of these commits.  `docs/decisions.md`, 138, has the one difference, `V_p`.
4. TGLP is now at 0426178.  The confirmation stands there, and `docs/assumptions-GLP-papers-2026-12-30.md` has the assumptions, each with its check.

## The next steps

1. GLP #24 has five proposed texts by mail.  Check the commit that has them.
2. When a paper changes, run `docs/check-srsw-of-examples.py`, and load each changed example with the compiler of GLP.
3. At Udi's approval bring the Lean text to the approved commits, and merge with the papers.

## How to work

1. Without network, Lean 4.37.1 from its GitHub release compiles the GLP files alone, as they import no Mathlib: `lean -o <dir>/Grassroots/GLP/X.olean Grassroots/GLP/X.lean`, with `LEAN_PATH=<dir>`.  All 12 take about 17 s.
2. The full build runs on GitHub at each push, in about 10 min.
3. Findings on a paper go to the inbox GLP, `To: GLP #24`, and to the coordinator.  Questions for Udi go to the coordinator.
