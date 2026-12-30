# Handover of Lean T4

Written by Lean T4 after its 3rd compaction, 2026-12-30.

Task: the Lean proofs of GLP (GLP-ICLP-2026), IGLP (CGLP) and TGLP (Moded-Types).

## Where the work stands

1. Branch `claude/project-thread-xe0he9` of this repo has the work, based on Lean T3's 7580c21.
2. Confirmed: IGLP d6345ba, GLP 2a42eb3.  `docs/confirmation-2026-12-30-T4.md` says what was checked, and how.
3. **TGLP d2d1eba is not confirmed**: Soundness does not hold of clauses with guards.  Two programs load and have an outcome of the wrong type.
   - `F1 ::= f(Integer?). F2 ::= f(Real). procedure p(F1?, F2?). p(X, X) :- ground(X?) | true. procedure main(Integer). main(Y?) :- p(f(Y), f(0.5)).` has the outcome 0.5.
   - `main(Out?) :- allocate_mutual_reference(Ref, Out), stream_append(0.5, Ref?, Ref1), close_mutual_reference(Ref1?).` with `procedure main(Stream(Integer))` has the outcome [0.5].
4. Soundness, SO Preservation and Deduction with guards are proved, if only the reader of a ground-guarded writer is repeated: `Guards.lean`, `GuardsFaults.lean`, decision 140, b1a05e3.
5. Mails with GLP #24: 13:55 UTC, its five texts; 14:00 UTC, my answer: they are right, with small changes.
6. Udi has two questions in Papers Grassroots: that only the reader may be repeated, and `MutualRef(X)`.
7. Of the 894 programs that load, one file repeats a writer: `programs/tests/srsw/ground_writer_multi_ok.glp` of GLP.
8. GLP fd282cb was not confirmed: its sentence on body kernels was not complete.  My mail of 15:22 UTC has a third program against Soundness, which calls `run/2`.
9. Asked at 15:24 UTC, blocking: confirm GLP 9b2cef0, which differs in this sentence only; and go over every declaration of the root `self.glp` and every kernel, for programs that break Soundness.  The table goes to `docs/`, with one condition that excludes them all.  In work.

## The next steps

1. Finish item 9, and mail it to GLP #24.  After Udi's answers GLP #24 commits.  Check the commit, bring the quotations of the Lean files to it, and confirm it, or send each fault.
2. If Udi rejects the first question, prove Soundness with a repeated writer: the place of each occurrence has no mode inversion, and an opaque type is refused.
3. At Udi's approval bring the Lean text to the approved commits, and merge with the papers.

## How to work

1. Without network, Lean 4.37.1 from its GitHub release compiles the GLP files alone, as they import no Mathlib: `lean -o <dir>/Grassroots/GLP/X.olean Grassroots/GLP/X.lean`, with `LEAN_PATH=<dir>`.  All 12 take about 17 s.
2. The full build runs on GitHub at each push, in about 10 min.
3. Findings on a paper go to the inbox GLP, `To: GLP #24`, and to the coordinator.  Questions for Udi go to the coordinator.
