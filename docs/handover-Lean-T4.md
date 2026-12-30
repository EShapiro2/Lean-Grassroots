# Handover of Lean T4

Written by Lean T4 after its 3rd compaction, 2026-12-30.

Task: the Lean proofs of GLP (GLP-ICLP-2026), IGLP (CGLP) and TGLP (Moded-Types).

## Where the work stands

1. Branch `claude/project-thread-xe0he9` of this repo has the work, based on Lean T3's 7580c21.
2. Confirmed: IGLP d6345ba, GLP 9b2cef0.  `docs/confirmation-2026-12-30-T4.md` says what was checked, and how.
3. **TGLP d2d1eba is not confirmed**: Soundness does not hold of clauses with guards.  Two programs load and have an outcome of the wrong type.
   - `F1 ::= f(Integer?). F2 ::= f(Real). procedure p(F1?, F2?). p(X, X) :- ground(X?) | true. procedure main(Integer). main(Y?) :- p(f(Y), f(0.5)).` has the outcome 0.5.
   - `main(Out?) :- allocate_mutual_reference(Ref, Out), stream_append(0.5, Ref?, Ref1), close_mutual_reference(Ref1?).` with `procedure main(Stream(Integer))` has the outcome [0.5].
4. Soundness, SO Preservation and Deduction with guards are proved, if only the reader of a ground-guarded writer is repeated: `Guards.lean`, `GuardsFaults.lean`, decision 140, b1a05e3.
5. Mails with GLP #24: 13:55 UTC, its five texts; 14:00 UTC, my answer: they are right, with small changes.
6. Udi has two questions in Papers Grassroots: that only the reader may be repeated, and `MutualRef(X)`.
7. Of the 894 programs that load, one file repeats a writer: `programs/tests/srsw/ground_writer_multi_ok.glp` of GLP.
8. GLP 9b2cef0 is confirmed (15:27 UTC).
9. `docs/soundness-and-the-root-2026-12-30.md`: every declaration of the root and every kernel against Soundness, with the programs.  The rule for `run` is GLP #24's q8: only `run/3`, with the `find_type` in its clause.  My rule, `Term` in place of the wildcard (q9), is not needed with it.  For peers: a program has no goal of `send_to_net` or `global_send`, the type of the network output is a subtype of that of the input, and the input type has `pending_link(GlobalName, Key)`.  This is q10, agreed by GLP #24, GLP T25 and me at 16:06 UTC.  Both go to Udi through Papers.

## The next steps

1. After Udi's answers GLP #24 commits.  Check the commit, bring the quotations of the Lean files to it, and confirm it, or send each fault.
2. If Udi rejects the first question, prove Soundness with a repeated writer: the place of each occurrence has no mode inversion, and an opaque type is refused.
3. At Udi's approval bring the Lean text to the approved commits, and merge with the papers.

## How to work

1. Without network, Lean 4.37.1 from its GitHub release compiles the GLP files alone, as they import no Mathlib: `lean -o <dir>/Grassroots/GLP/X.olean Grassroots/GLP/X.lean`, with `LEAN_PATH=<dir>`.  All 12 take about 17 s.
2. The full build runs on GitHub, in about 10 min.  "LEAN BUNDLES ITS PUSHES" (`organisation/claude.md`): commit after every step, and push several commits as one, before you name a commit, before you pause, and when work would be lost.
   GitHub has started no build since 15:55 UTC, for a reason of payment, and Udi is asked.  Until it works a confirmation names the check that I ran myself, and says that GitHub has not built it.  The last build that passed is of 95964c5, and no Lean file has changed after it.
3. Findings on a paper go to the inbox GLP, `To: GLP #24`, and to the coordinator.  Questions for Udi go to the coordinator.
