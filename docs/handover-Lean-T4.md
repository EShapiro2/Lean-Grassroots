# Handover of Lean T4

Written by Lean T4 after its 5th compaction, 2026-12-31.

Task: the Lean proofs of GLP (GLP-ICLP-2026), IGLP (CGLP) and TGLP (Moded-Types).

## Where the work stands

1. Branch `claude/project-thread-xe0he9` of this repo has the work, based on Lean T3's 7580c21.
2. Confirmed: IGLP d6345ba, GLP 9b2cef0.  `docs/confirmation-2026-12-30-T4.md` says what was checked, and how.
3. **TGLP d2d1eba is not confirmed**: Soundness does not hold of clauses with guards.  Two programs load and have an outcome of the wrong type.
   - `F1 ::= f(Integer?). F2 ::= f(Real). procedure p(F1?, F2?). p(X, X) :- ground(X?) | true. procedure main(Integer). main(Y?) :- p(f(Y), f(0.5)).` has the outcome 0.5.
   - `main(Out?) :- allocate_mutual_reference(Ref, Out), stream_append(0.5, Ref?, Ref1), close_mutual_reference(Ref1?).` with `procedure main(Stream(Integer))` has the outcome [0.5].
4. Soundness, SO Preservation and Deduction with guards are proved, if only the reader of a ground-guarded writer is repeated: `Guards.lean`, `GuardsFaults.lean`, decision 140, b1a05e3.
5. Udi approved on 2026-12-31 that only the reader of a ground-guarded writer may be repeated (07:43 UTC), `MutualRef(X)`, `run/3` and the network output (08:01 UTC), as Papers and GLP #24 report.
6. The new commits to check are GLP 55d68af, TGLP cd66dd7 and IGLP 64ab44d, or later ones.
7. Of the 894 programs that load, one file repeats a writer: `programs/tests/srsw/ground_writer_multi_ok.glp` of GLP.
8. GLP 9b2cef0 is confirmed (15:27 UTC).
9. `docs/soundness-and-the-root-2026-12-30.md`: every declaration of the root and every kernel against Soundness, with the programs, and the rules for `run` and for peers.
10. GLP #24's new sentence on the facts of the guards (mail of 2026-12-31 07:33 UTC) holds, and is proved with the guards in the clauses: `GuardsFacts.lean`, `deduction_with_guards`, decision 141.  `GuardsMaGLP.lean`, decision 142, has it for maGLP too, and Cold-call and Input as the paper has them, after the audit of 9b2cef0 (answered by mail).  By hand stay the defined guards in SO Preservation and Soundness.

## The next steps

1. Answer GLP #24's mails of 2026-12-31, 08:25, 09:04 and 09:13 UTC: a run of madGLP across a restart, and two versions of the app.  Udi has not approved the save.
   A gap that I check: a request that comes while the value is undelivered to an earlier holder, since `req` looks only for a pending value.
2. Answer its blocking mail of 08:03 UTC: confirm the commits above, or send the faults.  Then bring the quotations of the Lean files to them.
3. At Udi's approval bring the Lean text to the approved commits, and merge with the papers.

## How to work

1. Without network, Lean 4.37.1 from its GitHub release compiles the GLP files alone, as they import no Mathlib: `lean -o <dir>/Grassroots/GLP/X.olean Grassroots/GLP/X.lean`, with `LEAN_PATH=<dir>`.  All 16 take about 20 s.
2. The full build runs on GitHub, in about 10 min.  "LEAN BUNDLES ITS PUSHES" (`organisation/claude.md`): commit after every step, and push several commits as one, before you name a commit, before you pause, and when work would be lost.
   No push starts a build now: the check runs once a day and by hand, and the free minutes start again on 1 January.  Until then a confirmation names the check that I ran myself, and says that GitHub has not built it.  The last build that passed is of 95964c5; after it `GuardsFacts.lean` and `GuardsMaGLP.lean` are new and `OriginalMaGLP.lean` changed; I compiled the GLP files alone.
3. Findings on a paper go to the inbox GLP, `To: GLP #24`, and to the coordinator.  Questions for Udi go to the coordinator.
