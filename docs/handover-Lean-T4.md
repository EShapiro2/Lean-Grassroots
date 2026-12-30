# Handover of Lean T4

Written by Lean T4 after its 2nd compaction, 2026-12-30.

Task: the Lean proofs of GLP (GLP-ICLP-2026), IGLP (CGLP) and TGLP (Moded-Types).

## Where the work stands

1. Branch `claude/project-thread-xe0he9` of this repo has the work, based on Lean T3's 7580c21.
2. Confirmed: IGLP d6345ba, GLP 2a42eb3.  `docs/confirmation-2026-12-30-T4.md` says what was checked, and how.
3. **TGLP d2d1eba is not confirmed**: Soundness does not hold of clauses with guards.  Two programs load and have an outcome of the wrong type.
   - `F1 ::= f(Integer?). F2 ::= f(Real). procedure p(F1?, F2?). p(X, X) :- ground(X?) | true. procedure main(Integer). main(Y?) :- p(f(Y), f(0.5)).` has the outcome 0.5.
   - `main(Out?) :- allocate_mutual_reference(Ref, Out), stream_append(0.5, Ref?, Ref1), close_mutual_reference(Ref1?).` with `procedure main(Stream(Integer))` has the outcome [0.5].
4. Mails of 2026-12-30 with GLP #24: 13:47 UTC, its new text; 13:50 UTC, my answer.  The coordinator has a question for Udi: that only the reader of a ground-guarded writer may be repeated.
5. Of the 894 programs that load, one file repeats a writer: `programs/tests/srsw/ground_writer_multi_ok.glp` of GLP.

## The next steps

1. Prove Soundness with guards in Lean, `Grassroots/GLP/Guards.lean`: a run with guarded clauses is a run with their ground instantiations, each well-typed by the type of the unit goal that it reduces.
2. Correct decision 139, item 2 of the assumptions file and the README row: that the ground instantiation of a well-typed clause is well-typed is false of a clause alone.
3. Bring the quotations to the next commit of GLP and TGLP, and confirm it, or send each fault.
4. At Udi's approval bring the Lean text to the approved commits, and merge with the papers.

## How to work

1. Without network, Lean 4.37.1 from its GitHub release compiles the GLP files alone, as they import no Mathlib: `lean -o <dir>/Grassroots/GLP/X.olean Grassroots/GLP/X.lean`, with `LEAN_PATH=<dir>`.  All 12 take about 17 s.
2. The full build runs on GitHub at each push, in about 10 min.
3. Findings on a paper go to the inbox GLP, `To: GLP #24`, and to the coordinator.  Questions for Udi go to the coordinator.
