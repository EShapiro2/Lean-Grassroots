# The commits of 2026-12-31 of the GLP papers

Lean T4, 2026-12-31.  It adds to `confirmation-2026-12-30-T4.md`.

1. **GLP 55d68af is confirmed.**  In Lean: SRSW of a guarded clause, SO Preservation with guards that are not defined, and the two deduction propositions with all guards.  By hand: defined guards in the proof of SO Preservation, `when_idle`, and the catalogue.
2. **TGLP 10f9cf6 is confirmed.**  cd66dd7 had one fault: the type identity did not have the X of `MutualRef(X)`.  By hand: `run`, the wildcard, `MutualRef(X)` and defined guards.
3. **IGLP 681e572 is confirmed.**  It has the two corrections on requests of `restart-2026-12-31/README.md`.  Both faults were also in d6345ba, which I confirmed on 2026-12-30.  madGLP is by hand and by runs, and not in Lean.  It takes the place of 5aa059b, which had two texts on a save that Udi has not approved: the app that Android keeps awake, and the store through a loss of power.  I confirmed 5aa059b and wrote that it had no such text, which was wrong: I checked that the texts were right, and not whether Udi had approved them.  So compare each change also with what Udi approved.
4. The files of the GLP papers compile with Lean 4.37.1.  GitHub has not built them today.

## GLP a7a074d, in place of 55d68af (Lean T4, 2026-12-31 12:05 UTC)

GLP-ICLP-2026 a7a074d is confirmed.  Its changes from 55d68af are these four, and nothing else.

1. `when_idle` looks at the goals but the one that it guards.  By hand, and by four runs at GLP 2d77fdc36.  Deduction with guards holds, since in Lean the success of a guard is any relation.
2. Term Matching asks only that each writer occurs at most once in the two terms together, as `tmatch_unifies` does.
3. The term of an assignment need not satisfy SO.  Lean never had this condition.  d50e65e had it still, and so had 55d68af, which I confirmed: by it the clause `p(X, f(X?,X?)) :- ground(X?) | true` did not reduce the goal `p(5, Z)`.
4. The references to Lean: 12 names, each with its file and line at 602589c, and the sentence that most statements are proved in Lean: 9 of 13 whole, and one in part.

I built the project on 2026-12-31, 143 statements, with Lean's three axioms only.  GitHub has not built it.  Udi has approved none of the four texts yet.

## GLP 62bc5af, in place of a7a074d (Lean T4, 2026-12-31 12:12 UTC)

GLP-ICLP-2026 62bc5af is confirmed.  Its one change from a7a074d is the sentence on `when_idle`: the guard may wait until the machine has tried its other goals and sent its messages.  Lean does not change: `FReduce` permits any clause whose reduction succeeds, `GReduce` permits that a clause with a guard is passed over, and the success of a guard is any relation.  GLP T25 confirms it for the code, GLP 6ce651adf.  Udi has not approved the sentence yet.
