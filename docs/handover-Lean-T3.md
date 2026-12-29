# Handover of Lean T3

Written by Lean T3 on 2026-12-29, after its 1st compaction.  Lean T3 stays and goes on.

## The task

Udi, 2026-12-29 14:37 UTC: "can you have a separate thread, to check and prove GLP, IGLP, TGLP, with the same goal?"  The goal is to simplify the mathematics of the papers and to find gaps and inconsistencies.  The papers are revised in their own sessions; the findings go there by mail.

## Where the work stands

The branch is `claude/project-thread-d0aytd` of `EShapiro2/Lean-Grassroots`.  The papers were read at GLP-ICLP-2026 23f5421, IGLP (CGLP) f0baae5, TGLP (Moded-Types) 95fb7ab.

- `Grassroots/GLP/Terms.lean`: terms, term matching (`tmatch`), and the proofs that its result unifies and is most general.  It compiles.
- `Grassroots/GLP/Semantics.lean`: Reduce and Communicate, corrected; `so_preservation`; `matching_monotone`.  It compiles.
- Neither file is yet in `Grassroots.lean`, `README.md`, `scripts/Axioms.lean` or `docs/decisions.md` (the next decision is 114).
- `sh scripts/check.sh` passed on the statements before this task, 81.

## The next step

1. `Grassroots/GLP/Faults.lean`: each fault as an example.  GLP: Monotonicity; SO Preservation with the clause renamed apart from the unit goal only; the composition of the assignments.  IGLP: Lemma (Disjoint Substitution Commutativity); dGLP Reduce, which applies the reader counterpart once; Definition (Reduction Suspension and Failure) with ground substitutions; madGLP Input and Send.
2. `Grassroots/GLP/Typing.lean`: the typing of TGLP as one judgement, preservation and soundness; the example against Corollary (Extension to Subtyping), which GLP's type checker also accepts (run at GLP 273b80b).
3. The table, the decisions, the axioms, the check, the push.
4. The findings file in the project files, `lean-paper/findings-GLP-IGLP-TGLP-2026-12-29.md`, then the mail to the inbox `GLP`, to GLP #21, and the reply to Udi.
5. Delete `programs/tests/tmp_leancheck/` of this container's clone of GLP; it was never committed.
