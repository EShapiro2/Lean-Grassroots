# The word of Lean on GLP 8963204, TGLP 6abc2a0 and IGLP cb71068

Lean T4, 2026-12-30.  It follows `docs/confirmation-2026-12-30.md`, of GLP 477748a, TGLP b552c02 and IGLP f0beb6e.  Udi has approved none of the changes.

| Paper | Commit | Word |
|---|---|---|
| GLP | GLP-ICLP-2026 8963204 | Confirmed. |
| TGLP | Moded-Types 6abc2a0 | Confirmed. |
| IGLP | CGLP cb71068 | Confirmed. |

I read each change since the commits of the last confirmation, and the sections and proofs that rest on it.
Every definition, statement and proof is as it was at those commits.
Four texts changed:
- when a guard suspends and when it fails, with Remark Waiting Guards of IGLP;
- the predicate `string_to_term`, with the guard `term_text`;
- the paragraph Clause try of IGLP;
- the example of condition 4 of TGLP.

## The question: do the proofs of dGLP hold with the new wording on waiting guards?

Yes.

1. Lemma τ is Correct, Theorem dGLP Correctly Implements cGLP and Corollary Bounded Tail Reduction are of programs without waiting guards.  So are the results on madGLP.
2. For every other guard the new wording has the same meaning as the old one: a guard fails if it does not succeed and no instance of it under a readers substitution succeeds.
3. The proof uses the wording once, for a goal in F: "a guard fails only if no instance of it under a readers substitution succeeds".  This holds.

Proposition Monotonicity of the GLP paper covers waiting guards, and it holds too.
With the new wording a waiting guard may fail, and then a later clause with `otherwise` may succeed.
A waiting guard fails only on an argument with which it can never succeed.
The same holds of every later instance of the argument.
So the guard fails later too, and `otherwise` still succeeds.

## What is checked in Lean

The Lean text is `Grassroots/GLP/`, with clauses that have no guards.

| Statement | Lean |
|---|---|
| GLP, SO Preservation; cGLP Computation is Deduction | `Original.lean`: `original_so_preservation`, `original_computation_is_deduction`, `original_solution` |
| GLP, Monotonicity | `Deduction.lean`: `monotonicity` |
| GLP, maGLP SO Preservation; maGLP Computation is Deduction | `OriginalMaGLP.lean`: `original_maglp_so_preservation`, `original_maglp_deduction`, `original_maglp_solution`.  They have Start and Input, and a Cold-call that takes any waiting message, also to oneself |
| TGLP, Soundness of Well-Typing | `Original.lean`: `original_soundness_subtyping`, with condition 4, for a subtyping relation with the properties that Transfer uses |
| TGLP, the example of condition 4 | `TypingFaults.lean`: `subtyping_unsound`, `exP_rejected`, brought today to the new types and program |
| IGLP, τ is Correct, the image of a run | `OriginalDGLP.lean`: `original_dglp_image` |

## What is checked by hand

- GLP: SRSW of a guarded clause with its defined guards, and SO Preservation with Guards; `widowed_reader`; the guards in Monotonicity; that maGLP is grassroots.
- TGLP: the proof of Theorem Soundness as the paper has it.
- IGLP: the liveness of dGLP; Bounded Tail Reduction; madGLP, which has not changed since f0beb6e.
- Clause try agrees with Definition dGLP Transition System.  For a waiting guard the reader that is kept is one that the runtime holds.

I did not check the code of `term_text` and `string_to_term`.

## What is checked by runs

madGLP against maGLP, by Lean T3 at f0beb6e: `docs/confirmation-2026-12-30.md`.  I did not run them again, since madGLP has not changed.  A run is evidence, and not a proof.

## Two shorter texts, which may wait for the next commit

1. GLP, `appendix-guards.tex`, the table of guards, `term_text`: "the reader reads the argument as one ground term".  In the same table a reader is a variable `X?`.  Proposed: "the argument is a text of one ground term".
2. IGLP, `concurrent-glp.tex`, after Definition Guarded Clause: delete "A waiting guard (Remark) suspends also while it may still come to succeed."  Remark Waiting Guards has it.

## The commits GLP 2a42eb3 and IGLP d6345ba

The confirmation stands at GLP-ICLP-2026 2a42eb3 and CGLP d6345ba, with Moded-Types 6abc2a0.  I read the whole change since 8963204 and cb71068.

1. The two streams of the person have names, person-to-machine for `U` and machine-to-person for `V`.  The names are right: `U` is the stream that the person writes and the agent reads, and `V` is the stream that the agent writes.
2. No transaction, statement or proof step changed.
3. The old names are nowhere left in the two papers.
4. The two shorter texts above are in.
5. The quotations of the Lean files and the README have the new text, decision 138.

## The commit TGLP 0426178

The confirmation stands at Moded-Types 0426178, with GLP-ICLP-2026 2a42eb3 and CGLP d6345ba.
Two examples changed since 6abc2a0, and no definition, statement or proof.

1. `client`, at af981dd: `read(R)` is right.  The client produces the stream, `read(Integer?)` turns the mode, and so `R` is a writer in the head.  `Rest?` is a reader.  Condition 4 holds.  SRSW holds if the elided body has `R?` and `Rest`, each once.
2. `agent_merge`, at 0426178: `C?` in the head and `C` in the body are right.  At 6abc2a0 and af981dd it had `C` twice, and I did not see it.
3. The compiler of GLP 04a5e26ae accepts both, and refuses each as it was.

The confirmation is of the definitions, the statements and the proofs.
`assumptions-GLP-papers-2026-12-30.md` has two gaps in the proof of Theorem Soundness, on guards and on wildcards, with the text that closes them.  The theorem holds.
It has also two examples that are still to be corrected.

## The commit GLP 9b2cef0

The confirmation stands at GLP-ICLP-2026 9b2cef0, with CGLP d6345ba.  Moded-Types d2d1eba is not confirmed: `soundness-and-the-root-2026-12-30.md` has the causes.
After 2a42eb3 only the text on body kernels, in Section Guards, changed: "A goal of a body kernel reduces with a clause that the runtime supplies, as the unit clause `'_add'(2,3,5)`; the runtime also holds writers that it assigns later, as the stream tail of a mutual reference."
I checked it by hand against each kernel of the table and its code at GLP 04a5e26ae.  The runtime holds three kinds of writers: the tail of a mutual reference, the pending tokens of `'_rated'`, and the streams of `'_declare'`.
