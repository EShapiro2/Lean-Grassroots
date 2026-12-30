# The three GLP papers on their branches `revision`

Lean T3, 2026-12-30.  Read at GLP-ICLP-2026 42c1c6b, Moded-Types b0fc174 and CGLP bcb4ad2.

| Paper | Commit | Word |
|---|---|---|
| GLP | 42c1c6b | The definitions, statements and proofs are right.  Two sentences need a correction (1, 2). |
| TGLP | b0fc174 | The definitions, Theorem Soundness and its proof are right.  Two examples and one remark need a correction (5, 6, 7). |
| IGLP | bcb4ad2 | One fault, in Definition Globalize (3).  One wrong phrase in Definition Global Link (4).  The rest is right. |

## Corrections

**1. GLP, `appendix-guards.tex`, Guard predicates.**  "A guard suspends while no instance of its argument under a readers substitution decides it (Section ...)."  Section Guards, to which it refers, has the opposite: a guard suspends if it does not succeed but some instance of it would succeed.  `integer(X?)` suspends, and its instance `integer(3)` succeeds.  The sentence is older than the revision.
Correction: delete the sentence.

**2. GLP, `maglp.tex`, after Definition Multiagent GLP.**  "Cold-call is the exception, as once agents share a paired variable they can use it to communicate indefinitely; moreover, ..."  The sentence that it followed is deleted, so it is the exception to nothing.
Correction: "Agents that share a paired variable need no Cold-call, and an agent may introduce two friends to each other."

**3. IGLP, `madglp.tex`, Definition Globalize, the last sentence.**  The new sentence has: "if p has a goal global_send(Y?, _r(p,j), q') ... then i = j".  The sentence before the revision had: a goal "that Globalize spawned for Y?".  The two differ.  Let p export V? under _r(p,1), and then assign V := Y?.  The goal is then global_send(Y?, _r(p,1), q).  Now p exports the writer Y.  By the new sentence its name is _w(p,1), so one index is of two pairs.  The proof of Lemma Images has "So the names _w(a,j) and _r(a,j) are of one pair", which is then false, and claim 1 of the lemma fails: q joins the two names, and its goal has the pair of V where maGLP has the writer Y.
Runs of this case, `docs/check-of-the-revision-2026-12-30/alias.py` with the program of GLP T24: with the new sentence 1,570 of 4,000 fail the check, and with the sentence before the revision none of the same 4,000 fails.  The failures that I read are of the images.  I saw no wrong answer of a program.  The earlier random runs do not have the case: 5,000 of them passed with either sentence.
Correction: "In cases 1 and 2, i is the next index, unless p has the entry or the goal of the name that it gave to the other end of the pair: then i is the index of that name."

**4. IGLP, `madglp.tex`, Definition Global Link.**  "an entry (X_q, p, i) at index i in q's global writers table".  By Definition Localize the entry is at the next index k of q.
Correction: delete "at index i".
The sentence after the list has "the inner ends X_p? and X_q have no maGLP counterpart".  By Definition maGLP Pair each of them has an image.
Correction: delete the sentence "The maGLP writer X corresponds to ... counterpart."  Definition maGLP Pair has the correspondence.

**5. TGLP, `full/typed-examples.tex` and `full/typed-parameterised-types.tex`.**  Both have `Stream ::= [] ; [_|Stream].`, and the first has the declaration `merge(_?,_?,_)`.  Section Typed GLP has "A program ... writes no _ or _? in a declaration or in a type definition", and the proof of Theorem Soundness uses it.
Correction: write `Integer` in place of `_` in the two types, and delete the sentence on "weaker type declarations".

**6. TGLP, `full/well-typing-merge-example.tex`.**  It gives X the type `_` and Xs the type `Stream`.  By Definition Type Assignment both are in input places, so their types are `Integer?` and `Stream?`.  It calls the fourth clause of the program "Clause 3".
Correction: delete the example.  Example Well-typed Clause has the same clause, and nothing refers to this one.

**7. TGLP, `full/glp-guards.tex`, Remark Guards and SRSW.**  "X? may additionally occur once in the body."  The GLP paper has now the condition that X is ground-guarded if the guard is a defined guard.  Definition Guarded Clause here has "Guard arguments are readers paired to head writers", and the GLP paper lets a defined guard have writers.
Correction: delete the definition, the paragraph on the three values and the first paragraph of the remark, and cite the GLP paper for them.

## Shorter and simpler

**8. TGLP: one condition for a variable pair in place of the cases (a) and (b), twice.**  This is the largest simplification that I found.
- Definition Type Assignment, add at the end: "In a head, the type of V is the dual of this state."
- Definition Well-Typed Clause, condition 3: "For every variable pair X and X? in C, the type of X is the dual of the type of X?."
- Definition Well-Typed Clause with Subtyping, in place of (a) and (b): "the type of X is a subtype of the dual of the type of X?."
- Section Subtyping: delete the two sentences on a head-body pair and on a head-head pair.
- Section GLP Semantics: delete "In a source clause head every variable is pending, so the condition ... of the type of X?."
- Example Well-typed Clause, condition 3: "The types of each of the four pairs are dual."

The new condition is equivalent to (a) and (b) in each of the four cases, by A? <: B? iff B <: A.  The Lean definition `ClauseT` has this form, and Theorem Soundness is proved in Lean of it.  The proof of Lemma Parametricity then needs one case for a pair in place of two.  Now it takes each head-head pair as dual, and with subtyping such a pair need not be dual.

**9. GLP: Remark Guards and SRSW.**  Delete it.  Definitions Guarded Clause and SRSW of a Guarded Clause have what it says, and nothing refers to it.  Definition Guarded Clause has "The arguments of a guard are readers paired to head writers", and the argument of `widowed_writer` is a writer.  Write "The variables of a guard are readers paired to head writers, but for `widowed_writer`, whose argument is a writer; ...".

**10. GLP: *pending* is defined twice**, in Section Multiagent GLP and in the proof of SO Preservation of cGLP.  Define it once, before Proposition SO Preservation of cGLP, and delete the other two sentences.

**11. GLP, `maglp.tex`, "We resolve this in two steps".**  Delete "The first transaction of an agent, Start, names ... (Definition; Remark)."  Definition Multiagent GLP has it.

**12. IGLP, `madglp.tex`.**  Delete the paragraph "madGLP defines four transactions ...", but for its first sentence and the reference to the definitions.  The specification has each transaction, and Definition madGLP Transition System has the equivalence.  If the short version needs the paragraph, keep it there.

## What was checked, and how

- **GLP.**  In Lean, of the Reduce of this commit, with no guards: SO Preservation, Computation is Deduction and the solution of an acyclic run, for cGLP and for maGLP.  By hand: Monotonicity with its list of guards, SO Preservation with Guards, and the grassroots proofs.
- **TGLP.**  Theorem Soundness is in Lean, `original_soundness_subtyping`, with condition 4 and with no guards.  Lean has a subtyping relation with the properties that Transfer uses, and not Definitions Simple Prefix and Prefix Acceptance; I checked by hand that these give the properties.  I checked each step of the new proof by hand: Transfer, Base, Replacement, Reduce and Outcome.  The example against dropping condition 4 is right.
- **IGLP.**  In Lean: dGLP, that each run has an image.  By hand, as compared with the text that I checked on 2026-12-29 (GLP-ICLP-2026 1fd7a72): Definition Apply and its uses in Reduce, Input and Send; Localize; the lemmas Both Ends, Images, Delivery and π is Correct; the closures in the grassroots proof.  By runs: the check of item 3.  No proof uses the deleted lemma Globalize-Localize, and no reference in the three papers is broken.
- Of the five questions that wait for Udi, I checked the proposed text and count none as approved.  The text of condition 4, of X? in a guard and the body, of `widowed_reader`, and of Start, Cold-call and Input agrees with the proofs.  I did not check the code of `string_to_term`.
