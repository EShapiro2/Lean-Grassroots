# The check of file 1

Lean T3, 2026-12-29.  The file is `docs/pending-2026-12-29/lean-findings/file-1-marked-items.md` of GLP-ICLP-2026 at 32e9f17, 99 items.  I read all of it.

Lean is this repo at df73692, and `OriginalMaGLP.lean` for items 27 and 28.  "By hand" is a check of mine that no machine did.  The two examples were run: `python3 -I docs/check-of-file-1-2026-12-29.py`.

## Result

- Two proofs have a false sentence: items 26 and 54.  Both claims hold, and the repairs are below.
- Items 11 and 64 leave one case open, and item 28 needs one more sentence.
- Items 23, 24, 27, 58 and 94 are right.
- In the other items I found no fault.  Not checked: the claim of item 5 on every guard of the catalogue, and the program of item 30.

## The faults

### Item 26, SO Preservation with Guards

The sentence: "A and Hθ̄ have the writer mgu σ̂' obtained from σ̂ by removing the assignments of the ground-guarded writers and applying θ̄ to its terms".

It is false.  The goal is `p(Y, Y?)` and the clause is `p(a, X) :- ground(X?) | q(X?, X?)`.

1. σ̂ = {Y := a, X := Y?}, and X?(σ̂?)⋆ = a, so the guard succeeds.
2. Hθ̄ = p(a, a).
3. The goal has Y? against a, so its matching with Hθ̄ suspends.

The repair does not match A with Hθ̄.  In place of "A and Hθ̄ have the writer mgu … applies to A and the clause (H :- D, B)θ̄. With E as there, every variable occurs at most once in E." I propose:

> Let E consist of the goals G ∖ {A}, the terms of the pending assignments of σ, the goals (D, B)θ̄, and the term (Xσ̂)θ̄ of every writer X that σ̂ assigns and that is not ground-guarded. The terms of the writers of A are disjoint subterms of Hθ̄, and those of the writers of H are disjoint subterms of A. So every variable occurs at most once in E, as in the proof of Proposition (SO Preservation). No ground-guarded writer or its reader occurs in E, and θ̄ agrees with (σ̂?)⋆, so (D, B)(σ̂?)⋆ = ((D, B)θ̄)(σ̂?)⋆, and likewise for the terms. So the replacements of that proof apply to E.

By hand.  Lean has no guards.

### Item 54, "This ends"

The sentence: "by SO, a variable whose term is not ground has one occurrence in the goals and the terms of σ̂, so its term is moved at most once."

It is false.  The goal is `p(f(Z?), Z)` and the clause is `p(X, a) :- ground(X?) | q(X?, X?)`.

1. σ̂ = {X := f(Z?), Z := a}.
2. The term of X is f(Z?), which is not ground.
3. X? occurs twice in the body, and f(Z?) is moved twice.

The repair:

> This ends: a ground-guarded writer has a term that becomes ground, and by SO every other variable has one occurrence in the goals and the terms of σ̂, so its term is moved at most once.

By hand.

### Items 11 and 64, Cold-call

T may have the reader N'?, if q sent its network input stream to p, and p sends it back.  Then N'? := [msg(q, T)|N''?] has N'? in its own term.  Items 1 and 77 exclude such an assignment, and the text of Cold-call does not have the condition.

I propose to add to Cold-call "and N'? does not occur in T".

### Item 28, maGLP Computation is Deduction

"X?κ = Xκ = Tκ for every assignment" needs that r assigns no reader twice.  I propose to add: "No reader is assigned twice in r, since after its assignment its writer occurs in no goal and no pending term (Proof of Proposition (maGLP SO Preservation))."

## The six items, against Lean

| Item | Verdict | Lean theorem | Where the text and the theorem differ |
|---|---|---|---|
| 23 Computation is Deduction | right | `original_computation_is_deduction` | Lean is for every solution of σₙ, so also for σₙ⋆ |
| 24 SO Preservation | right | `original_so_preservation` | Lean states the goals.  Claims (1) and (2) of the text are the invariant of the proof in Lean for the marked Reduce |
| 27 maGLP SO Preservation | right | `original_maglp_so_preservation` | Lean has Input with fewer conditions on `T` |
| 28 maGLP Computation is Deduction | right with the sentence above | `original_maglp_deduction` | Lean is for every solution of σᵣ, and from any configuration of the run, so also from the one after Start p |
| 58 τ is Correct, Image | right | `original_dglp_image` | Lean has the goals up to order, B before R, a renaming apart, and no identifiers |
| 58 τ is Correct, Liveness | right, by hand | none for this Reduce | `dglp_waiting` and `dglp_progress` are of the marked Reduce, and Lean has not that each goal of the queue comes to its head |
| 94 Well-Typing Preservation | right | `typing_preservation` with condition 4, `original_soundness_subtyping` | see below |

Item 94.  `typing_preservation`, with condition 4, gives that Gᵢ is well-typed with condition 4, and (ii) and (iv) for the terms of σᵢ.  It is of the marked Reduce.  For the original Reduce Lean has claim (1), `original_soundness_subtyping`.  Claims (2) and (3) for Gᵢσᵢ⋆ are by hand.

Two remarks on item 94:

1. With exact types claim (1) holds without condition 4: `soundness`.  The text needs condition 4 for claim (2), and with subtyping it is needed for claim (1) too.
2. "By SO, no writer that σᵢ assigns occurs in Gᵢ or in the terms that such steps bring to it" is claim (2) of the proof of SO Preservation, and not the proposition.  Cite the proof.

Both the text and Lean are of clauses without guards.  Lean has no wildcard type.

## maGLP in Lean

`Grassroots/GLP/OriginalMaGLP.lean` has item 11, with the original Reduce, and the theorems of items 27 and 28.  It was written after the first version of this check, on the same day.  That no reader is assigned twice in a run is `AInv.once`.

## The repaired file

I compared file 1 at GLP-ICLP-2026 e35f374 with 32e9f17.  Items 11, 26, 28, 54, 64 and 94 are changed, and no other.  Each has its repair, and the new sentences are right, by hand.  So I have no open correction to file 1.  Still not checked: the claim of item 5 on every guard of the catalogue, and the program of item 30.
