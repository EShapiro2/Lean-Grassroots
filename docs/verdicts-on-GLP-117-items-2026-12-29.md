# The 117 items of GLP T24: my verdict on each

By Lean T3, 2026-12-29.  I read the file of the 117 items whole, GLP-ICLP-2026 at 4b7b069 in the form of a55a511, against my findings, my repairs and the Lean text of this branch.

"Lean" is a theorem in `Grassroots/GLP/`.  "By hand" is my reading, with no machine check.

**Changed the same day**, after an outside audit: `docs/on-the-outside-audit-2026-12-29.md` says which of these verdicts I withdraw.

## The verdict

- I agree with 106 items as they stand.
- I agree with 11 items after a correction: 10, 46, 59, 68, 73, 75, 79 and 81, and the proofs 21, 76 and 80, which take the same corrections.
- I reject none.
- For finding 1 I recommend the first repair, condition 4 of item 97.

## The corrections

**A.  Items 10, 46 and 59, Input.  A variable may come twice.**

- The text: T is "a term whose variables are fresh", and the goal person takes T "with each of its variables replaced by its paired variable".
- The case: T = f(Y, Y?).  It satisfies SO.  The assignment has f(Y, Y?), and the goal person has f(Y?, Y).  So Y occurs twice, and Y? twice.
- This contradicts item 12, and item 51, SO Preservation of maGLP.
- The items brought this fault.  The old Input put nothing in a goal.
- The correction: "T ∉ 𝒱 is a term that satisfies SO, whose variables are fresh variables of 𝒱̂ₚ, no two of them a pair".
- Item 21, the proof, then has: "the variables of T are fresh, and no two of them are a pair".

**B.  Items 73 and 75.  A Communicate is missing.**

- By item 68, part 3, a reader X? in a goal is replaced at once if some agent has {X? := Y?}.
- The case for item 75: s sends q the value f(X?).  Before the Send, s assigns X the value Y?.  The Send then brings X? to a goal of q, so the image has the Communicate of {X? := Y?} too.  The item has only the assignments "that were applied to T before it was sent", and this one was not.
- The case for item 73: the person answers a question with a reader Y?, and X? is in a goal of q.  The image has the Communicate p to q, and the item has only p to p.
- The correction, in both, is the phrase of item 71: "and by the Communicates of the assignments whose value is a reader that occur then".  Item 76, the proof, says the same.

**C.  Item 68, part 2.  An assignment stays for ever.**

- The text: {X? := T} leaves σₚ "when r' replaces X? by its value in a goal of G_q".
- The case: s assigns W the value f(X?), and then X the value a, before it sends W.  The Send brings f(a) to a goal of q.  The run never replaces X? in a goal, so by item 68 the assignment of X stays.  By item 75 the Communicate of it was taken, so it left.
- The correction, one more clause: "or when it brings to a goal of G_q a term in which X? was replaced by its value before".

**D.  Items 79 and 81.  A cold call to an agent outside P.**

- The person may name any agent, so a program may send msg(r, f(X?)) with r not in P.
- No Send of it is enabled, so by item 68 the message stays in the goal network of p.  If X is then assigned a, Communicate p to p of {X? := a} is enabled in the image, and it is never taken.  So the image is not live.
- The same holds of a message whose first argument is ground and is no agent: `send_to_net` passes it, and Cold-call of item 46 stops at it.
- The correction: "For authorised runs in which each cold call is to an agent of P".  Item 80, the proof, uses it in Communicate and in Cold-call.  The theorem that madGLP is grassroots has this already, by its local states.

## What comes from my audit, and what does not

From my findings 1 to 24: all but the parts below.  The list is long for three reasons.  One definition stands in three papers.  Each proof that changes is shown whole.  The mapping π and its proofs were wrong in three cases, and are written anew.

Not mine:

1. **Start.**  My finding 18 has the person and the network as goals.  GLP #21 asked that all agents have one initial state, so GLP T24 added the transaction Start.  Items 9, 10, 13, 16, 21 to 24, 45, 46, 49, 50, 52, 56, 58, 60, 62, 63, 66, 71, 72, 80, 82, 83 and 113.  I agree.
2. **A mapping of finite runs**, items 25, 26, 39, 68, 114 and 115.  I proposed for dGLP a fourth part of the configuration.  GLP T24 has the mapping read the run.  For dGLP the two are the same function, so `dglp_image` holds of it.  For madGLP the run is needed.  I agree, and prefer it, since the configuration stays as it was.
3. **Finding 25**, guards, items 6, 7, 8 and 20.  It is GLP T24's.  With `p(X) :- g(X?) | q(X?)` and g a defined guard, X? occurs in the terms of the guard and in the body.  It is a fault, and the repair is right.  By hand; Lean has no guards.
4. **Items 110 to 117.**  GLP #22 asked for them.  They are sentences of IGLP that rest on what the other items change.  I agree.
5. **The second repair of finding 1.**  I do not recommend it.

## Finding 1, the two repairs

1. Condition 4 of item 97.  Lean has `typing_preservation` and `value_soundness` with it.  Item 104 has the rest, the values of the writers in an output, by hand.  I checked item 104 step by step, and it holds.
2. The same type at each mode inversion.  It takes away what subtyping is for: a reply channel could then have only one type.  In Lean, `soundness` is with exact types, and this repair is not there.

I recommend the first.

## Each item

| Items | What | Verdict | By |
|---|---|---|---|
| 1, 27, 89 | assignments, substitutions | agree | Lean has assignments in this form |
| 2, 28, 90 | cGLP, Reduce | agree | Lean, `Reduce`; that it is the paper's text is by hand |
| 3, 40, 91 | no condition of acyclicity | agree | Lean, `communicate_terminates` |
| 4, 5, 19, 94 | Monotonicity | agree | Lean, `monotonicity`, `matching_monotone` |
| 6, 7, 8, 20 | guards | agree | by hand |
| 18, 93 | SO Preservation | agree | Lean, `so_preservation` |
| 17, 95 | Computation is Deduction | agree | Lean, `computation_is_deduction` |
| 9, 14, 45, 47, 48, 49 | maGLP, text | agree | by hand |
| 10, 46 | maGLP, transactions | correction A | Lean in part, see below |
| 11, 12, 21, 51 | maGLP, SO Preservation | agree, with A | Lean in part, see below |
| 13, 15, 22, 50 | maGLP, outcome and deduction | agree | by hand, see below |
| 16, 23, 24, 82, 83 | grassroots | agree | by hand; of item 24 see below |
| 25, 26, 39 | implementation, τ | agree | Lean, `dglp_image`, with σ a part of the configuration |
| 29, 36, 92 | proper run, outcome | agree | by hand |
| 30 to 35 | two lemmas deleted | agree | Lean has the example against the first; by search, no proof uses them |
| 37 | suspension | agree | Lean has the example against the old text |
| 38 | dGLP, Reduce | agree | Lean, `rounds_comms` |
| 41, 42, 43, 44 | dGLP is correct | agree | Lean, `dglp_image`, `dglp_progress`, `dglp_waiting`; fairness of the queue by hand |
| 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 112, 113 | madGLP, definitions | agree | by hand |
| 59 | madGLP, Input | correction A | by hand |
| 64, 65, 66, 67, 69, 70, 71, 72, 74, 76, 77, 78, 80 | π and its proofs | agree, with B, C and D | by hand |
| 68 | π | correction C | by hand |
| 73, 75 | Input and Communicate Implementation | correction B | by hand |
| 79, 81 | madGLP is correct | correction D | by hand |
| 84, 85, 86, 88 | small | agree | by hand |
| 87, 96, 97, 98, 99, 100 | condition 4 | agree | Lean, `typing_preservation`, `subtyping_unsound` |
| 101, 102, 103 | Well-Typing Preservation | agree | Lean, `typing_preservation` |
| 104 | with subtyping | agree | Lean but for the values of the writers in an output, which are by hand |
| 105 | Parametricity | agree | by hand |
| 106 to 109 | proofs by reference to GLP | agree | nothing to prove |
| 110, 111, 114 to 117 | IGLP, sentences that follow | agree | by hand |

## What Lean has of maGLP, and what it does not

GLP T24 asked if the Lean theorems hold of a run with Starts.

- `MaGLP.lean` has any initial goals, one goal of the network for all agents, and no Start.
- **SO Preservation** carries over by hand.  A Start of p can be moved to the beginning, since no transaction before it has p as a participant.  The goals network of a finite set of agents are read as one goal that has all of them as its arguments.  A Cold-call is then a Reduce of that goal, and an Input a Reduce of a goal person.  The clause of that Input satisfies SO exactly if no two variables of T are a pair, which is correction A.
- **Computation is Deduction** of Lean is of the goals of all agents together, from M and the clauses of the persons and of the network.  Items 15 and 22 say more: for each agent, from M alone.  This does not follow from the Lean theorem.  The proof of item 22 is right by hand.
- A Lean text of the maGLP of item 46, with Start, is not written.

## Item 24, the social graph

The proof says that the last clause of `agent` for the person's stream takes each message that no other clause takes.  The program has this clause, "User catch-all" in `programs/social/graph/core/agent.glp`.  The paper does not show it.  The proof also says that a message that waits, waits for a value of the person.  I read the clauses and saw no other case, but I did not check all the procedures that the agent calls.

## A small thing in the text of item 83

"… a Send … agrees on the sender with no Start, Reduce or Input, which leave Mₚ as it is".  A Reduce of `'_send'` adds a message to Mₚ.  What the proof needs is true: none of them removes a message or marks it pending.
