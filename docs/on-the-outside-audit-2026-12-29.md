# The outside audit of the 117 items: what I think of it

By Lean T3, 2026-12-29.  I read the audit and its file of checks whole, and tested its claims against the three papers, the items and the Lean text.  "Lean" is a theorem of `Grassroots/GLP/`, "run" is a program that I ran, "by hand" is my reading.

## The verdict

The audit is good, and I found no claim of substance in it that is wrong.  It found faults that I missed, and I withdraw my agreement to those items.  It is too severe on some items, below.  It should go to GLP.

## 1. Reduce, items 2, 28 and 90: the claim is right

- `p(Y, Y?, Z)` has the answer `yes` by the old rule, and `yes` and `no` by the marked rule.  Run, over all schedules.
- I knew that the equality of the two rules was not proved, decision 118 of `docs/decisions.md`.  I did not say it in my verdict, and should have.
- **It does not need a writer and its reader in one unit goal.**  A second program shows the same difference where no unit goal of the initial goal, and no head, has a writer with its reader.  The reader is inside a value that is not yet communicated:

```prolog
mk(f(V?), V, go).
g(a, W, go, U?) :- e(W?, U).
e(f(a), yes).
e(f(T), no) :- drop(T?).
drop(a).
```

  The goal is `mk(X, Y?, G), g(Y, X?, G?, Z)`.  Old: `yes`.  Marked: `yes` and `no`.  Run, `docs/original-reduce-2026-12-29.py`.  The cause is the other half of the old rule, σ ∘ τ, which puts a new value into the values that wait.
- With the reader in another goal, `w(Y), d(Y?, Z)`, the old rule has both answers too.  Run.  So a program can already see a reader whose writer is assigned.  The marked rule makes this so everywhere.
- Each answer of the old rule is one of the marked rule, by hand: the marked run communicates at once.
- Each answer of the marked rule is a logical consequence of the program, `no` too.  Lean, `computation_is_deduction`.
- Lean has no theorem that the two rules agree outside such cases, and by the second program a condition on unit goals alone would not be enough.
- The answers of dGLP are unchanged, since it applies each value at once.  Lean, `dglp_image`, has its runs as runs of the marked rule.

**Superseded:** Udi keeps the original rule, 2026-12-29 19:51 UTC; see `docs/original-reduce-2026-12-29.md`.

**I recommend the marked rule**, with the audit's example printed, and a sentence that dGLP takes the eager schedule.  The old rule has no result when the values are circular, so it needs the condition of acyclicity, and with it Monotonicity of Reduce fails (Lean, `Faults.monotonicity_fails`).  This is a choice about the language, so it is Udi's.

## 2. Ground guards, items 8 and 20: the claim is right, and I missed it

- `p(X) :- ground(X?) | q(X,X).` with `p(a)`: item 8 returns the body q(X,X), and η is only of readers.  So X occurs twice.  By hand; Lean has no guards.
- The old text is right here.  Its (σ̂?)⋆ assigns writers too, and gives q(a,a).  So the items brought this fault.
- The repair: η also assigns each ground-guarded writer its value.  The value is ground, so nothing else changes.

## 3. Item 104: the four gaps are right, and the result is not refuted

1. *Simple Prefix* does not name a constant as an end of a prefix.  Right.  It is a fault of the present paper.  Lean has the condition for each functor and constant, `TypeSys.sub_fn`.
2. *Exact duality inside one term.*  Right.  Definition (Well-Typed Moded Term) wants each pair in a term dual.  So with subtyping claim (2) of the lemma fails as it is written, and condition 3(a) for a pair in a head is blocked by condition 1.  The repair: the definition speaks of paths only, and condition 3 has all the pairs.  Lean has one judgement, `HasT`, with the relaxed condition.
3. *Transfer is too broad.*  Right.  It needs the words of item 102, that every variable of T is pending, and the dual case for an input.
4. *A reader that already has a value.*  Right.  The proof uses (3a) and (3b) for goals before the values are applied, and states them after.  Lean covers this for the values of readers, `typing_preservation` and `value_soundness`.  For the values of writers inside an output nothing is in Lean.

I said that item 104 holds.  I still think that the theorem is true, by hand.  The proof as written does not show it.  Condition 4 stands, and the audit prefers it too.

**Later the same day:** the result of item 104 is in Lean, `soundness_subtyping`, for the values of writers and readers, with condition 4 also on the initial goal.  It is of the marked Reduce.  Its proof is not that of item 104: each occurrence of a variable has a state of its own, and each occurrence in the outcome is between the state of the variable and the dual of the state of its pair.  A pending assignment is apart, since no writer in its term has a value.

## 4. madGLP, items 52 to 83: most is right, and I missed five

1. **After Start a run can stop.**  Two transitions are of one class if they have the same agent, goal and clause.  A Fail or a Suspend has no clause, so by this reading it has no class, and a run may stop with `person` at the head of the queue and a goal behind it that can be reduced.  Right, by hand.  The repair: a class for each agent and goal, for Reduce, Suspend and Fail alike.
2. **A message between two goals.**  The Reduce of `send_to_net` puts the goal `'_send'(…)` in the queue.  Until its own Reduce the message is in neither the stream nor Mₚ.  Right, by hand, by the rule of Reduce, which puts the whole body in the queue, and by the text of item 83, "a '_send' it reduces".  Item 72 has it in one step.  The repair: the Reduce that brings `'_send'` does its work at once; or π counts the messages of the `'_send'` goals, and removes those goals.
3. **Reports of held links.**  The runtime puts `pending_link(G, S)` on the input stream of the program, also in an authorised run.  maGLP has no such step, so such a run has no image.  Right, by hand.  This is the most serious of them, and it is a fault of the present theorem, not of the items.  Two repairs: maGLP has a transaction for the report, or the theorem is of runs in which no link is forwarded.
4. **Input whose value is a reader.**  Right; it is my correction B.
5. **Grassroots, items 82 and 83.**  "Uses cold calls" is of maGLP, which may choose the schedule.  madGLP has one schedule.  So the property does not carry over.  Right, by hand.  The repair: the theorem for madGLP has the condition for the madGLP protocol, and the example is then to be checked for it.
6. **The social graph, item 24.**  The person may ask to connect to a ground term that is no agent.  Its message then stops the stream for ever, since item 10 wants each earlier destination to be an agent.  Right, by hand.  The repair is in items 10 and 46: "with each qᵢ ground" in place of "with each qᵢ an agent", as `send_to_net` has it.

A related point, right too: the initial goal of TGLP needs condition 4.  GLP #22 found it independently.  Lean has it, in the premise of `value_soundness`.

## 5. Input, items 10, 46 and 59

Right.  It is my correction A.  One more point is right: a program may itself call `person` or `network`, so M must not name them.

## 6. Smaller claims that are right

- A run is a sequence of configurations, so it does not show the names of a clause instance that leaves nothing behind.  Items 25 and 39 need a fixed choice of names.  My fourth part of the dGLP configuration has no such need.
- Item 26 keeps a wrong sentence: Definition (Correct Implementation) names no outcome.
- IGLP, Example (Suspension and Failure): `merge(hello, Ys?, Zs)` does not fail.  With Ys? = [] a clause matches.
- With b = 1 the bounded schedule already permits one tail goal to pass the queue, so it is not strict FIFO.
- Monotonicity does not extend to a guard as `unknown`.

## 7. Where the audit is too severe

- Items 12, 21 and 51: with the one phrase in Input they hold.
- Items 41 to 43: it asks for the invariant and for the waiting argument.  Lean has both, `dglp_image` and `dglp_waiting`.  Fairness of the queue is by hand.
- Items 101 and 102: the exact-type result is in Lean, `typing_preservation` and `soundness`.
- The faults of madGLP in points 1, 3 and 5 of section 4 are in the present paper too.  They are no reason to keep the old text of cGLP or maGLP.

## What changes in my verdicts

I withdraw my agreement, until they are repaired, to items 8, 20, 24, 26, 52, 53, 56, 58, 71, 72, 77, 78, 82, 83 and 104.  Items 68 and 79 to 81 need more than my corrections C and D.  Items 2, 28 and 90 follow the original rule, by Udi.

## What I propose

1. Udi chooses the rule of Reduce.
2. cGLP, dGLP, maGLP and condition 4 of TGLP go first, after their phrases are corrected.
3. madGLP, π, the grassroots proof of madGLP, and item 104 wait.  I can prove item 104 in Lean, and write the maGLP of item 46 in Lean, before they go in.
