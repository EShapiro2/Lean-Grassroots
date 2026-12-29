# The original Reduce is kept: what breaks, and which of the 117 items change

By Lean T3, 2026-12-29.  Udi, 19:50 UTC: "I want to keep the original definition.  what breaks if I do?".  Udi, 19:51 UTC: "OK, keep the original deinition".

"Run" is `docs/original-reduce-2026-12-29.py`, all schedules of three programs.  "By hand" is my reading.  Every Lean theorem of cGLP is of the marked rule.

## The original rule has two halves

1. **The body**: B(σ̂?)⋆.  The values of this step go into the new body at once.
2. **The assignments that wait**: σ ∘ τ.  A new value goes at once into the terms of the assignments of σ.  The alternative is σ ∪ τ: it waits there, and is communicated.

The example of the audit, `p(Y, Y?, Z)`, is of the first half.  With the first half alone its one answer is `yes`.  Run.

## What breaks

**1.  madGLP does not implement maGLP, because of the second half.**  This is a fault of the present papers, and no proof can repair it.

```prolog
mk(f(V?), V, done).
y(done, a, go).
k(go, f(T), early) :- drop(T?).
k(go, W, U?) :- e(W?, U).
e(f(a), yes).
e(f(T), no) :- drop(T?).
drop(a).
```

Agent p has `mk(X, Y?, D), y(D?, Y, Go)`, and agent q has `k(Go?, X?, Z)`.

- maGLP, by the original rule: the answers are `early` and `yes`, never `no`.  Run, with the goals of the two agents in one resolvent.  When p assigns Y the value a, σₚ ∘ τ makes the waiting X? := f(Y?) into X? := f(a).
- **Corrected at 20:44 UTC.**  I wrote here, by hand, that madGLP can give `no` for these goals.  It cannot: the queue of p reduces `y` before the value of X is sent, so f(a) is sent.  madGLP has `early` and `yes`.  Run.
- madGLP gives `no` when `y` waits a few steps more: agent p has `mk(X, Y?, D), y(D3?, Y, Go), s(D2?, D3), s(D1?, D2), s(D?, D1)`, with the unit clause `s(done, done)`.  Then f(Y?) is sent before Y is assigned.  If Go comes to q first, and then f(Y?), q reduces `e` to `no` before a comes.  Run: `docs/madglp-two-answers-2026-12-29.md` has each transition.
- By the original rule maGLP has `early` and `yes` for these goals too, and never `no`.  Run.
- p cannot reach into a message that it has sent.  σ ∘ τ says that it can.
- With σ ∪ τ maGLP has `no` too.  Run.

dGLP is not touched, since all its values are at one agent.

**2.  An implementation takes steps that cGLP does not have**, those with circular values.  So the theorems on dGLP and madGLP stay "for acyclic runs", as they are now.

**3.  Monotonicity is only of matching.**  "The GLP reduction of an instance of A with C succeeds" holds.  "The instance can be reduced" does not, since the Reduce may have become circular.  In Lean `Faults.monotonicity_fails` has the example, with the condition of acyclicity on the marked rule; on this example the original rule does the same, by hand.

**4.  The strong form of SO of maGLP, items 12 and 51, is false as written.**  The goal `p(Y, Y?)` with `p(f(V?), W) :- q(W?), r(V)` gives the goal q(f(V?)) and leaves Y? := f(V?) in σₚ.  So V? occurs twice.  Run.  It holds of the goals and the assignments that are pending: those whose value no Communicate and no Reduce has yet put in the place of its reader.  That every goal satisfies SO holds.

**5.  My Lean theorems were of the marked rule.**  They are now also of the original rule, with σ ∘ τ and with σ ∪ τ: `Original.lean` and `OriginalDGLP.lean`.  maGLP is still of the marked rule.

## What does not break

SO Preservation, Computation is Deduction, dGLP implements cGLP for acyclic runs, and Soundness of typing.  In Lean, of the original rule, with σ ∘ τ and with σ ∪ τ; of dGLP, the image of each acyclic run.

## What is needed all the same

- The clause is renamed apart from G and σ, and not from A alone.  Lean, `Faults.so_preservation_fails_apart_from_goal`.
- The assignments of a readers substitution do not jointly satisfy SO; they are to distinct readers.  Items 1, 27 and 89.
- The unit goals have identifiers.  Item 28.
- dGLP applies the values until none is left, items 38 and 58.

## The items that change

| Items | Change |
|---|---|
| 2, 28, 90 | the original Reduce, with "C, renamed apart from G and σ", and in 28 the identifiers |
| 3, 40, 91, 103 | drop: the present text stands |
| 4, 29, 92 | drop "with σₙ acyclic": it always is.  The rest of 29 stands |
| 5, 19, 94 | end at "succeeds at step j"; drop "and so the instance can be reduced" and its proof |
| 8, 20 | the present (σ̂?)⋆ stands, so the fault of `q(X,X)` goes; keep finding 25, the defined guards |
| 17 | the proof, with the closed body; the solution κ stands |
| 18 | the proof: an assignment stops being pending also when a Reduce puts its value in the place of its reader |
| 12, 21, 51 | "the pending assignments" in place of the readers substitutions |
| 38, 58 | keep the repeated application; drop the sentence on circular assignments; name acyclic runs |
| 41, 43, 44, 54, 79, 81 | "acyclic" comes back.  Item 54 needs a new definition for madGLP, since item 65 deletes the substitution that the old one names: each writer mgu is acyclic, and so is the set of all the assignments of the run |
| 42 | the proof: the Reduce of cGLP closes the body, and Communicates follow for the other goals only |
| 71, 72 | the same |
| 101 | drop "with σₙ acyclic" |
| 102 | the case Reduce, with the closed body in place of η |
| 39, 68, 73 to 80 | by the choice below |

The others do not depend on the rule.  Corrections A to D, and the audit's, stand.

## The choice

Udi chose σ ∪ τ, 2026-12-29 20:52 UTC: "ok, so do it".

- **σ ∪ τ in the original rule**, all else of it kept: items 39 and 68 stand as sets of assignments, and madGLP can be proved.  The answers of the audit's example stay `yes` alone.  Some programs in which a value waits get one more answer.
- **σ ∘ τ as it is**: items 39 and 68 must compose, and the theorem that madGLP implements maGLP, and what rests on it, must be given up or restricted.

I recommended the first.

## Where σ ∘ τ is in the papers

- GLP, `sections/glp.tex`, Definition (cGLP Transition System), Reduce; `sections/appendix-proofs.tex`, the case Reduce of the proof of Computation is Deduction.
- IGLP, `sections/concurrent-glp.tex`: the same definition; Lemma (Disjoint Substitution Commutativity) and the proposition after it, which compose the substitutions of several reductions, and with a union need no commutativity.  `sections/dglp.tex`: the implementation mapping, `σ_r = τ₁ ∘ … ∘ τₖ`, and Remark (No Occurs Check).
- TGLP, `sections/glp.tex`: the same definition, in an older form; `sections/glp-semantics.tex`: the case Reduce.

The transitions of dGLP and of madGLP do not have σ ∘ τ, so they stay.
