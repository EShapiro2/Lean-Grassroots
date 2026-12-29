# IVMAT at f1a2b1f: what the proofs in Lean show, and what can be simpler

By Lean Paper T2, 2026-12-29.  The Lean text is `Grassroots/IVMAT/`, on the branch `claude/project-thread-1qengv` of `EShapiro2/Lean-Grassroots`.  The table of the statements is in `README.md`, and how each definition is written in Lean is in decisions 116 to 129 of `docs/decisions.md`.

## What is proved

- Lemma Invariants: items 1, 2, 4, 5 and 6.
- Proposition Safety, of each run.
- Lemmas Termination, Delivery, Votes Unwilling and Attempts that Stay.
- Proposition Liveness in a Run with Stopped Agents, and its two corollaries.
- Proposition Completeness.
- Theorem Sufficient Voters, both items, and Corollary Strong Consistency.
- An example, `Grassroots/IVMAT/Example.lean`, that has each assumption of the theorem.  It has two persons, a recipient and an act with no guard, and no act that creates an agent.

Each statement holds.  Two sentences are missing from the proof of Completeness: items 8 and 9 below.

The contracts are abstract in Lean.  `Sys.WF`, `Names`, `Heads`, `Tests`, `Acts` and `Firsts` list what the proofs use of the Calculus: W2, W3, W5, W7, W8, R2, R3, R4, first proposers, and the form of the conditions of an act.  Lemma Locality is taken as the definition of ready.

## What can be simpler

**1.  One lemma can replace the proofs of Lemma Termination and Lemma Attempts that Stay.**  The two proofs have the same steps: older proposals leave, wounds end, an agent comes to be free, and its class is then enabled.  I propose this text.

> Let S be a set of agents, and r a run that is correct with S stopped.  A set X of acts is *closed* if two hold.  It has each act with a voter that is a participant of an act of X.  If an agent that is not in S agreed to an attempt of an act that is not in X, in every state of a suffix of r, then no voter of that act is in S.
>
> **Lemma.**  Let X be closed, and Z a proposal in r, by p, of an act g that is not in X.
> 1. Z has finitely many attempts.
> 2. No attempt of Z is in the record of an agent that is not in S in every state of a suffix of r.
> 3. If p is not in S, then Z ends.
>
> *Proof.*  By induction on the number of the proposals that are older than Z, which are finitely many, by (c).
>
> (o) Let q be a voter of g that is not in S.  From some state on q has no proposal that is older than Z, and no attempt of one in its record.  Let such a proposal, of an act g', be at q or have an attempt there.  Then q is a voter of g and of g', so g' is not in X.  By the induction hypothesis the attempts of g' are finitely many, each leaves the record of q, and the proposal ends if it is of q.
>
> (1) By Wound an agent wounds an attempt of Z only with an older proposal or an attempt of one.  So by (o) no agent wounds an attempt of Z from some state on.  An attempt of Z that is made after that state has no wound.  So Decide of it ends Z, and no other attempt of Z is made.
>
> (2) and (3) Let m be an agent that is not in S.  Let an attempt e of Z be in the record of m in every state of a suffix, or let m be p, and let Z not end.
>
> First, let m agree to one attempt y in every state of a suffix.  The act of y is not in X, as m is a voter of it and of g.  So no voter of it is in S.  By the induction hypothesis y is not of an older proposal.  If y is of a younger one, then m wounds it, the wound arrives, and y is decided and closed, by (a) and (b), a contradiction.  So y is of Z, and it is not decided.  It arrives at each other voter.  A voter that has y in its record in every state of a suffix agrees to it, by the second case.  So each voter votes on y, each vote arrives, and y is decided and closed, a contradiction.
>
> Second, let it not be so.  By (o) and (1), m comes to be free and stays so.  Then a class of m is enabled in every state: of Vote on e, or of Attempt and Drop of Z.  So a transition of the class is taken, a contradiction.

- The set of the acts with a voter that S may hold is closed: S may hold each agent of S.  The lemma then has Lemma Termination.
- The set of the acts that S holds in r is closed, by the first property of Definition Holds in a Run.  The lemma then has Lemma Attempts that Stay.
- Corollary Liveness with Stopped Agents follows as now.

In Lean the lemma is `stays`, and the definition is `Holding`.

**2.  "Correct for" can be shorter.**  An act that is taken may not be taken in the next state, as Section 2 shows by W5.  So an act that may be taken in every state of a suffix is not taken in it.  I propose: "A run of 𝒢 over P is correct for a set of acts if it has no suffix in every state of which one act of the set may be taken."  In Lean this is `not_taken_of_may`.

**3.  Lemma Invariants, item 3, can go.**  By Safety c'_x is a local state: the value of σ is a state of a run of 𝒢, by its induction.  I propose to keep the first paragraph of the proof of (3) and (4), on the order of the transactions, and to cut the last one, on functional predicates.

**4.  Item 1 of Definition The Function σ needs no order of transactions.**  I propose: "c'_x is the local state of x without the atoms that the transactions due at x remove, and with those that they add."  The words "the same for each order" then go.

**5.  Proof of Termination, (a).**  The sentence "So μ is not in the record of y" can go, by the new R1 of the Calculus.  "An agent has a message to send to an agent at most once" stays: the proofs use that an attempt that left a record does not come back.

**6.  Theorem Sufficient Voters, item 2, needs no more hypothesis.**  It has "a first proposer whose conditions name each recipient of the implication".  Each first proposer is such.  By its definition its conditions name each other agent z, or z is a guard.  A recipient is not a voter, so it is not a guard.  I propose to cut the first sentence of item 2, and "such" in its proof.  The text before the theorem has already that each implication with a guard has a first proposer.  In Lean this is `insufficient_voters`.

**7.  In the failing round one voter may vote.**  The votes of the others are not needed.  I propose this text for the second and third paragraphs of the round.

> By Propose p adds a proposal of g.  The body of Propose has B_p, so p attempts the proposal; let e be the attempt.  The act g has no guard, so its voters are its participants.  It is not ready in c', so B_x does not hold in c'_x for a voter x, and x is not p.  The conditions on p name each other voter, so each voter has undertaken 𝒢^P, by Lemma Invariants (5).  The attempt is communicated to x, which votes no, and the vote is communicated to p.  So p takes Decide of e with the abort.  The attempt and then the abort are communicated to each other voter, and the abort to x.  Each takes Close of it.

- Then no vote is left to remove from the record of p.
- Each vote no in a quiet state has its refusal at the proposer, so no retraction stays in a record.  The words "or a retraction" of the definition of quiet then go.
- The failing round then uses neither Safety nor that the voters suffice.

## What is missing

**8.  Completeness, the round of an act with a guard.**  The proof has that "no agent has a decline".  Propose has also `¬p:refused(N, t, _, _)` in its body, and a quiet state may have refusals.  The proof shows that there is none only for an act with no guard, and its argument holds of each act.  I propose to move the paragraph "The agent p has no refusal … So p may now propose g" before the two cases, with p the proposer of either case.

**9.  Completeness, the failing round.**  Communicate requires that the receiver has undertaken 𝒢^P, by R2, and the proof does not say why each voter has.  I propose: "The conditions on p name each other voter, so each voter has undertaken 𝒢^P, by Lemma Invariants (5)."

## At aaf20a3

Items 1 to 9 are in the text of IVMAT at aaf20a3, or are answered by it, and the Lean proofs are of that text.  One suggestion is new.

10. Propositions Liveness and Completeness use W5 of the Calculus for an act with no guard: when the act is ready and is taken, a local state changes, so `σ(r)` has a transition of it.  The proofs do not say so.  In Lean it is the field `changes` of `Acts`.  The Calculus at 0ac70ad3 has a case where W5 holds and nothing changes: a negated head atom `¬x:φ(_, 3)` of a counted predicate, where the local state has `φ(a, 5)`.
