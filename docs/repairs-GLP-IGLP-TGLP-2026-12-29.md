# GLP, IGLP and TGLP: the sentence of each repair, and new findings

By Lean T3, 2026-12-29.  It goes with `docs/findings-GLP-IGLP-TGLP-2026-12-29.md`, whose items it names by number.  GLP #21 asked for it by mail, Date: 2026-12-29 15:05 UTC.

The papers: GLP-ICLP-2026 at 23f5421, CGLP (IGLP) at d04bfa4, Moded-Types (TGLP) at 95fb7ab.  "Lean" is a theorem in `Grassroots/GLP/` of this branch.  "By hand" is my reading.

## What I correct in my first findings

- **Item 3, Monotonicity.**  The proposition holds if "can reduce with C" means Definition (GLP Goal/Clause Reduction), "succeeds".  It fails if it means the transition Reduce.  The sentence before it, "if a goal A can be reduced now (with a writers mgu), it can always be reduced in the future", fails because Reduce has a condition of acyclicity.  Item 15 below removes the condition, and then the sentence holds too.
- **Item 9.**  I wrote that with the union the terms of σ jointly satisfy SO.  They do not.  The program `mk(f(Z?)) :- q(Z).  cp(V, V?).` and the goal `mk(X), cp(X?, W)` give `X? := f(Z?)`, and then `W? := f(Z?)`.  The terms of the assignments that are yet to be communicated jointly satisfy SO.  (Lean, `union_repeats`.)
- **Item 10.**  Definition (Goal Identity) gives each unit goal an identifier.  The configuration (G, σ) does not have the identifiers, a small gap.
- **Item 14.**  I wrote that one condition of acyclicity remains.  None is needed (item 15).

## One definition repairs items 2, 3, 9, 14 and 15

GLP and IGLP, Definition (cGLP Transition System), Reduce.  TGLP takes the same text, which repairs item 12.

> **Reduce:** there exists a unit goal A ∈ G such that C ∈ P is the first clause for which the GLP reduction of A with C, renamed apart from (G, σ), succeeds with result (B, σ̂), G′ = (G \ {A}) ∪ Bη, and σ′ = σ ∪ {Y? := Tη : Y := T ∈ σ̂, Y occurs in A}, where η is the restriction of σ̂? to the readers of the writers of the head of C.

GLP and IGLP, Definition (Substitutions and Assignments):

> A writers (readers) substitution σ is the substitution implied by a set of writer (reader) assignments to distinct writers (readers).

The invariant that the proof of SO Preservation needs, in place of "A variable occurs in at most one term σ assigns":

> Every variable occurs at most once in G and in the terms of the assignments of σ that are yet to be communicated, taken together; and no reader that was communicated occurs there.

With this, Lean has: SO Preservation (`so_preservation`), Monotonicity (`monotonicity`, `matching_monotone`), and Computation is Deduction (`computation_is_deduction`).

**15.  New.  cGLP needs no condition of acyclicity in Reduce.**

- Each reader has one occurrence and one assignment.  So a value is communicated at most once, and each goal of a run is finite.  In Lean the number of Communicates in a row is bounded, with no condition (`communicate_terminates`).
- The paper's example: `p(Y, Y?)` with `p(f(X?), X).` gives `Y? := f(Y?)`.  Then no goal has Y?.  The assignment is circular, and no goal ever is.
- One condition remains, of the outcome: (G₀ :- Gₙ)σₙ⋆ is defined if σₙ is acyclic.
- These become shorter: the paragraph "Circular terms" of GLP; "acyclic" in Proposition (maGLP Computation is Deduction); Remark (No Occurs Check) of IGLP; "for acyclic runs" in the theorems on dGLP and in "authorised acyclic runs"; the paragraph of TGLP on the cyclic mgu, where the goal is no longer a deadlock.
- An implementation with no occurs check then takes only steps that cGLP has.

## The other sentences

**Item 1.  TGLP, Definition (Well-Typed Clause), one more condition:**

> 4. On every path of H′, and of every A′, that ends at a functor or a constant, mode inversions occur at most once, counted from the root.

Lean has with it `typing_preservation` and `value_soundness`.  `value_soundness` is of the value of each writer of the initial goal, with the values of the readers in it.  The values of the writers in it are not proved.  With exact types the condition is not needed.

**Item 3.  Monotonicity, in the reading that holds before and after item 15:**

> In any proper cGLP run, if the GLP reduction of the unit goal A with clause C succeeds at step i, then either an instance of A has been reduced by step j > i, or the GLP reduction of an instance of A with C succeeds at step j.

With item 15 this follows: an instance of A can then be reduced at step j, with C or with an earlier clause.

**Item 4.  IGLP, Lemma (Disjoint Substitution Commutativity):**

> Then σ̂₁ and σ̂₂ assign disjoint sets of variables.

Lemma (Reduction Set Determines Outcome) then needs "the same outcome up to a renaming of variables", and another proof.  My proposal, by hand: in each run the outcome, under /?, is the mgu of the same set of equations A/? = H/?, one for each reduction, with A the goal as it was spawned.  No other proof of IGLP uses either lemma.  So the simpler repair is to delete the two.

**Item 5.  IGLP, Reduce of dGLP and of madGLP:**

> Q′ = (Q_r · B · R)μ, S′ = (S \ {(G, W) : G ∈ R})μ, F′ = Fμ, where μ applies the assignments that the Reduce adds to σ, and those of the writers of the head, until no reader that they assign occurs.  By SO this ends.

Lean, `rounds_comms`: it ends for each run, also if the assignments are circular.

**Item 6.  IGLP, Definition (Reduction Suspension and Failure):**

> … such that for some readers substitution θ on W, the terms Aθ and H have a writer mgu.

**Item 7.  IGLP, madGLP Input, and the Serializer, Writer and Reader cases of Send:**

> S′ = (S \ {(G, W) : G ∈ R})σ̂?, F′ = Fσ̂?.

**Item 8.  GLP, Input, one more sentence, and Definition (Names No Agent, Uses Cold Calls):**

> If X is the writer of the tail of the person's input stream, T is [M | X′?], with X′ a fresh writer.

> It uses cold calls if for every finite run of the maGLP protocol over M, every agent p, and every agent q with which p has had no interaction in the run, the run extends by Input p, Reduce p and Communicate p to p transactions to one in which Cold-call p to q is enabled.

I checked by hand the two proofs that a protocol is grassroots, of maGLP and of madGLP, with this condition.  They hold.  That the social graph satisfies it is not checked.

**Item 11.  IGLP, dGLP:**

> A dGLP configuration is (Q, S, F, σ), with σ a readers substitution to which each Reduce adds the assignments that the Reduce of cGLP adds.  No transition depends on σ.  τ(Q, S, F, σ) = (Q ∪ {A : (A, W) ∈ S} ∪ F, σ).

With items 5, 6 and 11 Lean has the image: each run of dGLP, circular or not, is a run of cGLP (`dglp_image`).  Of liveness Lean has two parts.  A goal at the head of the queue has a transition (`dglp_progress`).  No suspended or failed goal can be reduced in cGLP (`dglp_waiting`).  That each goal of the queue comes to its head I checked by hand.

## New: maGLP

**16.  Input cannot answer some questions.**

- Definition (Multiagent GLP), Input p, requires "X? occurs in G_p".
- The case: q sends p a question with a writer V, and keeps V?.  The program of p puts the question before the person.  V? occurs in G_q, so the person cannot answer.
- Input of madGLP does not have this condition, so it takes a step that maGLP does not have.  Proposition (Input Implementation), "followed by the Communicate p to p of its assignment", fails there too.
- The repair: delete "X? occurs in G_p" from Input.  The assignment then goes by Communicate p to q.  (By hand.)

**17.  Two cold calls of p to q may arrive in the other order.**

- In maGLP p writes msg(q, a) and then msg(q, b) on its stream.  Cold-call takes the first message of the stream.  So q gets a before b.
- In madGLP both messages are in M_p, and either Send may be first.  IGLP has "in an arbitrary order determined by message arrival".
- So a correct run of madGLP has no image in maGLP.
- The repair is in maGLP: Cold-call is two transitions.  In the first the network takes the message from the stream of p.  In the second the network adds a message that it holds, any of them, to the stream of q.  (By hand.)

**18.  Cold-call and Input are not defined on configurations.**

- "has a new message", "advancing", "adding to the network input stream" and "a message on the person's output stream" have no definition.  The streams are in no goal once `agent` is reduced.
- Cold-call has p ≠ q.  So a message of p to itself blocks the stream of p for ever.  In madGLP it is delivered.
- The repair: the person of each agent and the network are unit goals that hold their ends of the channels.  Input is then a Reduce of the goal of the person, and Cold-call a Reduce of the goal of the network.  The clause is any clause that has SO.
- This also gives items 16 and 17.  The lifted system is then the union of the resolvents, and needs no construction.
- Lean has this maGLP, with SO Preservation and Computation is Deduction (`maglp_so_preservation`, `maglp_deduction`).

**19.  The outcome of a maGLP run loses values.**

- The outcome is "the tuple of per-agent outcomes", by σ_p.  Communicate p to q removes its assignment from σ_p.
- So a writer of p whose value was communicated has no value in the outcome of p.
- The repair: the outcome is by the assignments that the transactions of the run added, all of them.  Definition of "acyclic" for maGLP has this set already.  (By hand.)

**20.  The proof of maGLP SO Preservation is of one agent, and its invariant is of all.**

- The proof has "no variable of T occurs in G_q; this holds as in the cGLP case".  The term T is from σ_p, so this needs that a variable occurs once in the goals and assignments of all agents together.
- The repair, the statement that Lean proves: "Throughout a proper run, every variable occurs at most once in the resolvents and the assignments of all agents, taken together."

## New: madGLP

**21.  The mapping π fails in three cases, so the theorem that madGLP implements maGLP is not proved.**

(a) *The value is a reader.*
- The program `copy(X, X?).` and the goal `copy(In?, Out)` at p, with In the person's and Out? at q.  Reduce assigns Out the value In?.
- In maGLP Communicate p to q is then enabled.  In madGLP `global_send` waits until In? is known.
- If the person writes nothing, the madGLP run ends, and it is correct.  Its image has a class that is enabled for ever, so the image is not live.
- The repair: when a writer takes a reader as its value, the image communicates at once.  The far reader of the link then corresponds to that reader.

(b) *A value that passes through a third agent.*
- Bob sends X to Charlie and X? to Alice.  In maGLP the assignment is in the σ of Charlie until Alice has it.
- By Definition (Reconstructed Readers Substitution) the link from Charlie closes when Bob has the value.  The assignment then leaves the σ of Charlie.  No transaction of maGLP does this.
- The repair: "σ_p has X? := T for each writer X of maGLP that a Reduce or an Input of p assigned, until T is applied at the agent that holds X?."

(c) *A cold call.*
- The Reduce of `send_to_net` takes the message from the stream of p, and it is then in M_p.  π drops M_p, "except as they contribute to σ".  So the message is in no part of the image until its Send.
- `send_to_net` is itself a goal that maGLP does not have.
- The repair is item 18: the message is then with the network.

All three are by hand.  I did not write madGLP in Lean.

**22.  IGLP, Definition (Proper Run)** has "a variable that occurs in G_{i+1}".  GLP has "a variable of (G_{i+1}, σ_{i+1})".  With the text of IGLP a clause may take a variable that is only in σ.  The repair: the text of GLP.

**23.  IGLP, small.**

- Definition (madGLP Local State) has "a tuple s_p = (R_p, W_p, U_p, M_p)", and then lists e_p, E_p and B_p too.
- After Definition (madGLP Transition System) the serializer entry is (N_p, *).  Definition (Index-0 Serializer) has (N_p, D_p).
- Remark (Cold-Call via Serializer) assigns N_q := [T | N′_q], a writer.  Definition (madGLP Send Transaction) has [T | N′_q?], which is right.
- Trace 1, Stage 1b, the state of maGLP: the assignment is at both agents, and Xs1 occurs both in it and in the resolvent of p.  By the definitions Communicate has removed it from p, and q has no assignment.

**24.  IGLP, Code Format: the names of an agent run out.**

- An index is a clen, "an unsigned integer below 2^30".  The indices are from one counter, and none is used again.
- So an agent can make 2^30 − 1 names, about 10^9, in its life.  The paper does not say what happens then.
- The repair: an encoding of the index with no such bound.  GLP #21 has the same fault of the incarnation as a time.

## What waits for a repair

Only the part of Soundness with subtyping that item 1 names.  The Lean text of the rest is on the repaired definitions.  If Udi approves other sentences, I bring the Lean text to them.
