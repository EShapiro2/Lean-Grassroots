# GLP, IGLP and TGLP: gaps, inconsistencies, and what can be simpler

By Lean T3, 2026-12-29.  Read: GLP (GLP-ICLP-2026) at 23f5421, TGLP (Moded-Types) at 95fb7ab, IGLP (CGLP) at f0baae5 and 9d74fe6.  I read the core sections and the proofs, and not the introductions, the related work and most appendices of IGLP.

Each item says how it is known.  "Lean" is a theorem in `Grassroots/GLP/` of Lean-Grassroots at a8ccbf8, on the branch `claude/project-thread-d0aytd`.  "Run" is a run of GLP at 273b80b.  "By hand" is my reading.

What holds, in Lean: SO Preservation with one repair (item 2), and Soundness of Well-Typing with exact types.

## What is false as written

**1.  TGLP, Corollary (Extension to Subtyping): a well-typed program may give an output of the wrong type.  The type checker has the same fault.**

- The types: `Zero ::= zero.  Nat ::= zero ; five.  R ::= r(Nat?).  Q ::= r(Zero?).`
- The program: `procedure p(R).  p(r(five)).`  `procedure c(R?, Q).  c(X, X?).`  `procedure main(Q).  main(Y?) :- p(X), c(X?, Y).`
- R is a subtype of Q, since Zero is a subtype of Nat.  So each clause is well-typed with subtyping.
- The goal `main(Z)` gives `Z = r(five)`, and `five` is not in Zero.
- The type checker accepts the program, and it outputs `r(five)`.  It refuses the clause `main(r(five)).`  (Lean, `subtyping_unsound`; Run.)
- The cause: `p` writes `five` where the type has an input.  Subtyping reverses at that place, so it guards values that come in, and not a value that `p` wrote there.
- The repair is a sentence that the paper has and does not require: "mode inversions occur at most once per path".  Require it in Definition (Well-Typed Clause) of each path of the head, and of each unit goal of the body, that ends at a functor or a constant.
- The body needs it too: `main(Y?) :- c(r(five), Y).` has the same fault (Run).
- With the repair, each goal of a run is well-typed, and the value of each writer of the initial goal conforms to its type (Lean, `typing_preservation`, `value_soundness`).  Lean does not have the values of writers inside that value.

**2.  GLP, Proposition (SO Preservation): the clause is renamed apart from too little.**

- The reduction has "the GLP renaming of C apart from A".  A is one unit goal.
- The case: the clause `p :- s(X, X?).` and the goal `p, r(Z), t(Z?)`.  Rename X to Z.  This is apart from `p`.  The next goal is `s(Z, Z?), r(Z), t(Z?)`, with Z twice.
- "Proper" does not exclude it: Z is a variable of the configuration before.  The proof has "renamed apart from G".
- The repair: rename the clause apart from the configuration.  Then the proposition holds, and only SO of the clauses is needed.  (Lean, `so_preservation_fails_apart_from_goal`, `so_preservation`.)

**3.  GLP, Proposition (Monotonicity), and the same in TGLP.**

- The text has: "if a goal A can be reduced now (with a writers mgu), it can always be reduced in the future".
- The paper's own example of circular terms is against it: `p(Y, Z?), q(Z, Y?)` with `p(f(X?), X)` and `q(g(X?), X)`.  At first `q` can be reduced.  After `p` is reduced, `q` can never be reduced, since each such reduction is cyclic.
- A second case: with `p(a).  p(X).` the goal `p(Y?)` reduces with the second clause.  Its instance `p(a)` reduces with the first.  So "can still reduce with C" fails too.
- What holds: an instance of A still matches the head of C.  It then reduces with C or with an earlier clause, or the reduction is cyclic.  (Lean, `monotonicity_fails`, `first_clause_changes`, `matching_monotone`.)

**4.  IGLP, Lemma (Disjoint Substitution Commutativity).**

- The proof ends with "Substitutions with disjoint domains commute."  They do not.
- The case: the goal `p(X), r(X?)` with `p(f(Y)) :- q(Y?).` and `r(f(a)).`  The two reductions assign `X := f(Y)` and `Y := a`.  One order gives `X := f(a)`, the other `X := f(Y)`.  (Lean, `composition_not_commutative`.)
- Lemma (Reduction Set Determines Outcome) rests on it.  Its proof also has "the same writer mgu regardless of which reader substitutions have been applied".  The goal `s(Y, X?)` with `s(W?, W).` assigns W := X? before X? is replaced, and W := a after.
- The repair is in item 9: with union in place of composition the first lemma is trivial.  The second needs another proof, up to the values of the readers and a renaming of the clauses.

**5.  IGLP, dGLP Reduce loses a value.**

- The formula is Q′ = (Q_r · B · R)σ̂σ̂?, each applied once.
- The case: the goal `p(Y, Y?)` with `p(a, W) :- q(W?).` and `q(a).`  Here Y := a and W := Y?.  The body becomes `q(Y?)`.  Nothing holds Y any more, so the goal waits for ever.  cGLP succeeds.
- So the theorem that dGLP implements cGLP fails as defined.
- The repair: apply (σ̂?)⋆, as GLP has it.  The Reduce of madGLP has the same formula.
- The implementation is right: a run of such a program has the value.  (Lean, `dglp_loses_value`, of the formula; Run.)

**6.  IGLP, Definition (Reduction Suspension and Failure): "for some ground substitution θ".**

- The case: the head `p(value(S?))` and the goal `p(X?)`.  No ground term for X? matches, since a reader in the head matches only a writer.  So by the definition the reduction fails, where it must suspend.  The term `value(V)`, with V a writer, matches.  (Lean, `ground_suspension_fails`.)
- The repair: "for some readers substitution θ".

**7.  IGLP, madGLP Input and Send: a suspended goal loses a value.**

- Both have S′ = S \ {(G, W) : G ∈ R}.  Reduce has the same with σ̂? applied.
- The case: a goal is suspended on Y? and also holds X?.  An Input or a Send assigns X.  The goal is not in R, so it keeps X?, and the value is gone.
- The repair: apply σ̂? to S′ and to F′ in both.  (By hand.)

## Gaps

**8.  GLP, "uses cold calls": the social graph does not satisfy the definition.**

- The definition is of "every local state s of an agent p reachable in a run".  Input writes any term on the person's stream.
- So the person may write `[]`.  The stream has then ended, and no cold call can follow.  The same holds of a term that is not a list.
- Input also needs that X? occurs in the goals of p, and it may still be in an assignment that waits.
- So the theorem that maGLP is grassroots holds, and the social graph is not shown to be a case of it.  IGLP has its theorem on the same condition.
- The repair has two parts.  Input on the stream writes a message and a new tail.  The condition has "some Reduce p and Communicate p, then an Input p, then more of them".
- The program differs also: `connect_step(friend, …)` in `programs/social/graph/core/agent.glp` sends nothing to a friend, and the definition has "every agent q".  The proof needs only the agents q that p has not met.  (By hand.)

**9.  GLP, σ ∘ τ: the result is not a readers substitution by the paper's definition.**

- After `X? := f(Y?)` and then `Y? := g(Z?)`, the composition has Z? in two terms.  The definition has "jointly satisfy SO", and the proof of SO Preservation has "A variable occurs in at most one term σ assigns".  (Lean, `composition_repeats`.)
- The repair: σ′ = σ ∪ τ, and "the assigned readers are distinct, and the terms jointly satisfy SO".  Each value then comes by Communicate.  Lean proves SO Preservation with the union.

**10.  GLP, two equal goals.**

- The equivalence of transitions is of goals "by identity", and a configuration has no identities.  With two equal goals `p, p`, the two reductions are one pair of configurations.
- A reduction such as that of `p` with `p :- p.` does not change the configuration.
- The repair: a configuration has its goals with identifiers.  (By hand.)

**11.  IGLP, the mapping τ of dGLP is not a function of a configuration.**

- Definition (Implementation) has a function τ : C′ → C.  The mapping of dGLP is defined on a computation, since a dGLP configuration has no σ.
- The repair: the configuration of dGLP has σ as a fourth part, which no transition reads.  (By hand.)

**12.  TGLP has another Reduce.**

- It has G′ = (G \ {A} ∪ B)σ̂ and σ′ = σ ∘ σ̂?.  GLP and IGLP have B(σ̂?)⋆ and only the readers of A in σ′.
- The repair: point to the definition of GLP.  (By hand.)

## What can be simpler

**13.  TGLP: one rule for heads and bodies.**

- Let Γ give each writer its type.  The type of X? is the dual.
- A unit goal of a body is typed by the declaration of its procedure.  A head is typed in the same way by the dual of the declaration.
- This one judgement takes the place of the moded head, the complement of its variables, the pending variables, and conditions 3(a) and 3(b).
- The invariant of a run is one line: each goal is typed, and in each assignment X? := T the term T has the type of X?.
- The case analysis "Transfer" is then not needed.  The proof of term matching is one induction, in which goal and head have the same case.
- Exact types and subtyping have one proof.  Exact types need no condition on inversions.  (Lean, `HasT`, `typing_preservation`, `soundness`.)

**14.  GLP: Reduce needs no fixed point.**

- Apply the values of the head's writers once, to the body and to the values of the goal's writers.  Add the latter to σ.  Communicate does the rest.
- One condition remains, that σ′ is acyclic, in place of two.
- The proof of SO Preservation is then a count of the occurrences of a variable.
- Lean has this Reduce.  It has no proof that the outcomes are the same as with the paper's Reduce.

## Small

- TGLP, `sections/glp.tex`: "The first two clauses swap inputs in recursive calls".  Of the two clauses of merge there, only the first swaps.  GLP has this sentence corrected.
