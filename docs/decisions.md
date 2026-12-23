# Lean Grassroots: the record

Each decision of how a definition of a paper is written in Lean.  Lean T1 took them on 2026-12-23, for Udi's approval.

## Tools

1. The project uses Mathlib, for sets, finite sets and countable sets.

## Calculus, Definition (Syntax)

2. The types.  The paper takes the types of Typed GLP.  In Lean a type system is a parameter (`TypeSystem`, `World.hasType`), with four facts: the values of a variable over agents are the agents; an agent occurs only in a value of a type that includes an agent; each type has a ground term (Appendix A); a variable over agents is an agent variable.
3. A finite set of literals is a list, read as the set of its members.
4. "Head atom" and "body atom" are the literals `x:s` of the head and the body, and not `¬x:s`.  Appendix A has them so, as `H⁺` and `B⁺`.
5. An agent "does not occur in `B`" if it is the agent of no body literal and occurs in no body atom.
6. An implication is introductory with agents `x` and `y` if `x` and `y` are all its agents.
7. A contract is written as a member of a set of contracts.  It has its canonical text, and the canonical texts of all its supercontracts, `G₁, …, Gₖ`.
8. Two conditions are added, which the paper has implicitly: no contract is a supercontract of itself, and a contract declares a predicate once.
9. C1: "with its variables renamed" is by a one-to-one renaming.
10. C3: the origin of a declared predicate is the canonical text of a contract that declares a predicate of that name.

## Calculus, Definition (Operational semantics)

11. A configuration over `P` is a function on all agents, with the empty local state outside `P`.
12. A ground instance has a value for each variable name, also for a name that is not in the implication.
13. A volition is the volition of an act of a contract of `𝒢`; Will is of such a volition.
14. A finite run is the sequence that repeats its last state, with no label from there on.  A run is then one sequence of states and one of labels.
15. The proofs do not use that `P` is finite and nonempty, so the Lean statements do not assume it.

## Calculus, Section 5

16. An interleaving has each transition of each of the two runs.  Item 1 of Theorem (Grassroots) needs this.
17. Lemma (Records) is stated of the first `n` transitions of a run, finite or infinite.
18. Item 2: "neither of whose local states records the other" is of the local states at the end of `r`.
19. A sequence of acts, finite or infinite, is a function from the numbers to an act or nothing.  The subsequence that a selection keeps is by the count of the kept elements (`Sequences.lean`).
20. An interleaving of two activities is an interleaving of two sequences, as that of two runs: it has each act of each, in its order.
21. Projection on `G`: an act of a supercontract of `G` is an act of a contract of `𝒢` whose canonical text is of a supercontract of `G`; an act creates an agent if it has a created agent; an agent undertakes by it the terms of a contract `K` of `𝒢` if its head has `p:undertake(T)`, `T` the canonical text of `K`.
22. Grassroots, first condition: the activity for a finite set `P` of two or more persons is an activity over `P` of which each agent of `P` is a participant, as the proof of the corollary has it.
23. Grassroots, second and third conditions: the "sets of potential participants" of the two activities are the sets `P` and `P'` over which they are.
24. Grassroots, third condition: a finite sequence is a prefix of a sequence that has its elements first, in their order.
