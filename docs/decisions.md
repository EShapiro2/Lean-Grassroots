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
