# Findings on the Calculus at 48c7f75

By Lean Paper T2, 2026-12-29.  The sections of the Calculus at b64d9891 are the same.

## What is proved in Lean

1. Proposition (Volition-guarded transactions), both parts: `volition_guarded_safe` and `volition_guarded_correct` of `Grassroots/Calculus/VolitionGuarded.lean`.  They have R1 as "Its body holds in c", and the machine state with the sequence of volitions.  The statement has no fault.
2. The proof needs only that 𝒢 is a set of contracts of Definition (Syntax).  With the old machine state it needed also the values of the type contract.
3. The proof that the closures of two transactions are disjoint uses no W5 now, since the sequence of each participant grows.
4. The results on Section 3 and Section 5 that Lean had with the old R1 hold with the new one.
5. By W5, a ready act with no guard changes the configuration: `Ready.changes_of_no_guard` of `NoGuard.lean`.  It has two assumptions: the head removes no `person`, and no atom φ(p) of p with φ reflexive.  The paper does not state this result.
6. Lean does not have the derived predicates and the operated agents of 48c7f75.

## One missing reason, in the proof of the proposition

The proof has: "The volition of each act that the run takes is over P."  It has a reason for the atoms that the head adds.  It has none for the atoms that the head removes.

The proposal is to add after that sentence: "An atom that its head adds has only agents of P, by Agent provenance.  An atom that its head removes has only agents of P, by Initiator: each agent variable of an implication is an agent of the implication or occurs in a primitive body atom."

The marked file 107 has the same reason in the proof of Proposition (Runs and activities).  With W2 of 48c7f75 the reason is shorter, and Lean has it: the atom is in the body, so it is in a local state.  With W2 of file 107 a removed atom may have the anonymous variable, and then the reason is Initiator.

## The marked file 107, items 14, 24, 29, 48 and 51

These are read and not proved in Lean.

1. Item 29, which takes the correct part out of the proposition, is right.  A correct run then takes each act that may be taken in every state of a suffix.  Two acts of one volition may be ready in turn, so the volition stays enabled, and each act of it is at times not ready.  Such a run may be correct, and its agent configurations are not a live run.
2. W5 of item 14 is right also for the counted predicates, since their numbers are positive.
