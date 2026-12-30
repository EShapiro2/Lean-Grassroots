# Lean Grassroots: the record

Each decision of how a definition of a paper is written in Lean.  Lean T1 took 1 to 24 and Lean T2 took 25 to 113, on 2026-12-23, for Udi's approval.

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

## Digital Realisation, Section 3

25. Section 3 is first written of any set of contracts `𝒢'`, with `𝒢'` and Digital Proxy as `𝒢^D`, and with the identity on the terms.  The theorem of the paper is that of `𝒢'` the set of the contracts Digital `G`, with the map `μ` (39 to 43).
26. What Section 3 assumes (`Sphere.Valid`): `𝒢` is as in Definition (Operational semantics); Identity is a contract of `𝒢` and declares `person`; the canonical text of Digital Proxy is of no contract of `𝒢`; no proxy agent is a person; `P` has no proxy agent; `h` is one-to-one from the persons of `P` to `D`.  The proofs do not use that `D` is countably infinite, nor that `P` is finite and nonempty.
27. `proxy` and `proxy_of` are the pairs of the canonical text of Digital Proxy and a name, by S3.  The variables `x` and `m` of Appoint are of the type of agents.
28. A configuration over `P^h` is a function on all agents, as in 11.  The reading of a configuration has the empty local state outside `P`.
29. Definition (Digital acts) is of any act.  The reading of an act is its head and its body, as sets of literals, without the literals of `proxy` and `proxy_of` and with `p` in place of `h(p)` for each `p` that it appoints; its participants and its guards, with `p` in place of `h(p)`; and, as the agents that it creates, the agents of `P` that the act creates.
30. D2 is R1 to R4 of a head, a body, participants, guards and created agents (`ReadyOf`), with the contracts and the declarations of `𝒢^D`.  An act of the Calculus is ready if and only if they hold of its own (`ready_iff`).
31. "Let the participants of `g` be agents of `P` and the agents `h(p)` of the persons `p` that it appoints" is a condition of ready (`DReady.parts`).
32. The Appoint of `p` is an act with Digital Proxy, the implication of Appoint in `𝒢^D`, `p` for `x`, `h(p)` for `m`, and a well-typed value for each other name, as in 12.
33. The act that corresponds to the Appoint of `p` is the implied undertaking of Identity with the values of that Appoint.  The act that corresponds to an act of Digital `G` is that act, by 25.
34. `μ` carries the volition of the Appoint of a person `p` of `P` to the volition of the implied undertaking of Identity with `p` for `x`, and each other volition to itself, by 25.
35. Will in a run of `𝒢^D` over `P^h` is of the volition of an act of `𝒢^D` over `P^h`, of a person among its participants.
36. A run of `𝒢^D` over `P^h` is a sequence of states and one of labels, as in 14, and is correct as a run of the Calculus is.
37. The signers of an act are defined.  The transaction of an act, with its signatures, and the keys are not in Lean.
38. A canonical text, as a term of the type contract, is a constant of a kind of its own (`Const.text`), and any other string is `Const.str`.  So a map of the canonical texts changes the terms of the type contract and no other string.
39. Digital `G` is `G` with the `T` that `μ` carries to `T′` for each canonical text `T′`: in its own canonical text, in its supercontracts, in its predicates, in the terms of its implications, and in the origins (`digitalOf`).
40. `μ` is a one-to-one map of the strings onto the strings.  The paper has `μ` of the canonical texts of the contracts Digital `G`.
41. The origin of an implication names a contract.  A one-to-one map `ν` of the strings onto the strings carries the name of Digital `G` to the name of `G`.
42. The world of `𝒢^D` (`digitalWorld`): a term `t` is a well-typed value of a type in it if `μ(t)` is one in the world of `𝒢`, and a computable atom `s` is true of an agent in it if `μ(s)` is in the world of `𝒢`.  So the values of the type contract in it are the canonical texts of the contracts Digital `G`.
43. What Section 3 assumes of `𝒢` (`Sphere.ValidOf`) is 26, with the Identity of `𝒢^D` being Digital Identity, and with the canonical text of Digital Proxy that of no contract Digital `G`.  The contracts Digital `G` are then a set of contracts as `𝒢` is (`Setting.pull`), which the paper does not state.

## Calculus, Sections 2.1 and 3.3

44. A phrase is a list of words and places.  A name is a variable, by Section 3.3.  A fact has the name of an agent in its first place and a name in each other place.  In a condition, `any` is in place of a name of a place other than the first.
45. A parametric act has the type of each of its names, which the names line of its contract declares.
46. The origin of an act of a full text is the name of a contract and the act as that contract has it, without the name of the act.  The origin of an implication is a name of a contract and an implication (Section 3.1), and "the name of a parametric act is a notational convenience".  With the name of the act in the origin, `ε(λ(T))` does not have it.
47. The vocabulary with its atoms is `Lexicon`.  The places of a phrase are numbered, and place 0 is of the agent.  It has the phrases of the vocabulary of `T`, the phrases of the contracts that `T` is a subcontract of, and `x has undertaken c`.  "With the places of the phrase as its variables": each place other than the first occurs in an argument of the atom.  "No two of these atoms have a common instance" is of terms in the places, with one term in the first place of both.
48. `λ` is written of the full text of `T` (`Lexicon.lam`), with the canonical text of `T` given.  The plain text, the writings and the canonical text as the first writing are not in Lean.  The full text has the name of the contract.  `ε(G)` is with the vocabulary.
49. "`G` that declares the predicates of the vocabulary and no other": the list of the declarations of `G` is that of the vocabulary.  The equalities of Proposition (A contract and its implications) are of lists as they are written.  The Lean statements do not assume that `G` is well-formed.

## Calculus, further statements of Sections 3 and 5

50. Observation (Persons): "each implication of a contract of `𝒢`" is each implication of the contract in `𝒢`.  Argument 0 of an atom in the local state of `p` is `p`.  The Lean statement does not assume that `ψ` is primitive.
51. Proposition (No privileged agent): the computable predicates are invariant if an atom of a computable predicate of `𝒢` is true of `p` exactly if the atom under `σ` is true of `σ(p)`.  The Lean statement assumes also that a term is a well-typed value of a type exactly if the term under `σ` is; the proof has "then `σ ∘ g` is a ground instance of it".  It is in two parts: `σ` carries each run of `𝒢` over `P` to a run over `σ(P)`, and each run over `σ(P)` is of a run over `P`.
52. Observation (Participants are persons): "no implication of a contract of `𝒢` creates an agent" is of the implications that the contracts of `𝒢` have.
53. Proposition (Runs and activities): the sequence `s` has no element after its end.  Each act of `s` is an act of its contract in `𝒢`, with its participants in `P`.  The condition on the acts with no guard: if two acts have one volition and no guard, the ground instance of the one, taken with the contract of the other, is an act.  The Lean statement assumes also that the canonical texts of the contracts of `𝒢` are the values of the type contract (`Setting`).
54. The proof of Proposition (Runs and activities) in Lean departs from the paper's in two steps.  R3: each agent with an atom in its local state has undertaken a contract, so an agent that the act creates has the empty local state, by the part at `G`; Observation (First act) is not used.  "Its volition is over `P`": each guard of the act has a Will of the volition in `r_G`, so the volition is over `P`; Lemma (Records) is not used, and an act with no guard needs no Will.
55. Proposition (Wards): Guardians is a contract `G` of `𝒢` that has the implications Ward acquaint and Wards acquaint as the paper writes them, and `G` or a supercontract of `G` has Acquaint as the paper writes it.  `knows` and `has_guardian` are two predicates, and each variable of the three implications is of the type of agents.  The runs are of `𝒢`, which has `G`; "runs of Guardians" is the case of Guardians with its supercontracts.  The Lean statement is of the two runs of the two activities.
56. "A ward with a guardian that is a person at the end of its activity" (`WardAtEnd`): the agent is not a person, and in a state of its run after the last act of the activity its local state has `has_guardian(g)`, with `g` a person.  In the proof the guardians undertake `G` and its supercontracts before the act, as the persons do in the proof of item 2.

## VMAT, Section 2

57. The agents `Π` are a type, and the machine states are a type whose `default` is the initial state `s₀`.  A set `S` of machine states, as `S(P)` of a protocol, is a set of that type.  A member of `S^Q` is a function on all agents that has a state of `S` at each agent of `Q` and `s₀` at each other agent (`ConfigOver`).  So a configuration over `P` is one over `P ∪ P′`, and the agent state of an agent outside `P` is `(∅, s₀)`.
58. A machine transaction has its participants, which are finitely many and at least one, by "we assume `P` to be nonempty and finite".  An equivalence is a relation on all machine transactions that holds only of those of `M`; a class is the set of the transactions equivalent to one (`cls`), and a volitional state is a set of such sets.
59. A sequence of states, finite or infinite, is a function from `ℕ` to `Option` with no state after its end, and with a first state.  A suffix of a run begins at a state of the run.  The liveness classes are countably many: the set of the classes of the transitions `t` with `t ∼ t` is countable.
60. The states of a transition system are a set of a type, which has the initial state and the states of each transition.
61. The `P`-closure of a machine transaction is over the machine states `S` given: its transitions are pairs of members of `S^P`.
62. Definition (Volitional Multiagent Transition System): `R` is a set of volition-guarded transactions and a set of if-then-else transactions (`VSpec`).  The equivalence `∼` is of a set `M` of machine transactions that has `T_R`, as Section 3.3 has it of `T_R` for `R(P)`.  The transactions of `R` are over `S`, and `s₀` is in `S`.  In (d), the class of an else-branch is that of its then-branch.  A transition of `T_V` is a pair of agent configurations.
63. Lemma (Enabled Classes): "the liveness class of the transitions whose inducing machine transaction is in `[t]` is enabled in `c`" is that `c` is the source of a transition with an inducing machine transaction in `[t]` (`enabled_classes`); `enabled_classes_sys` has it of the class of a transition of the system.

## VMAT, Section 3

64. A protocol has a transition system and a set of agent states for each set of agents; the statements are of the finite, nonempty sets.  Each system is a multiagent transition system, so its initial configuration has the initial agent state at each agent, and the initial configurations agree.  The agent states are a type whose `default` is the initial agent state.
65. Definition (Interleaving): the run `r` has a state at `i_k`, and `r′` at `j_k`, for each `e_k`.  "If `r` is finite of length `n` then `i_k = n` for some `k`, and if `r` is infinite then for every `m` there is a `k` with `i_k = m`": for each state `c_m` of `r` there is a `k` with `i_k = m`.
66. A prefix of a run is a finite sequence that the run begins with (`SeqPrefix`).  `P` and `P′` coalesce in a run if they are instances in a prefix `u` of a prefix `u′` of the run, and each agent of `P` and each agent of `P′` are in one component of the interaction graph of `u′`.  Proposition (Coalescence) assumes that `Q` is finite.
67. `R(P)` has the transactions of `R` that are over `Q` and `S(P′)` for a set `P′` with `Q ⊆ P′ ⊆ P`.  The equivalence restricted to `R(P)` holds of two transactions of `R(P)` (`relOn`).
68. The Proposition on oblivious transactions-based protocols: "no equivalence class whose transactions have participants spanning both `P` and `P′` is ever enabled in any interleaving": for a transaction `t` of `R(P ∪ P′)` with a participant in `P` and one in `P′`, no configuration of the interleaving is the source of a transition of the closure of a transaction of `R(P ∪ P′)` equivalent to `t`.  The two arguments of its proof, Safety and Liveness, are proved of any three transition systems (`interleaving_safe`, `interleaving_live`).
69. Definition (Volitional Transactions-Based Protocol): `R(P)` has the volition-guarded transactions of `R` whose machine transaction is over `Q` and `S(P′)`, and the if-then-else transactions of `p` with `p ∈ P′` and their three states in `S(P′)`, for a set `P′ ⊆ P`.  The protocol assumes, for each `P`, what Definition (Volitional Multiagent Transition System) assumes of `R(P)`, `S(P)` and `∼` over `P` (`VPSpec`).  `R` is contained if each of its volition-guarded transactions with participants in `P` and source in `S(P)`, and each of its if-then-else transactions of an agent of `P` with source in `S(P)`, is in `R(P)`.
70. The Proposition on oblivious volitional protocols: for a transaction `t` of `T_{R(P ∪ P′)}` with a participant in `P` and one in `P′`, the class `[t]` is enabled, by Definition (Enabled), in no configuration of the interleaving.  In the proof, the agents of `P′` hold no class of a transaction with its participants in `P`, since an agent holds only classes in which it participates.
71. Corollary (Guarded Obliviousness): "two or more participants" is two participants that differ.
72. "In whose last configuration some agent of `P` and some agent of `P′` have not left": the prefix has a last configuration, with an agent of `P` and an agent of `P′` that have not left in it.  The first interaction is transition `n` of the run, and "induced by `(t, Q′)`" is that the transition is the volitional machine transaction of a volition-guarded transaction of `R(P ∪ P′)`.

## Calculus, Proposition (Volition-guarded transactions)

73. The machine states are the local states, and the initial machine state `s₀` is the empty local state.  "A configuration `d` over `A`" has a local state of the signature of `𝒢` at each agent of `A` and the empty local state at each other agent.  "The acts of the contracts of `𝒢`" are the acts of `𝒢` (`IsAct`).  `R` has no if-then-else transaction.
74. `S(P)`: the local states of the signature of `𝒢` in which each agent that an atom records is in `P` (`Records`, of Lemma (Records)).
75. `∼` holds of two transactions that two acts with one volition induce.  The class of a volition is the set of the transactions that the acts with it induce (`clsOfVol`).  A class is over `P` if it has a transaction of `R(P)`, by decision 69: participants in a set `P′ ⊆ P` and local states in `S(P′)`; this is the paper's "participants in `P` and local states in `S(P)`", since `S` is monotonic.
76. "With consecutive equal ones taken once" (`once`): element `k` is the agent configuration of the first state of block `k`, a block being a longest interval of states with one agent configuration; the sequence ends if the last block does not end.  A run of `𝒢` in Lean has a state at each index, the last state repeated after its end, and these states add nothing.
77. The Lean statement assumes, as decision 53 does, that the canonical texts of the contracts of `𝒢` are the values of the type contract (`Setting`).  It is in two parts: the agent configurations of a run are a run of `𝓕(P)` and safe; those of a correct run are a run and correct.

## VMAT, Section 4

78. The agents are countably many (`Countable Ag`), by "We assume a countably infinite set of agents `Π`"; the classes of each platform are then countably many.
79. The equivalence of a platform is the least equivalence, on the machine transactions of the platform, that identifies the transactions of one name (`labelRel`).  For the social graph a name is befriend or unfriend with a pair.
80. Grassroots Social Graph.  The local state of an agent is a set of agents, and `S(P)` is the sets of agents of `P`, by "`S(P) := 2^P`"; "a finite set `c_p ⊆ P`" is the case of a finite `P`.  Befriend and Unfriend are of two agents `p ≠ q`, by "both actions are specified as binary transactions".  "Guarded by `p` or `q`": the unfriend transaction with the guard `p`, and the one with the guard `q`.
81. Lemma (Mutuality) is proved of each two agents.  The note after it is `SG.graph_step`: a transition has the machine states unchanged, or adds the edge of two agents that are not friends, or removes the edge of two friends.  The Corollary is proved as the paper proves it: contained and guarded, so oblivious; interactive, by a befriend that the two will; the first interaction is a befriend.  A guard that wills the class before the extension has no volition change in it.
82. Coins.  A `p`-coin is the agent `p`, and the local state of an agent is a multiset of agents; `S(P)` has the multisets of agents of `P`.  A lot is `k ≥ 1` coins of one issuer.  Swap, Pay and Redeem are of two agents `p ≠ q`, by "for `p ≠ q ∈ Π`".  A transaction is a machine transaction, so its two configurations differ: a Swap of a lot for the same lot, and a Redeem that takes a `q`-coin, are not transactions.
83. The name of a transaction (`GC.Kind`): Mint with the agent and the number; Swap with the pair, and the number and the issuer of each lot; Pay with the payer, the payee and the number; Redeem with the bearer, the issuer and the issuer of the coin taken.  `∼` is the least equivalence that identifies the transactions of one name (decision 79).
84. Lemma (Conservation of Money): the set `P` is finite, and the number of `p`-coins held is the sum over the agents of `P`.  A transition is a Mint by `p` of `k` coins if it is the volitional machine transaction of a Mint by `p` of `k` coins of `GC(P)` (`GC.MintStep`); "the number of `p`-coins `p` has minted in the prefix" is the sum of these `k` (`GC.minted`).  The Corollary is proved as the paper proves it; in the first-interaction part, in a run of `GC(P ∪ P′)` with no interaction between `P` and `P′`, each agent of `P` holds coins of `P` and each agent of `P′` coins of `P′` (`GC.sides`).

## Calculus, the examples

85. The examples have a type system of three types: of the agents, of the contracts and of the strings; each is an answer type.  The agents of the world are the natural numbers and the persons are the even numbers; no predicate is computable.
86. The canonical texts `T`, `T′` and `T″` of Identity, Acquaintance and Friendship are, in the examples, the strings "Identity", "Acquaintance" and "Friendship".
87. Identity declares `person` and has no implication: its one term, Accountability, is an undertaking, which is "in the natural language only" (Section 2.2).  Friendship is a subcontract of Acquaintance and, by S2, of Identity.
88. The paper has Introduce and Befriend as parametric acts in the Logic pragmas (Appendix A), and not as implications.  The Lean implications are those of Definition (Implication of an act), with the act read by Definition (Acts and citations of a contract): Introduce is guarded by Alice and Bob and has the effect `Bob:knows(Carol)`; Befriend has the conditions `¬Alice:friend(Bob)` and `¬Bob:friend(Alice)` of "which requires that `x` and `y` are not friends".
89. Deliver proposal of DAO:3 is proved well-formed as an implication, with its four predicates declared primitive and nothing else, and with `Prop` and `Delos` of the type of the strings.  The paper does not have the declarations of DAO in its text; DAO as a contract is not in Lean.
90. The run of Section 3.2: `p` is the agent 0 and `q` the agent 2.  The twelve steps are twenty transitions, since a step "Will and Act" is two and steps 4 and 8 are four each; the state after step 5 is `s9`.  The volitions `i₁` to `i₄` are the volitions of the acts.
91. The run that is not correct: `p` wills `i₁` and no transition follows; `i₁` is enabled in its last state.

## Digital Sphere, the examples

92. The sphere of the examples has Identity, Acquaintance and Friendship of decision 86 as its contracts, the string "Digital Proxy" as the canonical text of Digital Proxy, the odd numbers as the proxy agents, the persons 0 and 2 as `P`, and `h(p) = p + 1`.  It is a sphere of `Sphere.Valid`, of a set of contracts with Digital Proxy; the contracts Digital `G` with the map `μ` (`Sphere.ValidOf`) have no example yet.  The sentence on the signers of Acquaint is proved of each act with two participants, persons of `P`, and no literal of `proxy` in its head.

## Calculus, Section 3, what the comments name

Decisions 93 to 104 are of definitions that Lean T1 and Lean T2 wrote before; the comments of the declarations name them, for the tables.

93. The terms.  A variable is its name, a string.  The anonymous variable is the leaf `none` of a term of a body.  A functor is a string, and a term is given by its leaves.  A predicate is `person`, `undertake` or a pair of a canonical text and a name.  Ground atoms and ground literals are atoms and literals of agents and values.
94. The signature (`Sig`) has five properties of predicates: primitive, computable, reflexive, functional and personal, with the arity.  `sig 𝒢` is the signature of a set of contracts.  The constraints on the declarations are in `DeclForm`.  The universally quantified variables of an implication are those of its head, body and guards.
95. The graph of an implication.  An edge (`Edge`) is of two agents `u ≠ v`.  Two agents are connected by the reflexive and transitive closure of the symmetric relation of the edges.  A component has a guard if each agent of it is connected to a guard or to an agent that the implication creates.
96. C2: `person` is declared primitive, not reflexive and not functional.  That it has no arguments is not stated in Lean.  It is in `model`, which adds the atom of `person` with no argument.
97. C3: each implication of a contract augments the implication of its origin, and an introductory implication has the contract's own name in its origin.
98. C4: a term `t` of the type contract is the canonical text of a contract of `𝒢` or a variable of the type contract.
99. `SyntacticallyGrassroots` does not include that the contract is well-formed; a statement that needs both assumes both.
100. The implied undertaking has a variable named `x` of the type of the agents.  Its name and its origin are not in Lean; `ImpIn` is of the implications.
101. The world (`World`) has the persons, the values of each type and the computable predicates.
102. `Proper` is of the variables of the implication.
103. An instance of an atom with the anonymous variable has a term at each occurrence of it.  A computable atom that is true is ground.
104. `produce` is defined of any configuration and any head.  A transition is between any two states; that the states of a run are over `P` is `Run.isOver`.  A label has the act.
105. Observation (Local state): the Lean statement is of two transitions `n < n′` of a run with no transition between them that takes an act with the participant `p`.  It does not assume that the two transitions take acts with the participant `p`.
106. Theorem (Grassroots), item 2: "`p` and `q` two persons" are two persons of `V` that differ.
107. The implication of an act and the act of an implication are without the name; `λ` and `ε` carry the name.  The fact of a literal (`effOf`, `condOf`) is a fact whose literal it is, chosen; a literal of no fact has a default.
108. `λ(T)` is the contract with these declarations and implications; that it is well-formed is not stated in Lean.  Its supercontracts are the contracts that `T` is a subcontract of, and those of `ε(G)` are the supercontracts of `G`.  In the third part of Proposition (A contract and its implications), `λ` is taken of the two full texts with one canonical text.
109. Lemma (A guard on each side): the act has its participants in `P ∪ P′`, as an act that may be taken in a state over `P ∪ P′` has.  That `c` is over `P ∪ P′` is not assumed.

## Calculus, the rows that Lean Paper #1 noted

`docs/rows-noted-2026-12-23.md` of `EShapiro2/Lean-Grassrooots-Paper` at 179a141 has them.

110. "Terms, atoms and implications are typed": each variable of an implication has a type (`Imp.ty`).  A declaration of a predicate has no arity and no types of its arguments (`Decl`), so an atom is not checked against a declaration.
111. C1: the implication of the supercontract is renamed with the types of the implication that augments it, and `Imp.Augments` does not compare types.  C4 is of the literals `x:s` of a head, by decision 4.  `Imp.IntroductoryAt` has `x ≠ y`.
112. By decision 12, two acts of Lean that differ at a name outside the implication are one ground instance of the paper, and "transitions that take different acts are different" is of acts of Lean.  `World.agentOf` gives a person, chosen, for a ground term that is not an agent; an act has agents as the values of its agents, so no theorem of an act has the chosen person.
113. R4, its second sentence: `Ready.r4` has it of a term that is the canonical text of a contract of `𝒢`.  The two agree where the values of the type contract are the canonical texts (`Setting`).  The theorems of Section 5 assume `ContractSet.WellFormed` and not `Setting`.

## GLP, IGLP and TGLP

The papers at GLP-ICLP-2026 23f5421, CGLP (IGLP) f0baae5 and Moded-Types (TGLP) 95fb7ab.

114. A writer and its reader have one number (`Var`).  A compound term is a functor with the list of its arguments, which `nil` and `pair` make; a constant has the empty list.  A unit goal is a term, and a goal a list of terms.
115. The writer mgu is in two parts, the assignments to the writers of the unit goal and those to the writers of the head (`MGU`).  `none` is fail or suspend; the two are not told apart.
116. `σ` is the list of its assignments `X? := T`; the pair `(X, T)` is the assignment.
117. A clause is renamed apart from the configuration: from its goal, its assigned readers and their terms.  The papers rename it apart from the unit goal; `Faults.so_preservation_fails_apart_from_goal` is the example against it.  SO of a clause is the premise; that a variable occurs in a clause only with its pair is not needed.  The reductions need not be acyclic.
118. Reduce, corrected: the values of the head's writers are applied once, to the body and to the values of the goal's writers, and the latter are added to `σ` by union.  The papers have `(σ̂?)⋆` and `σ ∘ τ`.  The value of a writer of the goal comes to the body by Communicate.  That the runs with the two forms have the same outcomes is not proved in Lean.
119. Proposition (Monotonicity) is false of Reduce: `Faults.monotonicity_fails` (the reduction becomes cyclic) and `Faults.first_clause_changes` (an earlier clause becomes the first one).  `matching_monotone` is what holds: an instance of the unit goal matches the head of the clause.
120. IGLP, Lemma (Disjoint Substitution Commutativity): `Faults.composition_not_commutative`.  The two substitutions are those of the two reductions of the goal in the comment; the run itself is not in Lean.
121. dGLP, Reduce: `Faults.dglp_loses_value` is of the formula `(B)σ̂σ̂?` on one goal and clause, and not of a run of dGLP.
122. IGLP, Definition (Reduction Suspension and Failure): `Faults.ground_suspension_fails`.
123. The type automaton (`TypeSys`) is given by its states and transitions, with the list of the arguments of a functor as a state.  `Sub` is any relation with the conditions of Definition (Subtyping), and not the greatest one; the equality is one.
124. One judgement (`HasT`) in place of the moded head, the complement of its variables, the pending variables and conditions 3(a) and 3(b): `Γ` gives each writer its type, a unit goal is typed by the declaration, and a head by the dual of the declaration.  With `k`, mode inversions occur at most once per path that ends at a functor or a constant, in a head and in a unit goal of a body.  `typing_preservation` holds with exact types, and with subtyping if `k`; `Faults.subtyping_unsound` is the example against subtyping without `k`.
125. Conformance (`Conf`) is of the functors and constants of a term; a variable conforms at each position, by (ia) and (ib).  `soundness` applies `σ⋆` to the initial goal `n` times, for each `n`; if `σ` is acyclic the fixed point is reached at some `n`.  With subtyping, `value_soundness` is of the value of each writer of the initial goal, with the values of the readers in it; the values of the writers in it are not in the statement.
126. A proper run: the clause of each Reduce is renamed apart from the configuration and from the initial goal (`PReduce`).
127. Reduce has no acyclicity condition.  Each reader has one occurrence and one assignment, so a goal of a run is finite, and no circular term comes into a goal.  Acyclicity is a condition of the outcome only, that the final `σ` has a fixed point.  Proposition (Monotonicity) then holds in both readings of its text: a goal that can be reduced can be reduced later, and an instance of it matches the head of the same clause.
128. "Logical consequence of `P/?`" is `Proves`, by the instances of the clauses.  `computation_is_deduction` is of each solution `θ` of the assignments of the run, in place of the fixed point of `σₙ⋆`; `solution_of_acyclic` gives a solution when they are acyclic.
129. `(σ̂?)⋆` is applied in rounds (`rounds`), each with the whole of `σ`.  The rounds are Communicate transitions of cGLP.
130. dGLP.  The configuration has `σ` as a fourth part, that no transition reads, so `τ` is a function.  The suspension set of a clause is empty if the match fails (`suspension`); of the suspended goals `S` has the goals, and the suspension set is computed from the goal and the program, as `suspended_stays` shows that it does not change while the goal is suspended.  `dglp_image` is of the goals in some order.  Fairness of the queue is not in Lean.
131. maGLP.  The person of each agent and the network are unit goals, and `E` has their clauses, any that have SO.  Input is a Reduce of a person, and Cold-call a Reduce of the network with a Communicate before it and one after it.  So the lifted system is the union of the resolvents.  `past` has all the assignments of the run, for renaming apart and for the outcome, since Communicate removes the assignment from `σ_p`.
132. TGLP, Corollary (Extension to Subtyping).  `soundness_subtyping` is of the values of the writers and of the readers, each applied to the initial goal however many times.  It has the condition that mode inversions occur at most once per path, in the heads, in the unit goals of the bodies and in the initial goal, and the SO of the clauses and of the initial goal.  Each occurrence of a variable has its own state (`Δ`), exact in the goals and in the assignments that are pending; each other occurrence is between the state of the variable and the dual of the state of its pair.  A pending assignment has no assigned writer in its term, so nothing is asked of it.
133. Reduce as the paper has it (`OReduce`), by Udi's word of 2026-12-29 19:51 UTC, "OK, keep the original deinition": the body `B(σ̂?)⋆`, and `σ ∘ τ` or `σ ∪ τ` by a parameter, since the choice of the two is with Udi.  `(σ̂?)⋆` is `Asg.full` applied `k` times, where no variable that has a value is left; `fixed_point_of_acyclic` gives such a `k`.  The clause is renamed apart from the configuration, as in decision 117.  The rule of decision 118 is now a means of proof: `OReach.marked` gives, for each run of the paper's rule, a run of that rule with the same goals, and assignments of which each solution is one.  So the theorems hold of the paper's rule with each of the two.  maGLP is still of the rule of decision 118.
134. dGLP and the paper's Reduce: `original_dglp_image`, for a dGLP run whose assignments are acyclic at its end.  A Reduce of dGLP is an `OReduce` of the same goal with the same clause, and then Communicate transitions.  The goals are the same, in some order.  The assignments are to the same readers, and those of cGLP have some values in the place of their readers (`Unf`).  The assignments of `DConf` are those of the rule of decision 118.
135. Udi, 2026-12-29 20:52 UTC, "ok, so do it", on the card "Change one sign in the original Reduce, so that madGLP can be proved?": Reduce has `σ ∪ τ`.  It is `OReduce false`.  `OReduce true`, with `σ ∘ τ`, stays as the rule of the papers at GLP-ICLP-2026 23f5421.
136. maGLP with the paper's Reduce, `OriginalMaGLP.lean`, from items 11, 27 and 28 of file 1 of the rewritten items, GLP-ICLP-2026 32e9f17.  The five transactions are as item 11 has them.  Reduce is stated of the one goal `A` and of `σ_p`, so the agent is that of the goal.  The clause and the new variables are apart from the goals and from all the assignments of the run so far, which is less than "proper" asks, so the theorems hold of more runs.  The initial goal of an agent is `idle`, since its four variables occur nowhere else.  `person` and `network` have their own cases, so no clause of `M` has them.  Input has not the two conditions on the form of `T`, by its type and by the tail of the stream; the theorems do not need them.  Cold-call may give an assignment whose term has its own reader, which the text is to exclude (`check-of-file-1-2026-12-29.md`); SO Preservation holds with it.  The pending assignments are the list `live` of `AInv`: a reader that has a value and still occurs is of a pending assignment.  `moves` is the step of the proof of item 24, that each replacement moves a term.

137. **madGLP joins the two ends of a pair, and maGLP keeps the original Reduce.** Udi, 2026-12-29 22:00 UTC, "yes". The maGLP of `OriginalMaGLP.lean` is unchanged. `docs/both-ends-2026-12-29.md` has the runs and the rules.

138. The quotations of `Original.lean`, `OriginalMaGLP.lean` and `OriginalDGLP.lean` are of the branches `revision`, GLP-ICLP-2026 2a42eb3 and CGLP d6345ba.  No Lean definition changed.  The paper's local state has the finite set `V_p` of the writers that agent `p` used, and a fresh variable of `p` is outside it.  Lean has no `V_p`: a fresh variable is one that occurs in no goal and in no assignment of the run so far.  By the proof of maGLP SO Preservation each variable that occurs in a run is in `V_p`, so every run of the paper is a run in Lean.

139. Clauses with guards, corrected by decision 140.  `Clause.guarded` holds of an instantiation of a guarded clause, without its guards, and of a unit clause of a body kernel.  A Reduce may pass such a clause over, though the unit goal matches its head, since its guard may not succeed.  The coordinator's question of 2026-12-30 13:09 UTC led to it: Lean assumed that clauses have no guards, and the programs of the papers have them.  The transitions Suspend and Fail of dGLP are of clauses without guards.

140. Clauses with guards, in `Guards.lean` and `GuardsFaults.lean`.  A guarded clause (`GClause`) has the clause without its guards, the numbers of the ground-guarded writers, each in the head, and the success of the guards as a condition on the values of their readers.  A writer occurs once, and the reader of a ground-guarded writer any number of times.  A defined guard is first replaced by its unit clause, by hand.  `GReduce` is the paper's Reduce, with the success of the guards.  `GReduce.reduce`: it is an `OReduce`, with the same result, of the clause in which each reader of a ground-guarded writer has its value in its place, and the writer stays.  `GClauseT.inst`: this instantiation is well-typed if the unit goal is typed.  It is not so of a clause alone: decision 139 said this at first, and it is false.  A guard may narrow the type of a writer (`GClauseT`).  So `guarded_so_preservation`, `guarded_deduction` and `guarded_soundness` hold of cGLP.  `repeated_writer_unsound` is the program of GLP #24 with `p(X, r(X)) :- number(X?)`: each clause is well-typed, and the outcome has the wrong type.  Its Reduce applies the values also to the writers in the values, as an implementation does.  For maGLP and dGLP the statements with guards are by hand.  MutualRef, whose kernels assign a writer that the runtime has, is not in Lean.
