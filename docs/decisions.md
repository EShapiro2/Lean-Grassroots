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
10. C3: the origin of a declared predicate is the canonical text of a contract that declares a predicate of that name.  Until 2026-12-29 22:49 UTC that contract had to be in `𝒢`, which the paper does not say.

## Calculus, Definition (Operational semantics)

11. A configuration over `P` is a function on all agents, with the empty local state outside `P`.
12. A ground instance has a value for each variable name, also for a name that is not in the implication.
13. A volition is the volition of an act of a contract of `𝒢`; Will is of such a volition.
14. A finite run is the sequence that repeats its last state, with no label from there on.  A run is then one sequence of states and one of labels.
15. The proofs do not use that `P` is finite and nonempty, so the Lean statements do not assume it.

## Calculus, Section 5

16. An interleaving has each transition of each of the two runs.  Item 1 of Theorem (Grassroots) needs this.
17. Lemma (Records) is stated of the first `n` transitions of a run, finite or infinite.
18. (Not used since 7055551f.)  Item 2 of Theorem (Grassroots) had the hypothesis "neither of whose local states records the other".  The proof does not use it, and the paper has taken it out.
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
39. Digital `G` is `G` with the `T` that `μ` carries to `T′` for each canonical text `T′`: in its own canonical text, in its supercontracts, in its predicates, in the terms of its implications and of its clauses, and in the origins (`digitalSet` of `Renaming.lean`).
40. `μ` is a one-to-one map of the strings onto the strings.  The paper has `μ` of the canonical texts of the contracts Digital `G`.
41. The origin of an implication names a contract.  A one-to-one map `ν` of the strings onto the strings carries the name of Digital `G` to the name of `G`.
42. The world of `𝒢^D` (`World.pull`): a term `t` is a well-typed value of a type in it if `μ(t)` is one in the world of `𝒢`, and a computable atom `s` is true of an agent in a local state in it if `μ(s)` is true of the agent in `μ` of that local state in the world of `𝒢`.  So the values of the type contract in it are the canonical texts of the contracts Digital `G`.
43. What Section 3 assumes of `𝒢` (`Sphere.ValidOf`) is 26, with the Identity of `𝒢^D` being Digital Identity, and with the canonical text of Digital Proxy that of no contract Digital `G`.  The contracts Digital `G` are then a set of contracts as `𝒢` is (`Setting.pull`), which the paper does not state.

## Calculus, Sections 2.1 and 3.3

44. A phrase is a list of words and places.  A name is a variable, by Section 3.3.  A fact has the name of an agent in its first place and a name in each other place.  In a condition, `any` is in place of a name of a place other than the first.
45. A parametric act has the type of each of its names, which the names line of its contract declares.
46. The origin of an act of a full text is the name of a contract and the act as that contract has it, with the name of the act (`OAct`).  The additions of the act are not written: "An act and its origin determine its additions" (the Calculus at 29b5f61d).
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

73. A machine state is a pair of a local state and a list of volitions (`MState`), and the initial machine state `s₀` is the empty local state with the empty list, by the Calculus at 48c7f75.  "A configuration `d` over `A`" has a local state of the signature of `𝒢` at each agent of `A` and the empty local state at each other agent.  "The acts of the contracts of `𝒢`" are the acts of `𝒢` (`IsAct`).  `R` has no if-then-else transaction.
74. `S(P)`: the machine states with a local state of the signature of `𝒢` in which each agent that an atom records is in `P` (`Records`, of Lemma (Records)), and with volitions over `P` (`Volition.Over`).
75. `∼` holds of two transactions that two acts with one volition induce.  The class of a volition is the set of the transactions that the acts with it induce (`clsOfVol`).  A class is over `P` if it has a transaction of `R(P)`, by decision 69: participants in a set `P′ ⊆ P` and local states in `S(P′)`; this is the paper's "participants in `P` and local states in `S(P)`", since `S` is monotonic.
76. "With consecutive equal ones taken once" (`once`): element `k` is the agent configuration of the first state of block `k`, a block being a longest interval of states with one agent configuration; the sequence ends if the last block does not end.  A run of `𝒢` in Lean has a state at each index, the last state repeated after its end, and these states add nothing.
77. The Lean statement assumes that `𝒢` is well-formed (`ContractSet.WellFormed`), and not `Setting`.  The paper no longer has the part on correct runs.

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
94. The signature (`Sig`) has the primitive, computable, reflexive, persistent, functional and counted predicates, and the clause of each derived one.  `sig 𝒢` is the signature of a set of contracts.  The constraints on the declarations are in `DeclForm`.  The universally quantified variables of an implication are those of its head, body and guards.
95. The graph of an implication.  An edge (`Edge`) is of two agents `u ≠ v`.  Two agents are connected by the reflexive and transitive closure of the symmetric relation of the edges.  A component has a guard if each agent of it is connected to a guard or to an agent that the implication creates.
96. C2: `person` is declared primitive, and neither reflexive, functional nor counted.  That it has no arguments is not stated in Lean.  It is in `model`, which adds the atom of `person` with no argument.
97. C3: each implication of a contract augments the implication of its origin, with the same pairs of variables possibly one (`Imp.one`).  "An introductory implication is in its own origin": it is the implication of its origin.  Until 2026-12-29 22:49 UTC Lean also had in C3 that the contract of that origin has the name of the contract itself, which the paper does not say.  So a contract that inherits Acquaint was not well-formed in Lean (found by ChatGPT, Grassroots-Audit pull request 355).  `wf_inherited` proves that Acquaintance and a contract that inherits Acquaint are a set of contracts.
98. C4: a term `t` of the type contract is the canonical text of a contract of `𝒢` or a variable of the type contract.  No literal of a head is of `person`, negated or not.
99. `SyntacticallyGrassroots` does not include that the contract is well-formed; a statement that needs both assumes both.
100. The implied undertaking has a variable named `x` of the type of the agents.  Its name and its origin are not in Lean; `ImpIn` is of the implications.
101. The world (`World`) has the persons, the values of each type and the computable predicates.
102. (Replaced by 136.)
103. An instance of an atom with the anonymous variable has a term at each occurrence of it.  A computable atom that is true is ground.
104. `produce` is defined of any configuration and any head: it removes at each agent, and then adds (`remove`, `add`).  A transition is between any two states; that the states of a run are over `P` is `Run.isOver`.  A label has the act.
105. Observation (Local state): the Lean statement is of two transitions `n < n′` of a run with no transition between them that takes an act with the participant `p`.  It does not assume that the two transitions take acts with the participant `p`.
106. Theorem (Grassroots), item 2: "`p` and `q` two persons of `V`" are two persons that differ.
107. The implication of an act and the act of an implication are without the name; `λ` and `ε` carry the name.  The fact of a literal (`effOf`, `condOf`) is a fact whose literal it is, chosen; a literal of no fact has a default.
108. `λ(T)` is the contract with these declarations and implications; that it is well-formed is not stated in Lean.  Its supercontracts are the contracts that `T` is a subcontract of, and those of `ε(G)` are the supercontracts of `G`.  In the third part of Proposition (A contract and its implications), `λ` is taken of the two full texts with one canonical text.
109. Lemma (A guard on each side): the act has its participants in `P ∪ P′`, as an act that may be taken in a state over `P ∪ P′` has.  That `c` is over `P ∪ P′` is not assumed.

## Calculus, the rows that Lean Paper #1 noted

`docs/rows-noted-2026-12-23.md` of `EShapiro2/Lean-Grassrooots-Paper` at 179a141 has them.

110. "Terms, atoms and implications are typed": each variable of an implication has a type (`Imp.ty`).  A declaration of a predicate has no arity and no types of its arguments (`Decl`), so an atom is not checked against a declaration.
111. C1: the implication of the supercontract is renamed with the types of the implication that augments it, and `Imp.Augments` does not compare types.  C4 is of the literals `x:s` of a head, by decision 4.  `Imp.IntroductoryAt` has `x ≠ y`.
112. By decision 12, two acts of Lean that differ at a name outside the implication are one ground instance of the paper, and "transitions that take different acts are different" is of acts of Lean.  `World.agentOf` gives a person, chosen, for a ground term that is not an agent; an act has agents as the values of its agents, so no theorem of an act has the chosen person.
113. R4, its second sentence: `Ready.r4` has it of a term that is the canonical text of a contract of `𝒢`.  The two agree where the values of the type contract are the canonical texts (`Setting`).  The theorems of Section 5 assume `ContractSet.WellFormed` and not `Setting`.
114. (Replaced by 142.)
115. A test for the proposal of Calculus T32 of 2026-12-29, by which R1 is only "Its body holds in c."  `docs/r1-without-changes-2026-12-29.patch` takes the field `changes` out of `Ready`.  Each file of `Grassroots/Calculus/` compiles with it, except `VolitionGuarded.lean`, at `InducesT.volition` and `mkTrans`.  `Renaming.lean` compiles too.  The files of the digital paper at 3d22ca37 do not, from `Acts.lean` on, and are not mended, as their text is superseded.  The patch is not applied (Lean Paper T2, 2026-12-29).

## IVMAT, at f1a2b1f

116. The acts of `𝒢` over `P` are given by `Sys`: of each act its participants, guards, voters, initiators, volition, what it adds and removes at each agent, and `B_x` as a condition on the local state of `x`.  So an act is ready in a configuration if and only if `B_x` holds at each participant, which is Lemma (Locality).  `Ag` is `P`.  `Sys.WF` has what Definition (Voters, Recipient) and the Calculus have of them.
117. Item 2 of Definition (Deliveries) adds one delivery to a local state.  `HasDeliveries.keeps` adds a set of deliveries.  The two agree, since a literal of a body depends on finitely many atoms.
118. `PAtom` has the atoms of `𝒢^P`.  `app a` is the atom `a` of a contract, and `undertook(T)` is `app` of `undertake(T)`.  `joined` is the undertaking of `𝒢^P`.
119. `Fires` has one constructor for each implication of Figure 1 and of the paragraph "More implications" that has one agent.  Two implications that differ only at the literal of `willing`, in Decide and in Close, are one constructor, which removes the atom of `willing` if it is there.  A vote no is of the negation of `B_x`.  The volition of an implication of `𝒢^P` is given by its rule (`PVol`).
120. `sigmaConf` removes what the transactions due at `x` remove, and then adds what they add, as the paper has it since 17a5de5.
121. `Names` has what W7 and W8 of the Calculus have of the agents that occur in the atoms of an act and in its volition.  `Heads` has what W2 and W3 have of the literals of `B_x` for `H_x`: they are of `B_x`, and hold with deliveries added, since the act changes no delivery at a voter.
122. Lemma (Termination) and Lemma (Attempts that Stay) are one lemma in Lean, `stays`, of a set `X` of acts.  `Holding` has the two properties of `X` that the proof uses.  The set of the acts with a voter that `S` may hold has them, and so has the set of the acts that `S` holds in the run.
123. `Tests` has what the proof uses of the conditions of an act and of deliveries: `B_q` has finitely many primitive atoms, and a delivery that is absent makes a literal of `B_q` fail only if a primitive atom of `B_q` has no other instance.  It is item 2 of Definition (Deliveries) with the form of `B_q`.
124. `Acts` has W5, W7 and R2 as the proofs use them: an act with no guard that is ready changes a local state, an implication with a guard has a guard that is an initiator, and an initiator of an act with no guard has an undertaking.
125. A run of `𝒢^P` (`PRun`) is a sequence of states with labels.  A finite run repeats its last state with no label.  A run of `𝒢` (`Sys.IsRun`) is `none` after its last state, and `induced` takes consecutive equal values of `σ` once.
126. In the proof of Completeness the failing round has the vote no of one voter, and the other voters close the abort with no vote, as in the paper since 5e5bfbe.  So a quiet state has no retraction in a record (`QAtom`), and each vote no in it has its refusal (`Stage`).
127. `Firsts` has what the proof of Completeness uses of first proposers, of W7 and of R2, R3 and R4: an implication with a guard has a first proposer, an agent that an act creates is not a person and has no undertaking before it, an act that creates an agent has a guard, and each other participant has an undertaking or guards the act.
128. "`σ(r)` takes the acts that `ρ` takes, in their order" is `SameActs`: the acts of each finite part of one sequence are the first acts of a finite part of the other.
129. Item 2 of Theorem (Sufficient Voters) is `insufficient_voters`, without the hypothesis that the conditions of a first proposer name each recipient, which its definition has.  `Grassroots/IVMAT/Example.lean` has a system that has each assumption of item 1.
130. W5 of the Calculus at 48c7f75.  "`s` an instance of `s′`": each occurrence of the anonymous variable of `s′` has a term in its place, and every other variable stays (`InstanceOf`).  "A common instance" of two atoms: a term for each variable of the one and a term for each variable of the other make them equal (`CommonInstance`).
131. R1 of the Calculus at 48c7f75 is "Its body holds in `c`."  So the patch of decision 115 is applied, and `Ready` has no field `changes` (Lean Paper T2, 2026-12-29).
132. By decision 131 the files of the digital paper at 3d22ca37 do not compile: `Acts`, `Appoint`, `Contracts`, `DigitalG`, `Examples`, `Facts`, `Projection` and `Realisation` of `Grassroots/Digital/`.  Their theorem uses the old R1.  `Grassroots.lean` does not import them.  They compile at 8bfe102.  The paper has replaced their text, and the new theorem is `mu_run` of `Renaming.lean` (Lean Paper T2, 2026-12-29).
133. IVMAT at aaf20a3.  What an act adds and removes at an agent depends on the local state there (`Sys.add`, `Sys.del`), since an act that adds an atom of a counted predicate adds in its place the atom with the sum.  By the form of the deliveries it does not depend on them at a voter (`HasDeliveries.voter_same`), and at a recipient it does not depend on the local state (`recipient_same`).  An act with no guard has one proposer (`Sys.proposer`), as in the paper.  An act with no guard may be ready again after it is taken, so correctness is used with both of its conditions.  `Sys` has no form of the predicates, so item 3 of Lemma (Invariants) is of each property that the local states of the runs of `𝒢` have (`sigma_local`) (Lean Paper T2, 2026-12-29).

## The Calculus at 29b5f61d

Decisions 134 to 141 are of 0ac70ad3, 7055551f and 29b5f61d (Lean Paper T2, 2026-12-29).

134. A derived predicate has its clause in its declaration (`Decl.clause`, `Clause`).  An atom is true at `p` if it is primitive or computable and true there (`TrueBase`), or if it is derived and the body of its clause is true at `p` with some well-typed values (`TrueDerived`).  A clause has atoms of primitive and computable predicates only.
135. `Imp.Typed` has what the proofs use of "Terms, atoms, implications and clauses are typed": the last argument of a counted predicate is a positive integer or a variable of such a type, and the argument of a reflexive predicate, if it is a variable, is a variable over agents.
136. `Imp.merge` is the `C′` of a ground instance: one variable, chosen, in place of the variables over agents with one value (`Imp.rep`), and no head atom `x:φ(x)` of a reflexive predicate.  A ground instance is proper if the variables with one value are pairs that are possibly one, `C′` is well-formed, and `C′` creates the agents that `C` creates (`Act.IsAct`).
137. An act of Lean has a value at each name, by decision 12.  Two are one act if they have one contract, one implication and the same value of each variable of the implication (`Act.Same`).  A run is correct if it takes an act that is the same as the one that may be taken.
138. A head literal of a counted predicate that is negated and ground takes its number from the number in the local state (`remove`), and one that is not negated adds its number (`add`).  They are defined of each local state and each head, also where the numbers do not permit it.
139. Only a person or an operated agent wills, and only a volition of an act that it guards (`GuardsVolition`).  The operated agents are a set of the world, infinite as the set of the persons and the set of the others are.
140. The literals of a head and of a body are of one type (`BLit`, `HLit`).  `Imp.Form` keeps the anonymous variable out of the atoms of a head that are not negated.
141. Observation (The set of the contracts): a contract in the grassroots language is given by its name, its canonical text, its vocabulary, its full text and the contracts that it is a subcontract of (`Text`).

## The Digital Sphere at eadb478

142. Definition (Correct digital realisation).  A transition is its two states, its label and that it is one of the three rules (`Trans`).  `ν` carries a run to a run (`Carries`) if at each index the two both have a transition or both have none, and that of the second is `ν` of that of the first.  "One-to-one onto" is that each run of `ℋ` is carried to one run of `𝒢`, and that each run of `𝒢` is of one run of `ℋ`.  "The correct runs onto the correct runs" is that a run is correct if and only if its image is.  The theorem is `digital_realisation`, for a set `𝒢` with `Setting`; `mu_run` and `mu_run_onto` need no hypothesis on `𝒢` and hold of each `P`.  The world of `𝒢^D` has the agents, the persons and the operated agents of that of `𝒢` (decision 42).  Definitions (Digital `X`) and (Transaction of an act) are not in Lean.

## IVMAT at 1b3d719, over the contracts of the Calculus

143. `sysOf` is the system (`Sys`) of the acts of `𝒢` over `P` of the Calculus: its agents are those of `P`, and an act is ready at `x` in a local state if `B_x` holds in it (`ReadyAt`).  An atom of a counted predicate whose number changes is removed, and the atom with the new number is added.  `sysOf_run_reach` and `sysOf_reach_run` prove that the states that the system reaches are the states of the runs of `𝒢` over `P`.  `Rules` has what the protocol has in addition, of which Section 6 uses the voters.
144. A computable predicate depends on a predicate (`DependsOn`) by two sets of ground atoms, and in the paper by two local states.  `World.compTrue` is of each set of ground atoms.  An algorithm on local states has a value on each infinite set `s`: that which it has on each finite subset of `s` that includes some finite `F`, if there is one.  With it, the predicate depends in Lean on the predicates on which it depends in the paper.
145. In Definition (Rests On) the agents `q` and `m` are of `P`, as each agent of Sections 3 to 9 of IVMAT is.
146. In item 2 of Proposition (Eventual Consistency) a sequence of transactions is the list of their acts.  It is a permutation of the list of the acts of the transactions that `m` took, with the acts that `m` votes on in the order of that list.  The local state of `m` is that of Definition (The Function sigma), the atoms of the contracts.
147. An act of `𝒢` over `P` (`ActOver`) has the value `0` at each variable that is not of its implication (`Act.Bare`), so each act has one representation, and the acts are countable.
148. In the proof of Liveness an act with no guard changes a local state in each state of a run (`Acts.changes`), and not in each set of atoms: the Calculus has it by W5 of local states.
149. The conditions of an act are those of the implication with one variable for each set of variables over agents with one value (decision 136).  So a first proposer of an act (`FirstProposer`) is its participant for an initiator of that implication, and "`z` is a guard and `B` has `z:person`" is of the agent `z`.  An act that augments an introductory implication has a first proposer if one of its guards is an initiator and is an agent of each introductory implication that it augments (`firstProposer_of`); the paper has this of an introductory implication (Lean Paper T2, 2026-12-29).
150. `Choice` has what the mapping chooses: the voters, the first proposer that starts the agents that an act creates, and the proposer of an act with no guard.  The paper chooses them for each implication, and `Choice` for each act, so the theorems hold of more choices.  `Choice.rules` has the conditions of the rules of the mapping.  By W7 a variable is given by an atom of a primitive predicate or by one of a computable functional predicate, and `condInit` has all such atoms of `B_p` (Lean Paper T2, 2026-12-29).
151. The part of `Firsts` on the persons that meet is of the states that the system reaches, and not of each configuration: in such a state an atom `person` is true only at a person (Lean Paper T2, 2026-12-29).

## The Calculus at 29b5f61d, Section 4.1

152. The result `R` of an operation is a contract of a set `𝒢` with the contracts that the operation is applied to, and has a canonical text of its own.  By S3 a declared predicate is a pair of a canonical text and a name.  So a predicate that `G` declares, with the text of `G`, becomes in `R` the predicate of the same name with the text of `R` (`Pred.own`, `ownLit`).  The terms of an implication stay.  An operation is a relation of its contracts and `R` (`Adding`, `Augmenting`, `Lifting`, `Including`, `Union`), since `R` has a name and a text that the operation does not give (Lean Paper T2, 2026-12-29).
153. `Contract.Defined` has what the paper requires where an operation is defined, and that the clauses of the declarations of the result are well-formed and of its predicates.  C1 requires this of clauses.  Definition (Operations on well-formed contracts) requires it only of a lift, and the proof of the proposition has nothing of clauses.  An implication added may have a derived predicate, and its clause a predicate that the result does not have.  This is reported to the Calculus.  `operations_keep` has that the result is grassroots if one of the contracts is, and the paper has it if each is (Lean Paper T2, 2026-12-29).
154. Inheritance is by one or more operations, and a contract does not inherit from itself.  Where a supercontract is included it is one of the contracts that the operation is applied to (Lean Paper T2, 2026-12-29).

## The Calculus at 29b5f61d, Section 4.2

155. A citation is the act that it cites with its additions (`Additions`, `ActBody.add`).  The words of a citation are not in Lean, as those of an act are not (decision 45).  The additions may have names that the act does not have, so the types of the names are given (Lean Paper T2, 2026-12-29).
156. The proof of Proposition (The operations commute) has that an implication with the literals of the additions is the implication, augmented.  For an act with guards this holds if and only if no agent that the act creates is an added agent or in an added condition (`add_augments`).  C3 requires only that the act augments its origin, and this may hold where the act does not augment the act that is cited (`add_not_augments`).  This is reported to the Calculus (Lean Paper T2, 2026-12-29).

## IVMAT at 70d17c5, the transitions of the protocol

162. The transitions of `𝒢^P` in Lean until e83a020 were not those of the paper.  A review of IVMAT found the first two (mail of Audit T13, 2026-12-30 00:03 UTC), and Lean Paper T2 found the other three when it compared `Fires` and `PStep` with Figure 1 again, rule by rule.  (a) By Will an agent could will the volition of an act that it does not guard; `PVol.Of` now has the volitions of the acts that it guards.  (b) A person could not take the implied undertaking of `𝒢^P` again; now it may, as Act permits.  (c) The volition of the Willing that creates agents was the act of `𝒢`; it is now the guards and the head, `create y i Z`, so two acts of `𝒢` with one volition, one starter and the same created agents have one.  (d) Close of an abort by an agent that did not agree, and (e) Wound for an older attempt, now require that the agent is a voter of the act of the attempt.  In a run it is one (`Inv.rec_att`), so (d) and (e) change no run.  Decisions 157 to 161 are in the patches of files 117 and 118 of the Calculus (Lean Paper T2, 2026-12-30).

## IVMAT at 70d17c5, Sections 8 and 9

163. The compiled program is in Lean by its agent goals (`AGoal`), and not by its vGLP clauses.  A transition (`CStep`) is a reduction by which an agent goal reads an input, or a reduction of a dispatch clause; each other transition of vmaGLP is `quiet`.  An agent goal has its state, the input that it read and did not dispatch, and the messages that it sent and that are not read, each as often as it was sent.  By Lemma (Inputs) the helper goals change nothing, so the agent state is that of the last dispatch.  A message is read in any order, which has the order of the streams as a case.  The dispatch of an answer is a function (`Dispatch`) that takes an act only if it is ready at the agent, and drops an answer only if there is none.  The waiting of the classes of own acts, and the dispatch that goes on with acts of the machine, choose among the own acts, and item 1 of the theorem holds of each choice (Lean Paper T2, 2026-12-30).
164. In `MayTake`, `meet(q)` is of an agent `q` other than the agent.  The paper has "for an agent `q`".  An agent goal that sends itself `hello` receives it, and would then take a Meet that is an act of no implication, since the two variables of Meet are of two agents (Lean Paper T2, 2026-12-30).
