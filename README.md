# Lean Grassroots

The Lean 4 formalisation of the Grassroots papers.  `CLAUDE.md` has the rules of this repo, and `docs/decisions.md` how each definition is written in Lean.

Check: `sh scripts/check.sh`.

## Grassroots Contracts Calculus

Source: `EShapiro2/GCC-Grassroots-Contracts-Calculus`, commit `edf61ff5` (2026-12-22).  Lean: `Grassroots/Calculus/`.

| Statement of the paper | Lean | State |
|---|---|---|
| Section 3.1, Definition (Syntax) | `Terms.lean`, `Syntax.lean` | defined |
| Section 3.2, Definition (Operational semantics) | `Semantics.lean` | defined |
| Observation (Consent) | `consent` | proved |
| Observation (First act) | `first_act` | proved |
| Lemma (Functional predicates) | `MayBeTaken.produce_isLocalState`, `Run.isOver` | proved |
| Observation (Persons) | `persons` | proved |
| The induced transactions, `R`, `∼`, `S(P)`, `𝓕`, the agent configurations of a run | `VolitionGuarded.lean`: `InducesT`, `vgSpec`, `sameVol`, `localStates`, `vgProtocol`, `acfg`, `Run.agentConfigs`; `Destutter.lean`: `once` | defined |
| Proposition (Volition-guarded transactions) | `volition_guarded_safe`, `volition_guarded_correct` | proved |
| Section 2.1, facts and parametric acts | `Language.lean`: `Phrase`, `Vocabulary`, `Fact`, `Effect`, `Condition`, `PAct` | defined |
| Section 2.2, the contract that is its own full text | `Language.lean`: `OAct`, `FullText` | defined |
| Section 2.2, the syntax of a contract, Definitions (Acts and citations of a contract), (Full text) | | not yet |
| Section 3.3, the vocabulary and its atoms, the agent atom of a fact | `Realising.lean`: `Lexicon`, `Lexicon.Wf`, `atomOf`, `effLit`, `condLit` | defined |
| Definition (Implication of an act, act of an implication) | `Lexicon.impOf`, `Lexicon.actOf`; `actOf_impOf`, `impOf_actOf` | defined; the two are inverse, proved |
| Definition (The two maps) | `Lexicon.lam`, `Lexicon.eps` | defined, `λ` on the full text |
| Proposition (A contract and its implications) | `Lexicon.eps_lam`, `Lexicon.lam_eps`, `Lexicon.equivalent_iff` | proved |
| Section 3.3, translation, plain text, writing, canonical text | | not in Lean; the canonical text is given |
| Section 5, interleaving | `Interleaving`, `Interleaving.run` | defined |
| Section 1, a grassroots contract | `Contract.Grassroots` | defined |
| Definition (Activity) | `Run.speechActs`, `projection`, `IsActivity`, `Participant`, `Interact`, `Run.activityOf` | defined |
| Observation (Local state) | `Run.local_state` | proved |
| Proposition (Runs and activities) | `Projections.lean`: `PartEq`, `confSeq`, `mRun`; `runs_and_activities` | proved |
| Lemma (Extension) | `extension` | proved |
| Lemma (Records) | `records` | proved |
| Lemma (A guard on each side) | `sides` | proved |
| Theorem (Grassroots), item 1 | `grassroots_item1` | proved |
| Theorem (Grassroots), item 2 | `grassroots_item2` | proved |
| Theorem (Grassroots), item 3 | `grassroots_item3` | proved |
| Corollary (Grassroots contracts) | `grassroots_contracts` | proved |
| Observation (Participants are persons) | `participants_persons` | proved |
| Proposition (Wards) | `Wards.lean`: `acquaint`, `wardAcquaint`, `wardsAcquaint`, `WardAtEnd`; `wards` | proved |
| Proposition (No privileged agent) | `no_privileged_agent`, `no_privileged_agent_onto` | proved |

The examples of the paper, as theorems (`Examples.lean`, `ExampleRun.lean`), for the validation of the formalisation:

| Example of the paper | Lean | State |
|---|---|---|
| A type system and a world | `Examples.TS`, `Examples.W` | defined |
| Identity, Acquaintance and Friendship (Section 1.1, Appendix A) are a set of contracts of Definition (Syntax), with the assumptions of Definition (Operational semantics) | `identity`, `acquaintance`, `friendship`, `𝒢`; `wf_𝒢`, `setting` | proved |
| Acquaintance and Friendship are syntactically grassroots; "Identity is well-formed and has no introductory implication" (Section 6.2) | `acquaintance_grassroots`, `friendship_grassroots`, `wf_identity`, `identity_not_grassroots` | proved |
| Acquaint is introductory; Introduce is not | `acquaintI_introductory`, `introduce_not_introductory` | proved |
| The implication with no guard of Section 3.1 "fails Volition"; "It also has no initiator" | `noGuard`; `noGuard_not_w9`, `noGuard_no_initiator`, `noGuard_not_w7` | proved |
| Unfriend of Friendship:2 and Deliver proposal of DAO:3 are well-formed | `wf_unfriend`, `wf_deliver` | proved |
| The run of twelve steps of Section 3.2 is a run | `theRun`, of the transitions `step_0` to `step_19` | proved |
| "No volition is enabled in the last state, so the run is correct" | `last_not_enabled`, `theRun_correct` | proved |
| The local states after steps 2, 7 and 12 | `conf_s2`, `conf_s11`, `conf_s20` | proved |
| After step 5, `i₂` "is not enabled, since `q` does not will it" | `i2_eq`, `i2_not_enabled` | proved |
| A run that is not correct | `badRun`, `badRun_not_correct` | proved |

## Digital Realisation of Grassroots Contracts

Source: `EShapiro2/DigitalRealisation-of-Grassroots-Contracts`, commit `3d22ca37` (2026-12-21).  Lean: `Grassroots/Digital/`.

The theorem is in two steps (`docs/decisions.md`, 25 and 39 to 43).  First, Section 3 of any set of contracts `𝒢'`, with `𝒢'` and Digital Proxy as `𝒢^D` (`Sphere.projection_represented`, `Sphere.projection_ready`, `Sphere.digital_realisation`).  Then `𝒢'` is the set of the contracts Digital `G`, each with a canonical text of its own, and the map `μ` carries the run to a run of `𝒢`.

| Statement of the paper | Lean | State |
|---|---|---|
| Section 3, Definition (Digital contracts) | `DigitalG.lean`: `digitalOf`, `digitalSet`, `digitalWorld`, `Sphere.ValidOf`; `Contracts.lean`: `Sphere`, `proxyContract`, `digital`; the map `μ`: `Retext.lean`, `RetextSemantics.lean` | defined |
| The contracts Digital `G` are a set of contracts as `𝒢` is | `Setting.pull`, `Sphere.ValidOf.valid` | proved |
| Definition (Digital configurations, projection) | `Acts.lean`: `Represented`, `read`, `projState`; `retextConf`, `State.retext` | defined |
| Definition (Digital acts) | `Acts.lean`: `Appoints`, `readHead`, `readBody`, `D1`, `DReady`, `dproduce`, `signers` | defined; the transaction, with its signatures, not |
| The acts of `𝒢^D` over `P^h`, the map `μ` on volitions, the runs of `𝒢^D` over `P^h` | `Acts.lean`: `IsAppointOf`, `DAct`, `bar`, `mu`, `DStep`, `DRun`, `DRun.Correct`; `Volition.retext`, `Act.retext` | defined |
| Lemma (Projection) (1) | `Sphere.projection_represented_mu` | proved |
| Lemma (Projection) (2) | `Sphere.projection_ready_mu` | proved |
| Theorem (Digital realisation) | `Sphere.digital_realisation_mu` | proved |

The example of the paper, as theorems (`Digital/Examples.lean`):

| Example of the paper | Lean | State |
|---|---|---|
| "The signers of the Appoint of `p` are `h(p)` and `p`" | `Sphere.IsAppointOf.signers` | proved |
| "The signers of an act of Acquaint of two persons `p` and `q` are `h(p)` and `h(q)`" | `Sphere.signers_two` | proved, of each act of two persons of `P` with no literal of `proxy` in its head |
| A sphere of which what Section 3 assumes holds, and the Appoint of a person | `Examples.X`, `Examples.valid`, `Examples.appointAct`; `appoint_appoints`, `appoint_ready`, `appoint_signers`, `acquaint_signers` | proved |

## Volition-Guarded Multiagent Atomic Transactions

Source: `EShapiro2/Grassroots-atomic-transactions`, commit `9a2957b` (2026-11-28).  Lean: `Grassroots/VMAT/`.

| Statement of the paper | Lean | State |
|---|---|---|
| Definition (Machine State, Configuration, Transaction, Volition-Guarded Multiagent Atomic Transaction) | `Transactions.lean`: `ConfigOver`, `MTrans`, `VGTrans` | defined |
| Definition (Transaction Equivalence) | `TransEquiv`, `cls`, `classes` | defined |
| Definition (Agent State and Configuration) | `AState`, `IsAgentConfig`, `Wills` | defined |
| Definition (Volitional Transaction) | `VolitionChange`, `VolMachTrans`, `VolTrans` | defined |
| Definitions (Volition-Guarded If-Then-Else Transaction), (Else Transaction) | `ITE`, `ITE.thenB`, `ITE.elseB`, `ElseTrans` | defined |
| Definition (Transition System, Computation, Run, Safe, Live, Correct) | `TransitionSystems.lean`: `TransSys`, `IsComputation`, `IsRun`, `Safe`, `Live`, `Correct` | defined |
| Lemma (Extension) | `TransSys.extension` | proved |
| Definition (Multiagent Transition System) | `Closure.lean`: `IsMultiagent` | defined |
| Definition (Transaction Closure) | `closure`, `closureSet`, `relClosure`, `UnaryTransition`; `closureSys` | defined |
| Definition (Transactions-Based Multiagent Transition System) | `tbSys` | defined |
| Lemma (Compositionality of Closure) | `closureSet_union`, `closureSet_mono` | proved |
| Definition (Volitional Multiagent Transition System) | `Volitional.lean`: `VSpec`, `VSpec.Valid`, `VSpec.Induces`, `vmSys` | defined; `∼_V` is a partial equivalence with countably many classes, proved (`VSpec.Induces.unique`) |
| Definition (Enabled) | `VGTrans.MachineEnabled`, `VGTrans.Enabled`, `ITE.ElseEnabled`, `VSpec.ClassEnabledIn` | defined |
| Lemma (Enabled Classes) | `enabled_classes`, `enabled_classes_sys` | proved |
| Definition (Protocol) | `Protocols.lean`: `LocalStates`, `Protocol` | defined |
| Definition (Interleaving) | `IsInterleavingBy`, `IsInterleaving` | defined |
| Definition (Interaction, Interactive Run, First Interaction) | `restrict`, `Protocol.Interaction`, `InteractionBetween`, `Interactive`, `FirstInteraction` | defined |
| Definition (Oblivious, Interactive, Grassroots) | `Protocol.Oblivious`, `IsInteractive`, `IsGrassroots` | defined |
| Definition (Interaction Graph, Instance, Coalescence) | `Protocol.Edge`, `Connected`, `IsInstance`, `Coalesce` | defined |
| Proposition (Coalescence) | `Protocol.coalescence` | proved |
| Definition (Transactions Over a Local-State Function) | `TransactionsBased.lean`: `OverLS`, `restrictTo` | defined |
| Definition (Contained) | `Contained` | defined |
| Definition (Transactions-Based Protocol) | `TBSpec`, `relOn`, `tbProtocol` | defined |
| Proposition (a transactions-based protocol over a contained set is oblivious) | `tb_oblivious`; `Interleavings.lean`: `interleaving_safe`, `interleaving_live` | proved |
| Definition (Volitional Transactions-Based Protocol) | `VolitionalProtocols.lean`: `VSpec.restrictTo`, `VSpec.Contained`, `VPSpec`, `vProtocol` | defined |
| Lemma (Volitional Containment) | `volitional_containment` | proved |
| Lemma (Interleaving Safety) | `interleaving_safety`, `interleaving_safe_v` | proved |
| Proposition (a volitional transactions-based protocol over a contained set is oblivious) | `v_oblivious` | proved |
| Corollary (Guarded Obliviousness) | `guarded_oblivious` | proved |
| Definitions (Left), (Interactive Among the Agents That Have Not Left), (Volitionally Grassroots) | `HasLeft`, `InteractiveNotLeft`, `FirstInteractionsWilled`, `VolitionallyGrassroots` | defined |
| "An interactive protocol is interactive among the agents that have not left"; "a grassroots protocol meeting the condition on first interactions is volitionally grassroots" | `interactiveNotLeft_of_interactive`, `volitionallyGrassroots_of_grassroots` | proved |
| Corollary (Volitional Coalescence) | `volitional_coalescence` | proved |
| Section 4, the befriend and unfriend transactions of the Introduction | `SocialGraph.lean`: `SG.IsBefriend`, `SG.IsUnfriend`, `SG.spec` | defined |
| Definition (Grassroots Social Graph) | `SG.localStates`, `SG.rel`, `SG.SGp` | defined |
| Lemma (Mutuality), and the note on the graphs of two consecutive configurations | `SG.mutuality`, `SG.graph_step` | proved |
| Corollary (the grassroots social graph is volitionally grassroots) | `SG.volitionallyGrassroots`; `SG.contained`, `SG.oblivious`, `SG.interactive`, `SG.firstInteractionsWilled`; `Extending.lean`: `Protocol.interactive_of_extend`, `will_and_take` | proved |
| Definition (Coins, Lots), the grassroots coins volition-guarded transactions | `Coins.lean`: `GC.lot`, `GC.IsMint`, `GC.IsSwap`, `GC.IsPay`, `GC.IsRedeem`, `GC.Kind`, `GC.spec` | defined |
| Definition (Grassroots Coins) | `GC.localStates`, `GC.rel`, `GC.GCp`; "a redemption is also the swap of the same two coins", `GC.IsRedeem.isSwap` | defined; the remark proved |
| Lemma (Conservation of Money) | `GC.conservation`; `GC.MintStep`, `GC.minted` | proved |
| Corollary (grassroots coins are volitionally grassroots) | `GC.volitionallyGrassroots`; `GC.contained`, `GC.oblivious`, `GC.interactive`, `GC.sides`, `GC.firstInteractionsWilled` | proved |

## GLP, IGLP and TGLP

Sources, on the branches `revision`: `EShapiro2/GLP-ICLP-2026`, commit `55d68af`; `EShapiro2/CGLP` (IGLP), commit `681e572`; `EShapiro2/Moded-Types` (TGLP), commit `0426178`, and `10f9cf6` in `Guards.lean`.  `Original.lean`, `OriginalMaGLP.lean`, `OriginalDGLP.lean` and `TypingFaults.lean` have the text of these commits.  The other files have the text before the revision: GLP `23f5421`, IGLP `f0baae5` and `d04bfa4`, TGLP `95fb7ab`.  The examples of `Faults.lean` are against statements of that text.  Lean: `Grassroots/GLP/`; decisions 114 to 138.

| Statement of the paper | Lean | State |
|---|---|---|
| GLP, variables, terms, assignments, Definition (Term Matching) | `Terms.lean`: `Var`, `Term`, `Asg`, `tmatch` | defined |
| The result of term matching unifies, and is most general | `tmatch_unifies`, `tmatch_most_general` | proved |
| GLP, Definition (cGLP Transition System) | `Semantics.lean`: `Reduce`, `Communicate`, `Reach` | defined, Reduce corrected |
| GLP, Proposition (SO Preservation) | `so_preservation` | proved, with the clause renamed apart from the configuration |
| | `Faults.so_preservation_fails_apart_from_goal` | the statement as it is: an example against it |
| GLP, Proposition (Monotonicity) | `matching_monotone`, `monotonicity` | proved, with "can reduce with `C`" read as "matches the head of `C`"; Reduce has no acyclicity condition |
| GLP, "the terms of a cGLP run are finite" | `communicate_terminates` | proved without acyclicity: from each configuration of a run, the number of Communicate transitions in a row is bounded |
| GLP, Proposition (cGLP Computation is Deduction) | `computation_is_deduction`, `solution_of_acyclic` | proved, for each solution of the assignments of the run; they have one if they are acyclic |
| GLP, Definition (Multiagent GLP) | `MaGLP.lean`: `MConf`, `MStep`, `MReach` | defined, with the person and the network as unit goals |
| GLP, Proposition (maGLP SO Preservation) | `maglp_so_preservation` | proved, of all agents together |
| GLP, Proposition (maGLP Computation is Deduction) | `maglp_deduction` | proved |
| IGLP, Definition (dGLP Transition System) | `DGLP.lean`: `DConf`, `DStep`, `DReach` | defined, Reduce corrected |
| IGLP, Lemma (`τ` is Correct), Image | `dglp_image` | proved, of each run, acyclic or not |
| IGLP, Lemma (`τ` is Correct), Liveness | `dglp_progress`, `dglp_waiting` | proved in part: a goal at the head of the queue has a transition, and no suspended or failed goal can be reduced; that each goal of the queue comes to its head is not in Lean |
| | `Faults.monotonicity_fails`, `Faults.first_clause_changes` | the statement as it is: examples against it |
| GLP, "A variable occurs in at most one term `σ` assigns" | `Faults.composition_repeats` | an example against it, with `σ ∘ τ` |
| the same, with the union | `Faults.union_repeats` | an example against it: it holds of the assignments yet to be communicated |
| IGLP, Lemma (Disjoint Substitution Commutativity) | `Faults.composition_not_commutative` | an example against it |
| IGLP, dGLP, Reduce | `Faults.dglp_loses_value` | an example where the formula loses a value |
| IGLP, Definition (Reduction Suspension and Failure) | `Faults.ground_suspension_fails` | an example against it |
| TGLP, the type automaton, Definitions (Well-Typed Clause), (Well-Typed Clause with Subtyping), (Conformance) | `Typing.lean`: `TypeSys`, `HasT`, `ClauseT`, `Conf` | defined, as one judgement |
| TGLP, Lemma (Well-Typing Preservation) | `typing_preservation` | proved |
| TGLP, Theorem (Soundness of Well-Typing) | `soundness` | proved, with exact types |
| TGLP, Corollary (Extension to Subtyping) | `TypingSub.lean`: `soundness_subtyping`; `value_soundness` | proved, with one more condition, that mode inversions occur at most once per path |
| GLP, the Reduce of Definition (cGLP Transition System) as the paper has it, with `σ ∪ τ`, and as it was, with `σ ∘ τ`; Propositions (SO Preservation), (cGLP Computation is Deduction); TGLP, Theorem (Soundness of Well-Typing), with subtyping | `Original.lean`: `OReduce`, `original_so_preservation`, `original_computation_is_deduction`, `original_solution`; `TypingOriginal.lean`: `original_soundness_subtyping` | proved, for both |
| GLP, Definition (Transactions-Based Protocol with Input), Propositions (Obliviousness Condition), (Obliviousness Condition with Input), Theorem (Transactions-Based Grassroots); the same in IGLP | `ProtocolsWithInput.lean`: `InputSpec`, `inputProtocol`, `partial_oblivious`, `input_oblivious`, `input_grassroots` | proved; decision 144 |
| GLP, Proposition (Monotonicity), with the Reduce of the paper, from step `i` to step `j` | `Original.lean`: `original_monotonicity` | proved, of clauses without guards; decision 143 |
| IGLP, Lemma (τ is Correct), "Image", with the Reduce of the GLP paper | `OriginalDGLP.lean`: `original_dglp_image` | proved for acyclic runs, with `σ ∘ τ` and with `σ ∪ τ` |
| GLP, Definition (Multiagent GLP), with Start, its person-to-machine and machine-to-person streams, Reduce, Communicate, Cold-call and Input, and with the Reduce of the paper | `OriginalMaGLP.lean`: `MA`, `AStep`, `AReach` | defined, with fewer conditions on Input |
| GLP, Propositions (maGLP SO Preservation), (maGLP Computation is Deduction) | `original_maglp_so_preservation`, `original_maglp_deduction`, `original_maglp_solution` | proved, the second for each agent, from the clauses of `M` |
| TGLP, the example for condition 4 of Definition (Well-Typed Clause), at 0426178 | `Faults.subtyping_unsound`, `Faults.exP_rejected` | proved: the program has the other conditions and an output that does not conform, and condition 4 rejects it |
| GLP, Definitions (Guarded Clause), (SRSW of a Guarded Clause), (GLP Reduction of a Guarded Clause), with only the reader repeated; Corollary (SO Preservation with Guards); Computation is Deduction and TGLP, Theorem (Soundness of Well-Typing), with guards | `Guards.lean`: `GClause`, `GReduce`, `guarded_so_preservation`, `guarded_deduction`; `TypingGuards.lean`: `GClauseT`, `guarded_soundness` | proved for cGLP; decision 140 |
| The program with a repeated writer, `p(X, r(X)) :- number(X?)`, whose outcome has the wrong type | `GuardsFaults.lean`: `repeated_writer_unsound` | proved |
| GLP, Proposition (cGLP Computation is Deduction) of guarded clauses, with the guards in the clauses, and each guard that succeeds in the run as a unit clause; the text of GLP #24, 2026-12-31 07:33 UTC | `GuardsFacts.lean`: `FClause`, `FReduce`, `FReachG`, `deduction_with_guards`, `Faults.fact_necessary` | proved for cGLP, also with defined guards; decision 141 |
| GLP, Propositions (maGLP SO Preservation) with guards that are not defined, and (maGLP Computation is Deduction) with the guards in the clauses, defined guards included | `GuardsMaGLP.lean`: `guarded_maglp_so_preservation`, `maglp_deduction_with_guards` | proved; decision 142 |
| The defined guards in SO Preservation and in Soundness; clauses with guards in the statements on dGLP and madGLP | | by hand, decisions 139 and 140; `docs/assumptions-GLP-papers-2026-12-30.md` has each assumption and its check |

## The tables

`python3 scripts/tables.py` makes the rows of the formalisation, for the paper on its validity (`EShapiro2/Lean-Grassrooots-Paper`, Section 2.3).  A row has a declaration of Lean, the sentences of the paper that it formalises, the difference between the two (none, representation, widening, narrowing or reading) and the number of the decision.  A declaration is a row if its comment has the line `Difference: <kind>.`; the comment has a quotation of each of its sentences, `Decision <n>.`, and for a theorem `Implies: <the argument that the Lean theorem implies the theorem of the paper>`.

The program reads `scripts/tables.json`, which names each paper, its commit and its Lean folder, and the clone of each paper beside this repo (or `--repo NAME=PATH`).  It finds each quotation in the source of the paper at that commit, by its words outside mathematics, and prints the sentences from that source.  It fails if a quotation is not in the paper, if a sentence of a formalised definition or theorem is in no row, if a row has no sentence, and if a difference is of no kind.  It writes `tables/<paper>.tex`, with the two commits, and `tables/<paper>-report.md`, with what failed.  A sentence of fewer than three words is of the row of the sentence that follows it.  `sentences_not_formalised` of `scripts/tables.json` has each sentence of a formalised definition that is not in Lean, with the reason.
