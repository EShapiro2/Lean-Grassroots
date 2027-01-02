# Lean Grassroots

The Lean 4 formalisation of the Grassroots papers.  `CLAUDE.md` has the rules of this repo, and `docs/decisions.md` how each definition is written in Lean.

Check: `sh scripts/check.sh`; `sh scripts/check.sh part` checks all but IVMAT and CSSN over it.

## Grassroots Contracts Calculus

Source: `EShapiro2/GCC-Grassroots-Contracts-Calculus`, commit `081d6300` of its branch `revision` (2027-01-02), the whole paper compared, which Udi has not yet approved.  Lean: `Grassroots/Calculus/`.  A row says where Lean has less than the paper, and the rows with "not in Lean" are not proved.

Lean is wider than the paper in one thing that each theorem has: a declaration of a predicate has no number and no types of its arguments, so an atom is not checked against it (`Decl`, decision 110).

| Statement of the paper | Lean | State |
|---|---|---|
| Section 3.1, Definitions (Syntax), (Predicates and types), (Introduction and augmentation), (Well-formed implication), (Well-formed contract), (Set of contracts) | `Terms.lean`, `Syntax.lean` | defined |
| Section 3.2, Definitions (Configuration), (Act), (Alternatives and volition), (Computable predicate), (Truth), (Body and head in a configuration), (Ready act), (Volition and state), (Transition), (Run) | `Semantics.lean` | defined |
| Section 3.2, "The implications of `G` whose origins have the same name of a contract and the same name of an implication are a named act of `G`", and the sets of guards of an act | `NamedImp.SameAct`, `Imp.OneNamed`, `Contract.named`; `Act.Same`, `Act.OneArgs`, `Act.Alternative`, `MayBeTakenBy`; `Same.ready`; `Alternative.participants`, `Alternative.volition` | defined; that alternatives have the same participants and the same volition is proved, and that R1 to R4 hold of each ground instance of an act if they hold of one is proved |
| Observation (Consent) | `consent` | proved |
| Observation (First act) | `first_act` | proved |
| Section 1, "An implication of `G` that changes facts of supercontracts augments an instance of one implication of theirs" | `SuperInstance.lean`: `Contract.WellFormed.superInstance` | proved; the instance need not be an act (decision 191) |
| Lemma (Functional predicates) | `MayBeTaken.produce_isLocalState`, `Run.isOver` | proved |
| Observation (Persons), not in the paper since a5251bff | `persons` | proved |
| W5 and C4: a ready act with no guard changes a local state, which is not in the paper | `NoGuard.lean`: `Act.W5At`, `Act.IsAct.w5At`, `Act.W5At.changes` | proved, of the local state of an agent as in W5 |
| The induced transactions, `R`, `∼`, `S(P)`, `𝓕`, the agent configurations of a run | `VolitionGuarded.lean`: `MState`, `InducesT`, `vgSpec`, `sameVol`, `localStates`, `vgProtocol`, `Run.past`, `acfg`, `Run.agentConfigs`; `Destutter.lean`: `once` | defined |
| Proposition (Volition-guarded transactions) | `volition_guarded_safe` | proved |
| Section 2.1, facts and parametric acts | `Language.lean`: `Phrase`, `Vocabulary`, `Fact`, `Effect`, `Condition`, `PAct` | defined |
| Section 2.2, a full text, with the full texts of the contracts that it is a subcontract of | `Language.lean`: `OAct`, `FullText` | defined |
| Section 2.2, the additions of a citation | `Citations.lean`: `Additions`, `ActBody.add` | defined |
| Section 2.2, Definition (Acts and citations of a contract), without the words of an act and of a citation | `FullText.lean`: `Citation`, `Lang`, `Lang.Cited` | defined |
| Section 2.2, a named act with several sentences | `FullText.lean`: `Key`, `Key.Named`, `Lang.OneTerm`, `Lang.Wf.own_named` | defined (decision 233) |
| Section 2.2, Definitions (Full text), (Names of a full text) | `FullText.lean`: `IsFullText` | defined, as a property that a full text has; that each contract has a full text, computed from its words, is not in Lean |
| Section 2.2, the syntax of a contract | | not in Lean |
| Section 3.3, the vocabulary and its atoms, the agent atom of a fact | `Realising.lean`: `Lexicon`, `Lexicon.Wf`, `Lexicon.IsPhraseOf`, `Lexicon.IsFact`, `atomOf`, `effLit`, `condLit`; `Lexicon.exists_phrase` | defined; that each atom has one phrase, and only one, proved (decision 186) |
| Definition (Implication of an act, act of an implication) | `Lexicon.impOf`, `Lexicon.actOf`; `actOf_impOf`, `impOf_actOf` | defined; the two are inverse, proved |
| Definition (The two maps) | `Vocabularies.lam`, `Vocabularies.eps`; `Text.lam`, in a set of contracts | defined, `λ` on the full text with its vocabularies |
| Proposition (A contract and its implications) | `Vocabularies.eps_lam`, `Vocabularies.lam_eps`, `Vocabularies.equivalent_iff` | proved |
| Observation (The set of the contracts) | `set_of_contracts` | proved |
| Section 4.1, Definition (Operations on well-formed contracts) | `Operations.lean`: `Adding`, `Augmenting`, `Lifting`, `Including`, `Union`; `subcontract_keep` | defined |
| Proposition (The operations produce syntactically grassroots contracts) | `operations_keep` | proved |
| Definition (Inheritance); the inheritance graph, not in the paper since a5251bff | `Contract.Inherits`, `InheritanceGraph`; `Contract.Inherits.grassroots` | defined; a contract that inherits from grassroots contracts is grassroots, proved |
| Section 4.2, Definition (Operations of a contract), Proposition (The operations commute) | `FullText.lean`, `Commute.lean`, `OneAct.lean`, `Square.lean`: `OperationsOf`, `Lang.result`, `operations_commute`; `Citations.lean`: `Lexicon.impOf_add`, `Lexicon.add_augments` | proved of the implications, the origins, the names and the supercontracts; the declarations of the result are those of the vocabulary by the definition of the operations (decision 178).  `T` is given by its vocabulary, acts, citations and full text, and not by its words |
| Section 3.3, Definitions (Full contract), (Canonical text), (Translation) | | not in Lean; the canonical text is given (decision 48) |
| Section 2.2, the names line: the type of a name, whether a word is a constant, the first new name `w` | | not in Lean; an act has the type of each of its names (decisions 44, 45) |
| Section 5, interleaving | `Interleaving`, `Interleaving.run` | defined |
| Section 1, a grassroots contract | `Contract.Grassroots` | defined |
| Definition (Activity) | `Run.speechActs`, `projection`, `IsActivity`, `Participant`, `Interact` | defined |
| Observation (Local state), not in the paper since a5251bff | `Run.local_state` | proved |
| Proposition (Runs and activities) | `Projections.lean`: `PartEq`, `confSeq`, `mRun`; `runs_and_activities` | proved |
| Lemma (Extension) | `extension` | proved |
| Lemma (Records) | `records` | proved |
| Lemma (A guard on each side) | `sides` | proved |
| Proposition (Interleaving) | `grassroots_item1` | proved |
| Proposition (Interaction) | `grassroots_item2` | proved |
| Proposition (First common act) | `grassroots_item3` | proved |
| Theorem (Grassroots) | `grassroots_contracts` | proved |
| Observation (Participants are persons), not in the paper since a5251bff | `participants_persons` | proved |
| Proposition (Wards) | `Wards.lean`: `acquaint`, `wardAcquaint`, `wardsAcquaint`, `WardAtEnd`; `wards` | proved |
| Proposition (No privileged agent) | `no_privileged_agent`, `no_privileged_agent_onto` | proved |

The examples of the paper, as theorems (`Examples.lean`, `ExampleRun.lean`), for the validation of the formalisation:

| Example of the paper | Lean | State |
|---|---|---|
| A type system and a world | `Examples.TS`, `Examples.W` | defined |
| Identity, Acquaintance and Friendship (Section 1.1, Appendix A) are a set of contracts of Definition (Set of contracts), with the assumptions of Section 3.2 | `identity`, `acquaintance`, `friendship`, `𝒢`; `wf_𝒢`, `setting` | proved |
| Acquaintance with its first act, a contract that inherits that act as Encounters does, and one that inherits it from these two, are with Identity a set of contracts of Definition (Set of contracts) (C3) | `Inherited.lean`: `withAcquaint`; `wf_inherited`, `inherited_grassroots` | proved |
| Acquaintance and Friendship are syntactically grassroots; "Identity, Time and Place are well-formed and have no introductory implication", of Identity (Section 6.2) | `acquaintance_grassroots`, `friendship_grassroots`, `wf_identity`, `identity_not_grassroots` | proved |
| Acquaint is introductory; Introduce is not | `acquaintI_introductory`, `introduce_not_introductory` | proved |
| The implication with no guard of Section 3.1 "fails W7 and W9" | `noGuard`; `noGuard_not_w9`, `noGuard_no_initiator`, `noGuard_not_w7` | proved |
| Unfriend of Friendship:2 and Deliver proposal of DAO:3 are well-formed | `wf_unfriend`, `wf_deliver` | proved |
| The run of eight steps of Section 3.2 is a run | `theRun`, of the transitions `step_0` to `step_19` | proved |
| No act may be taken in the last state, so the run is correct | `last_not_may`, `theRun_correct` | proved |
| The local states after steps 2, 3, 5, 6 and 8 | `conf_s2`, `conf_s8`, `conf_s11`, `conf_s15`, `conf_s20` | proved |
| After step 4, no act of the volition `i₂` may be taken, since `q` does not will it | `i2_not_may` | proved |
| A run that is not correct | `badRun`, `badRun_not_correct` | proved |

## Digital Realisation of Grassroots Contracts

Source: `EShapiro2/DigitalRealisation-of-Grassroots-Contracts`, commit `db67f26a` of its branch `revision` (2027-01-02), which Udi has not yet approved.  Lean: `Grassroots/Digital/`.

| Statement of the paper | Lean | State |
|---|---|---|
| Section 3, Definitions (Digital contracts), (The map μ) | `Renaming.lean`: `digitalSet`, `mu`; `Retext.lean`, `RetextSemantics.lean`: `Contract.retext`, `World.pull`, `State.retext`, `Label.retext` | defined |
| The contracts Digital `G` are a set of contracts as `𝒢` is | `RetextSetting.lean`: `Setting.pull` | proved |
| Definition (Correct digital realisation) | `Renaming.lean`: `Trans`, `SameRule`, `Carries`, `CorrectRealisation` | defined |
| Theorem (Digital realisation) | `digital_realisation`, from `mu_run` and `mu_run_onto` | proved |
| Corollary (Atomic transactions) | `atomic_transactions` | proved |
| Definitions (Digital `X`), (Transaction of an act) | | not in Lean; no theorem uses them |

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

## Implementing Volition-Guarded Multiagent Atomic Transactions (IVMAT)

Source: `EShapiro2/IVMAT`, commit `faf0462` of its branch `revision-async` (2027-01-02), which the Lean files name.  Its protocol is requests, and the votes one after another (decisions 235, 236, 238, 239).  No agent stops and no agent gives up an act in its Sections 3 to 9, and its Section 10 has both (decisions 241 to 243).  The Lean files are of its Sections 2 to 10 and its Appendix of proofs.  Udi has not yet approved the paper.  Lean: `Grassroots/IVMAT/`.

| Statement of the paper | Lean | State |
|---|---|---|
| Section 2, the runs of contracts; Definitions (Voters, Recipient), (Deliveries), (Sufficient Voters) | `Contracts.lean`: `Sys`, `Sys.WF`, `Sys.Step`, `Sys.HasDeliveries`, `Sys.Suffice`; `Check.lean`: `Deliveries`, `Deliveries.has` | defined (decision 210) |
| Section 3, the rules, Figure 1 and "More implications" | `Protocol.lean`: `PAtom`, `Msg`, `Rule`, `Fires`, `PStep` | defined (decision 235) |
| Observation (The Contract of the Protocol) | | not in Lean: Lean has `M(𝒢)` as rules, and not as a contract |
| Definitions (Adds, Removes, Writes, Reads), (Conflict) | `Conflict.lean`: `ChangesAt`, `Concerns`, `Conflicts` | defined (decision 217) |
| Lemma (Acts that do not Conflict) | `Conflict.lean`: `ready_iff_of_not_concerns`, `not_changes_of_not_conflicts`; `Sys.WF.indiff`, `Sys.WF.apart` | proved, over the Calculus |
| Lemma (Invariants), items 1, 2 and 6 | `Invariants.lean`: `Inv`, `PReach.inv` | proved |
| Definition (The Function sigma) | `Safety.lean`: `sigma` | defined |
| Lemma (Invariants), item 3 | `Safety.lean`: `sigma_local`, `sigma_puts`; `Exchange.lean`: `Sys.WF.puts_perm` | proved, with no assumption that the voters suffice (decision 222) |
| Lemma (Invariants), item 4 | `Ready.lean`: `agreed_ready`; `Safety.lean`: `agreed_ready_sigma` | proved, with no assumption that the voters suffice (decision 222) |
| Proposition (Safety), also of `M⁺(𝒢)` of Section 10 | `safety`, `induced_isRun` | proved, of each transition and of the sequence `sigma(r)` (decision 241) |
| Definitions (Equivalent Acts), (Runs of the Protocol) | `Runs.lean`: `Cls`, `PRun`, `InCls`, `PRun.Correct` | defined (decisions 236, 241) |
| Lemma (Invariants), item 5 | `Arrive.lean`: `PRun.joined` | proved |
| Lemma (Termination), (a), (b) and (c) of its proof | `PRun.NearCorrect.arrives`; `Decided.lean`: `decided_gone`; `Waiting.lean`; `Delivery.lean`: `not_in_line` | proved |
| Lemma (Termination) | `Delivery.lean`: `PRun.Ends`, `termination_correct` | proved |
| Lemma (Delivery) | `delivery_correct` | proved |
| Proposition (Liveness) | `liveness`; the exchanges: `Exchange.lean`: `Sys.Skips`, `Sys.Along.take`; `Conditions.lean`: `atom_comes`, `cond_comes`; `Undone.lean`, `Requested.lean`, `Liveness.lean` | proved, with the assumption of Section 3 |
| Proposition (Rest) | `Rest.lean`: `rest`; `FinitelyMany.lean`: `rest_contracts` | proved (decision 219) |
| Proposition (Completeness) | `Complete.lean`: `completeness`; the rounds: `Turns.lean`: `guarded_round`, `free_round` | proved, by rounds from quiet states |
| Theorem (Sufficient Voters), item 1 | `sufficient_voters` | proved |
| Theorem (Sufficient Voters), item 2 | `insufficient_voters` | proved |
| Corollary (Strong Consistency) | `strong_consistency_complete` | proved |
| The assumptions have an example | `Example.example_implemented` | proved |
| Section 2 over the Calculus: the acts of `𝒢` over `P` as a system, with the states of the runs of `𝒢` over `P` | `OfCalculus.lean`: `sysOf`, `sysOf_reach_run`, `sysOf_run_reach` | proved |
| Lemma (Locality) | `locality` | proved, over the Calculus |
| Section 6, "requires", "forbids", "derives"; Definitions (Plain), (Rests On), (Check of the Voters) | `Check.lean`: `Requires`, `Forbids`, `DerivesFrom`, `Plain`, `Rests`, `PassCheck` | defined |
| An act is ready at a participant if its conditions hold there, by what it requires and forbids | `conditions` | proved |
| Lemma (Rests) | `rests` | proved |
| Proposition (The Check) | `the_check` | proved |
| The agents that a proposer records, before Proposition (Completeness), and the two items | `Assumptions.lean`: `FirstProposer`, `firstProposer_of`, `introductory_initiator`; `FirstProposers.lean`: `first_proposer_cases`, `exists_choice` | proved, over the Calculus |
| "Requests are made of finitely many acts in `r`", in the proof of Proposition (Rest) | `FinitelyMany.lean`: `acts_finite`, `contracts_finitary` | proved, by W7 of the Calculus |
| The assumption of Section 3 is so "of each literal of a primitive predicate, other than an atom with an anonymous variable" | `Literals.lean`: `skips_neg`, `skips_ground` | proved |
| The acts of the contracts of the Calculus have what Sections 4 and 5 assume | `Choice`, `contracts_wf`, `contracts_names`, `contracts_heads`, `contracts_firsts`, `contracts_acts`, `contracts_lits`, `countable_acts` | proved |
| Theorem (Sufficient Voters), items 1 and 2, of the contracts of the Calculus | `sufficient_voters_contracts`, `insufficient_voters_contracts` | proved |
| Corollary (Strong Consistency), of the contracts of the Calculus | `strong_consistency_contracts` | proved |
| Section 6, the sentence after Proposition (The Check) | `check_contracts` | proved |
| The paragraph "Finding the voters" | `Find.lean`: `changes_finite`, `reached_pass`, `find_voters` | proved, of the check of the acts (decisions 170, 224) |
| The paragraph "The check on the implications" | `OnImplications.lean`: `SDirect`, `SCheck`, `implications_suffice` | proved, for every `P` (decisions 171, 172, 240) |
| Proposition (Eventual Consistency) | `Eventual.lean`: `eventual_consistency_taken`, `eventual_consistency_state` | proved |
| "An agent has a message to send to an agent at most once", in the proof of Lemma (Termination) | `Once.lean`: `PRun.once`, `PReach.send_new` | proved |
| Section 8, the agent goal and its dispatch | `Compiled.lean`: `AGoal`, `Dispatch`, `PutsUp`, `CStep` | defined, over the acts of the protocol (decisions 163, 238, 243) |
| Definitions (The Function tau: Local States), (Wills) | `tauConf`, `tauWills`, `tau` | defined |
| Theorem (Compilation), item 1, also of the program of `M⁺(𝒢)` of Section 10 | `Induces.lean`: `CStep.moves`; `InducedRun.lean`: `CRun.induces`, `CRun.induces_once` | proved |
| Corollary (Cascade), its first sentence | `InducedRun.lean`: `cascade_isRun` | proved |
| The correct runs of the compiled program | `CorrectRun.lean`: `CRun.Correct` | defined (decision 166) |
| "The machines find each act in `r`" | `CRun.FindsEach`; that the agent goal then puts up each act of a class that is enabled in a suffix: `CRun.FindsEach.puts_up` | defined; proved (decisions 239, 243) |
| Lemma (Ready), items 1 and 2 | `Induces.lean`: `ready_at`; `CorrectRun.lean`: `ready_of` | proved |
| Theorem (Compilation), item 2 | `CorrectRun.lean`: `compilation_of` | proved, of the program of `M(𝒢)` (decision 243) |
| Theorem (Compilation) and Corollary (Cascade), of the contracts of the Calculus | `Cascade.lean`: `compilation_contracts`, `cascade_contracts` | proved |
| The order in which the dispatch takes the own acts (Section 8) | `OwnActs.lean`: `Order`, `Order.Rules` | defined (decision 168) |
| Lemma (Inputs) | | not in Lean: it holds of the model by definition |
| Lemma (Own Acts) | `Order.Correct.reads_msg`, `Order.Correct.reads_ans`, `Order.Correct.own_acts` | proved (decision 168) |
| "At each step the agent goal puts up finitely many own acts", in the proof of Lemma (Own Acts) | `PutUp.lean`: `CRun.up_finite`, `Order.Rules.correct` | proved, by W7 of the Calculus (decision 169) |
| Section 10, the rule of `M⁺(𝒢)`, and Definition (Stops) | `Protocol.lean`: `Fires.giveUp`; `Runs.lean`: `GivesUp`, `PLabel.agents`, `EnabledApart` | defined (decision 241) |
| Definitions (Holds), (Free), (Correct with Stopped Agents) | `Delivery.lean`: `Holds`, `FreeIn`, `PRun.CorrectWith` | defined (decision 242) |
| Lemmas (Termination) and (Delivery), with stopped agents, in the proof of the next proposition | `termination`, `delivery` | proved |
| Proposition (Liveness with Stopped Agents) | `liveness_in_run` | proved, with the assumption of Section 3 |
| "If `S` is empty", a correct run of `M(𝒢)` is a run of `M⁺(𝒢)` that is correct with `S` stopped | `PRun.Correct.with` | proved |

## Child-Safe Social Networking (CSSN)

Source: `EShapiro2/SGLP`, commit `36b771d` of its branch `revision` (2026-12-31), and the contracts Children and Child Browsing of `EShapiro2/Children`, commit `681a923`.  Udi has approved `2f74a82`, with the same statements and proofs.  Lean: `Grassroots/CSSN/`.  The statements are proved of the contracts, in the runs of the Calculus (decisions 193 to 200).

| Statement of the paper | Lean | State |
|---|---|---|
| The implications of Children and of Child Browsing | `Children.lean`, printed from their schemas by `scripts/children.py`: `children`, `browsing` | defined |
| The two contracts, each with Identity, are a set of contracts of the Calculus | `Flat.lean`: `FContract.Ok`, `Ok.wellFormed`; `Contracts.lean`: `children_safe`, `browsing_safe` | proved |
| Lemma (Mutuality) | `Consent.lean`: `mutuality` | proved |
| Proposition (Guardians' Capabilities), (1), (2), (3) | `comes_to_know`, `befriends`, `joins` | proved |
| Proposition (Guardians' Capabilities), (4) | `Properties.lean`: `guardian_ends_friendship`, `guardian_withdraws`, `guardian_closes`, `introduces_friend`, `introduces_leader` | proved |
| Proposition (Guardians' Capabilities), (5) | `Consent.lean`: `retires`, `has_guardian` | proved |
| Proposition (The Child's Consent), (1), (2), (3) | `comes_to_know`, `befriends`, `joins` | proved |
| Proposition (The Child's Consent), (4) | `Properties.lean`: `child_ends_friendship`, `child_leaves`, `child_closes` | proved |
| Proposition (Grassroots Property) | `Contracts.lean`: `children_grassroots`; of Child Browsing, `browsing_grassroots` | proved |
| Section 3.7, Child Browsing is Children with two implications and an effect of Of age | `browsing_of_children` | proved |
| Section 3.7, "each site of a child was added with the consent of a guardian of theirs, and a guardian of the child can always remove it" | `site_added`, `site_removed` | proved |
| Section 3.7, "A retired child has no site" | `site_not_retired` | proved |
| Section 3.3, the transactions Children befriend and Child unfriend | `Transactions.lean`: `comp`, `childrenBefriend`, `childUnfriend`; `childrenBefriend_carries`, `childUnfriend_carries`, `childrenBefriend_can`, `childUnfriend_can` | defined; the acts of the contract carry them out, and each can be taken when its conditions hold, proved |
| Section 3.7, the transactions Allow, Disallow and Of age | `allow`, `disallow`, `ofAge`; `allow_carries`, `disallow_carries`, `ofAge_carries`, `allow_can`, `disallow_can`, `ofAge_can` | the same |
| A run in which the statements have an instance: two children, their guardians, friends and groups, a retired child, and a child with a site | `Play.lean`: `exists_run`, `world_setting`; `Family.lean`: `children_family`, `children_retired`, `browsing_family` | proved |
| Section 3.6, "By Corollary Cascade of that paper, each run of the program that it defines, in which the agents created are new, induces a run of the contract", and its next sentence | `Cascade.lean`: `children_cascade`, `children_voters` | proved, for voters that pass the check of that paper; Children has such voters; and the next sentence |
| The compiler and its voters, the simulation and the app | | not in Lean |

### The prohibitions of the clauses of Children

Each prohibition of a clause of `contracts/Children/full-contract.txt`, as a theorem on a transaction of a run, of Children and of Child Browsing (`children_bound`, `browsing_bound`; decision 200).  Lean: `Prohibitions.lean`, where no other file is named.

| Clause | What it forbids | Lean |
|---|---|---|
| Friendship:1, Children:2 | a friendship with no consent of the two, and of the guardians of a child | `new_friends`; `Consent.lean`: `befriends` |
| Friendship:2, Guardians:3 | the end of a friendship by one who is neither of the two, nor a guardian of one | `ends_friendship` |
| Groups:1, Warded Groups:1 | a message to one who is not a friend, or by another | `gets_message` |
| Groups:2, Warded Groups:2, Children:3 | a child's group with no consent of a guardian; the end of a group by another | `leads` |
| Groups:3, Warded Groups:3, Children:3 | a membership with no consent of the member, of the leader, and of a guardian of a child; one that is no friend of the leader; one who is no child, in a child's group; the end of a membership by another | `joins_group`, `joins_child`, `ends_membership`; `Fault.lean`: `withWardAdd`, `withWardAdd_not_bound` |
| Groups:4, Warded Groups:1 | a message to a group by one who is no member; its delivery by another than the leader, or to one who is no member | `posts`, `gets_group_message` |
| Acquaintance:1 and 2, Children:2 | to know another with no consent, and with no consent of the guardians of a child | `learns`; `Consent.lean`: `comes_to_know` |
| Ward:1, Guardians:1, Children:1 | a child whose creator is not a person, a friend and a guardian of theirs | `enters` |
| Ward:2, Guardians:5, Warded Groups:3 | to retire a child with no guardian of theirs; a new fact of a retired child | `Consent.lean`: `retires`; `retired_gets_nothing` |
| Guardians:2, "Wendy may not end a friendship with her guardian" | the fault of 2026-12-30 | `ends_guardian_friendship`, `guardian_is_friend`; `Fault.lean`: `fault`, `faulty_not_bound` |
| Guardians:2, Children:6, Make guardian | a guardian with no consent of the new one and of each present one, or who is no person or no friend | `makes_guardian`, `guardian_person`, `child_guards_no_one`, `agrees`, `agreements_current` |
| Guardians:2, Children:6, Resign, End guardian, Guardian unfriend | the end of a guardianship with no consent of another guardian; of one by the others, with no consent of each | `ends_guardianship`, `ends_guardian_friendship` |
| Guardians:2, Allow | an allowance, or its end, by one who is no guardian | `allows` |
| Guardians, "A ward is not a guardian of itself, directly or through other wards" | | `ward_not_guardian`, `child_guards_no_one` |
| Child Browsing:1, Children:4 | a site with no consent of a guardian, or its end by another | `Contracts.lean`: `site_added`, `site_ended`, `site_not_retired` |

Of Carers, which is of Childhood and not of CSSN, `Carers.lean` has the guardians of a child at Children `a85f156`, clause 3, "A guardian out of reach" (decisions 225 and 227): `carers_wards`, `carers_guardian`.

Of these no theorem on a run is in Lean:

1. Ward:3, Undertake: a guardian has a child undertake a contract.  Lean decides that each such implication is guarded by a guardian (`Forbids.undertake`), and has no theorem on a run.
2. Guardians, the judgement of a ward "follows from its facts by a rule": the contract has no rule, and the atom is computable.
3. What the machine does not enforce: Friendship:3, Loss of Trust; Children:1, "a legal parent"; Children:4, "and not before"; Children:5, a minor who is not a ward.

## The tables

`python3 scripts/tables.py` makes the rows of the formalisation, for the paper on its validity (`EShapiro2/Lean-Grassrooots-Paper`, Section 2.3).  A row has a declaration of Lean, the sentences of the paper that it formalises, the difference between the two (none, representation, widening, narrowing or reading) and the number of the decision.  A declaration is a row if its comment has the line `Difference: <kind>.`; the comment has a quotation of each of its sentences, `Decision <n>.`, and for a theorem `Implies: <the argument that the Lean theorem implies the theorem of the paper>`.

The program reads `scripts/tables.json`, which names each paper, its commit and its Lean folder, and the clone of each paper beside this repo (or `--repo NAME=PATH`).  It finds each quotation in the source of the paper at that commit, by its words outside mathematics, and prints the sentences from that source.  It fails if a quotation is not in the paper, if a sentence of a formalised definition or theorem is in no row, if a row has no sentence, and if a difference is of no kind.  It writes `tables/<paper>.tex`, with the two commits, and `tables/<paper>-report.md`, with what failed.  A sentence of fewer than three words is of the row of the sentence that follows it.  `sentences_not_formalised` of `scripts/tables.json` has each sentence of a formalised definition that is not in Lean, with the reason.
