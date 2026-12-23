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
| Observation (Local state) | `Step.conf_eq` | proved, as a fact of one transition |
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
