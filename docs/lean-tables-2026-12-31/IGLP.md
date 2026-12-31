# IGLP, the Lean proof of each statement

Paper: `EShapiro2/CGLP`, commit `681e572`.

The number after each file is the line of the name.

| Label | Lean proves it | Lean | File | What Lean assumes, or what is by hand |
|---|---|---|---|---|
| `lem:dglp-live` | in part | `Grassroots.GLP.original_dglp_image`<br>`Grassroots.GLP.dglp_progress`<br>`Grassroots.GLP.dglp_waiting` | `Grassroots/GLP/OriginalDGLP.lean:323`<br>`Grassroots/GLP/DGLP.lean:555`<br>`Grassroots/GLP/DGLP.lean:588` | Clauses have no guards.  Image is proved for acyclic runs: the goals are the same, and the assignments are to the same readers, with some values in the place of their readers (`Grassroots.GLP.Unf`).  Of Liveness: a goal at the head of the queue has a transition, and no suspended or failed goal can be reduced.  By hand: each goal of the queue comes to its head, and guards. |
| `thm:dglp-implements-glp` | in part | `Grassroots.GLP.original_dglp_image`<br>`Grassroots.GLP.dglp_progress`<br>`Grassroots.GLP.dglp_waiting` | `Grassroots/GLP/OriginalDGLP.lean:323`<br>`Grassroots/GLP/DGLP.lean:555`<br>`Grassroots/GLP/DGLP.lean:588` | As `lem:dglp-live`. |
| `cor:bounded-tail` | no |  |  | By hand. |
| `lem:maglp-so-preservation` | whole | `Grassroots.GLP.original_maglp_so_preservation`<br>`Grassroots.GLP.guarded_maglp_so_preservation` | `Grassroots/GLP/OriginalMaGLP.lean:957`<br>`Grassroots/GLP/GuardsMaGLP.lean:33` | The first: clauses have no guards.  The second: guards that are not defined.  Defined guards are by hand. |
| `lem:both-ends` | no |  |  | By hand. |
| `lem:madglp-images` | no |  |  | By hand. |
| `lem:madglp-delivery` | no |  |  | By hand. |
| `lem:madglp-live` | no |  |  | By hand.  Nothing of madGLP is in Lean, its definitions too. |
| `thm:madglp-implements-maglp` | no |  |  | By hand. |
| `cor:global-links-correct` | no |  |  | By hand. |
| `thm:madglp-grassroots` | no |  |  | By hand.  The theorem that its proof uses, `thm:interactive-grassroots`, is in Lean. |
| `lem:extension` | whole | `Grassroots.VMAT.TransSys.extension` | `Grassroots/VMAT/TransitionSystems.lean:140` |  |
| `prop:tb-oblivious` | whole | `Grassroots.VMAT.input_oblivious` | `Grassroots/GLP/ProtocolsWithInput.lean:125` | “Spanning”: the class has a transaction with a participant in `P` and a transaction with one in `P′`. |
| `thm:interactive-grassroots` | whole | `Grassroots.VMAT.input_grassroots` | `Grassroots/GLP/ProtocolsWithInput.lean:244` |  |
| `def:glp-variables` | defined | `Grassroots.GLP.Var`<br>`Grassroots.GLP.Var.mate` | `Grassroots/GLP/Terms.lean:12`<br>`Grassroots/GLP/OriginalMaGLP.lean:504` |  |
| `def:so-invariant` | defined | `Grassroots.GLP.Clause.SO`<br>`Grassroots.GLP.GoalSO` | `Grassroots/GLP/Semantics.lean:36`<br>`Grassroots/GLP/Semantics.lean:40` |  |
| `def:glp-program` | in part | `Grassroots.GLP.Clause`<br>`Grassroots.GLP.Clause.SO` | `Grassroots/GLP/Semantics.lean:15`<br>`Grassroots/GLP/Semantics.lean:36` | Lean asks of a clause SO, and not that the pair of each variable occurs.  So the theorems hold of more programs. |
| `def:writers-assignment` | defined | `Grassroots.GLP.Asg`<br>`Grassroots.GLP.AcyclicV`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/Terms.lean:57`<br>`Grassroots/GLP/Deduction.lean:456`<br>`Grassroots/GLP/Deduction.lean:249` | The pair completion is a solution of the assignments. |
| `def:glp-renaming` | defined | `Grassroots.GLP.renV`<br>`Grassroots.GLP.Fresh` | `Grassroots/GLP/Semantics.lean:23`<br>`Grassroots/GLP/Semantics.lean:52` |  |
| `def:writer-mgu` | in part | `Grassroots.GLP.tmatch_unifies`<br>`Grassroots.GLP.tmatch_most_general` | `Grassroots/GLP/Terms.lean:378`<br>`Grassroots/GLP/Terms.lean:420` | The term matching gives a writer mgu.  The theorems assume that each writer occurs once in the goal and the head together.  By hand: if the term matching fails or suspends, there is no writer mgu. |
| `def:term-matching` | defined | `Grassroots.GLP.tmatch` | `Grassroots/GLP/Terms.lean:97` |  |
| `def:glp-reduction` | defined | `Grassroots.GLP.tmatch`<br>`Grassroots.GLP.OReduce`<br>`Grassroots.GLP.FReduce` | `Grassroots/GLP/Terms.lean:97`<br>`Grassroots/GLP/Original.lean:29`<br>`Grassroots/GLP/GuardsFacts.lean:51` | `FReduce` has the guards. |
| `def:guarded-clause` | defined | `Grassroots.GLP.FClause` | `Grassroots/GLP/GuardsFacts.lean:15` |  |
| `def:goal-identity` | no |  |  | Lean has no identifiers of goals. |
| `def:cglp-ts` | in part | `Grassroots.GLP.OReduce`<br>`Grassroots.GLP.Communicate`<br>`Grassroots.GLP.OReach` | `Grassroots/GLP/Original.lean:29`<br>`Grassroots/GLP/Semantics.lean:77`<br>`Grassroots/GLP/Original.lean:48` | Not in Lean: the identifiers and `∼`.  The rule is that of the paper with `comp = false`. |
| `def:proper-run` | defined | `Grassroots.GLP.OReach`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/Original.lean:48`<br>`Grassroots/GLP/Deduction.lean:249` | `σₙ⋆` is a solution of the assignments. |
| `def:reduction-suspend-fail` | in part | `Grassroots.GLP.suspension` | `Grassroots/GLP/DGLP.lean:235` | Clauses have no guards. |
| `def:reactivation-set` | in part | `Grassroots.GLP.DStep` | `Grassroots/GLP/DGLP.lean:425` | It is a part of `DStep`.  Clauses have no guards. |
| `def:ts-basic` | defined | `Grassroots.VMAT.TransSys`<br>`Grassroots.VMAT.TransSys.IsRun`<br>`Grassroots.VMAT.TransSys.Safe`<br>`Grassroots.VMAT.TransSys.Live`<br>`Grassroots.VMAT.TransSys.Correct` | `Grassroots/VMAT/TransitionSystems.lean:27`<br>`Grassroots/VMAT/TransitionSystems.lean:57`<br>`Grassroots/VMAT/TransitionSystems.lean:61`<br>`Grassroots/VMAT/TransitionSystems.lean:76`<br>`Grassroots/VMAT/TransitionSystems.lean:82` |  |
| `def:implementation` | no |  |  |  |
| `def:implementation-properties` | no |  |  |  |
| `def:dglp-configuration` | defined | `Grassroots.GLP.DConf` | `Grassroots/GLP/DGLP.lean:408` |  |
| `def:dglp-ts` | in part | `Grassroots.GLP.DStep`<br>`Grassroots.GLP.DReach` | `Grassroots/GLP/DGLP.lean:425`<br>`Grassroots/GLP/DGLP.lean:438` | Clauses have no guards.  Lean has no identifiers. |
| `def:dglp-sigma` | in part | `Grassroots.GLP.DConf.toC` | `Grassroots/GLP/DGLP.lean:415` | The goals are those of the paper.  The assignments are to the same readers, with their values not yet put in the place of the readers of the same step. |
| `def:bounded-tail` | no |  |  |  |
| `def:transaction` | defined | `Grassroots.VMAT.MTrans`<br>`Grassroots.VMAT.ConfigOver` | `Grassroots/VMAT/Transactions.lean:29`<br>`Grassroots/VMAT/Transactions.lean:23` |  |
| `def:mts` | defined | `Grassroots.VMAT.IsMultiagent` | `Grassroots/VMAT/Closure.lean:19` |  |
| `def:closure` | defined | `Grassroots.VMAT.closure`<br>`Grassroots.VMAT.closureSet`<br>`Grassroots.VMAT.relClosure` | `Grassroots/VMAT/Closure.lean:32`<br>`Grassroots/VMAT/Closure.lean:39`<br>`Grassroots/VMAT/Closure.lean:45` |  |
| `def:tbmts` | defined | `Grassroots.VMAT.inputSys` | `Grassroots/GLP/ProtocolsWithInput.lean:38` | With `I = ∅`. |
| `def:agent-variables` | in part | `Grassroots.GLP.MA` | `Grassroots/GLP/OriginalMaGLP.lean:461` | Lean has no `V_p`: a fresh variable is one that is new to the run. |
| `definition:maGLP` | in part | `Grassroots.GLP.MA`<br>`Grassroots.GLP.AStep`<br>`Grassroots.GLP.AReach` | `Grassroots/GLP/OriginalMaGLP.lean:461`<br>`Grassroots/GLP/OriginalMaGLP.lean:525`<br>`Grassroots/GLP/OriginalMaGLP.lean:563` | Not in Lean: `∼`, and in Input the condition that `T` is of the type of `X`. |
| `def:maglp-proper-run` | defined | `Grassroots.GLP.goalsOf`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/OriginalMaGLP.lean:477`<br>`Grassroots/GLP/Deduction.lean:249` |  |
| `def:local-states-function` | defined | `Grassroots.VMAT.LocalStates` | `Grassroots/VMAT/Protocols.lean:17` |  |
| `def:protocol` | defined | `Grassroots.VMAT.Protocol` | `Grassroots/VMAT/Protocols.lean:27` |  |
| `def:interleaving` | defined | `Grassroots.VMAT.IsInterleaving` | `Grassroots/VMAT/Protocols.lean:66` |  |
| `def:interaction` | defined | `Grassroots.VMAT.Protocol.Interaction`<br>`Grassroots.VMAT.Protocol.InteractionBetween`<br>`Grassroots.VMAT.Protocol.Interactive` | `Grassroots/VMAT/Protocols.lean:85`<br>`Grassroots/VMAT/Protocols.lean:93`<br>`Grassroots/VMAT/Protocols.lean:103` |  |
| `def:grassroots` | defined | `Grassroots.VMAT.Protocol.Oblivious`<br>`Grassroots.VMAT.Protocol.IsInteractive`<br>`Grassroots.VMAT.Protocol.IsGrassroots` | `Grassroots/VMAT/Protocols.lean:116`<br>`Grassroots/VMAT/Protocols.lean:126`<br>`Grassroots/VMAT/Protocols.lean:133` |  |
| `def:transactions-lsf` | defined | `Grassroots.VMAT.OverLS`<br>`Grassroots.VMAT.restrictTo` | `Grassroots/VMAT/TransactionsBased.lean:20`<br>`Grassroots/VMAT/TransactionsBased.lean:26` |  |
| `def:contained` | defined | `Grassroots.VMAT.Contained` | `Grassroots/VMAT/TransactionsBased.lean:43` |  |
| `def:tb-protocol` | defined | `Grassroots.VMAT.inputProtocol` | `Grassroots/GLP/ProtocolsWithInput.lean:94` | With `I = ∅`. |
| `def:tb-protocol-input` | defined | `Grassroots.VMAT.InputSpec`<br>`Grassroots.VMAT.inputProtocol` | `Grassroots/GLP/ProtocolsWithInput.lean:80`<br>`Grassroots/GLP/ProtocolsWithInput.lean:94` |  |

## The line at the end of each textual proof

- `lem:dglp-live`: Lean: `Grassroots.GLP.original_dglp_image`, `Grassroots.GLP.dglp_progress`, `Grassroots.GLP.dglp_waiting` (clauses without guards; not that each active goal comes to the head of the queue).
- `thm:dglp-implements-glp`: Lean: `Grassroots.GLP.original_dglp_image`, `Grassroots.GLP.dglp_progress`, `Grassroots.GLP.dglp_waiting` (as the lemma).
- `lem:maglp-so-preservation`: Lean: `Grassroots.GLP.original_maglp_so_preservation`, `Grassroots.GLP.guarded_maglp_so_preservation` (guards that are not defined).
- `lem:extension`: Lean: `Grassroots.VMAT.TransSys.extension`.
- `prop:tb-oblivious`: Lean: `Grassroots.VMAT.input_oblivious`.
- `thm:interactive-grassroots`: Lean: `Grassroots.VMAT.input_grassroots`.
