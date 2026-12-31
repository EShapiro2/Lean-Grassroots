# IGLP, the Lean proof of each statement

Paper: `EShapiro2/CGLP`, commit `681e572`.

| Label | Lean proves it | Lean | File | What Lean assumes, or what is by hand |
|---|---|---|---|---|
| `lem:dglp-live` | in part | `Grassroots.GLP.original_dglp_image`<br>`Grassroots.GLP.dglp_progress`<br>`Grassroots.GLP.dglp_waiting` | `Grassroots/GLP/OriginalDGLP.lean`<br>`Grassroots/GLP/DGLP.lean` | Clauses have no guards.  Image is proved for acyclic runs: the goals are the same, and the assignments are to the same readers, with some values in the place of their readers (`Grassroots.GLP.Unf`).  Of Liveness: a goal at the head of the queue has a transition, and no suspended or failed goal can be reduced.  By hand: each goal of the queue comes to its head, and guards. |
| `thm:dglp-implements-glp` | in part | `Grassroots.GLP.original_dglp_image`<br>`Grassroots.GLP.dglp_progress`<br>`Grassroots.GLP.dglp_waiting` | `Grassroots/GLP/OriginalDGLP.lean`<br>`Grassroots/GLP/DGLP.lean` | As `lem:dglp-live`. |
| `cor:bounded-tail` | no |  |  | By hand. |
| `lem:maglp-so-preservation` | whole | `Grassroots.GLP.original_maglp_so_preservation`<br>`Grassroots.GLP.guarded_maglp_so_preservation` | `Grassroots/GLP/OriginalMaGLP.lean`<br>`Grassroots/GLP/GuardsMaGLP.lean` | The first: clauses have no guards.  The second: guards that are not defined.  Defined guards are by hand. |
| `lem:both-ends` | no |  |  | By hand. |
| `lem:madglp-images` | no |  |  | By hand. |
| `lem:madglp-delivery` | no |  |  | By hand. |
| `lem:madglp-live` | no |  |  | By hand.  Nothing of madGLP is in Lean, its definitions too. |
| `thm:madglp-implements-maglp` | no |  |  | By hand. |
| `cor:global-links-correct` | no |  |  | By hand. |
| `thm:madglp-grassroots` | no |  |  | By hand.  The theorem that its proof uses, `thm:interactive-grassroots`, is in Lean. |
| `lem:extension` | whole | `Grassroots.VMAT.TransSys.extension` | `Grassroots/VMAT/TransitionSystems.lean` |  |
| `prop:tb-oblivious` | whole | `Grassroots.VMAT.input_oblivious` | `Grassroots/GLP/ProtocolsWithInput.lean` | “Spanning”: the class has a transaction with a participant in `P` and a transaction with one in `P′`. |
| `thm:interactive-grassroots` | whole | `Grassroots.VMAT.input_grassroots` | `Grassroots/GLP/ProtocolsWithInput.lean` |  |
| `def:glp-variables` | defined | `Grassroots.GLP.Var`<br>`Grassroots.GLP.Var.mate` | `Grassroots/GLP/Terms.lean`<br>`Grassroots/GLP/OriginalMaGLP.lean` |  |
| `def:so-invariant` | defined | `Grassroots.GLP.Clause.SO`<br>`Grassroots.GLP.GoalSO` | `Grassroots/GLP/Semantics.lean` |  |
| `def:glp-program` | in part | `Grassroots.GLP.Clause`<br>`Grassroots.GLP.Clause.SO` | `Grassroots/GLP/Semantics.lean` | Lean asks of a clause SO, and not that the pair of each variable occurs.  So the theorems hold of more programs. |
| `def:writers-assignment` | defined | `Grassroots.GLP.Asg`<br>`Grassroots.GLP.AcyclicV`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/Terms.lean`<br>`Grassroots/GLP/Deduction.lean` | The pair completion is a solution of the assignments. |
| `def:glp-renaming` | defined | `Grassroots.GLP.renV`<br>`Grassroots.GLP.Fresh` | `Grassroots/GLP/Semantics.lean` |  |
| `def:writer-mgu` | in part | `Grassroots.GLP.tmatch_unifies`<br>`Grassroots.GLP.tmatch_most_general` | `Grassroots/GLP/Terms.lean` | The term matching gives a writer mgu.  The theorems assume that each writer occurs once in the goal and the head together.  By hand: if the term matching fails or suspends, there is no writer mgu. |
| `def:term-matching` | defined | `Grassroots.GLP.tmatch` | `Grassroots/GLP/Terms.lean` |  |
| `def:glp-reduction` | defined | `Grassroots.GLP.tmatch`<br>`Grassroots.GLP.OReduce`<br>`Grassroots.GLP.FReduce` | `Grassroots/GLP/Terms.lean`<br>`Grassroots/GLP/Original.lean`<br>`Grassroots/GLP/GuardsFacts.lean` | `FReduce` has the guards. |
| `def:guarded-clause` | defined | `Grassroots.GLP.FClause` | `Grassroots/GLP/GuardsFacts.lean` |  |
| `def:goal-identity` | no |  |  | Lean has no identifiers of goals. |
| `def:cglp-ts` | in part | `Grassroots.GLP.OReduce`<br>`Grassroots.GLP.Communicate`<br>`Grassroots.GLP.OReach` | `Grassroots/GLP/Original.lean`<br>`Grassroots/GLP/Semantics.lean` | Not in Lean: the identifiers and `∼`.  The rule is that of the paper with `comp = false`. |
| `def:proper-run` | defined | `Grassroots.GLP.OReach`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/Original.lean`<br>`Grassroots/GLP/Deduction.lean` | `σₙ⋆` is a solution of the assignments. |
| `def:reduction-suspend-fail` | in part | `Grassroots.GLP.suspension` | `Grassroots/GLP/DGLP.lean` | Clauses have no guards. |
| `def:reactivation-set` | in part | `Grassroots.GLP.DStep` | `Grassroots/GLP/DGLP.lean` | It is a part of `DStep`.  Clauses have no guards. |
| `def:ts-basic` | defined | `Grassroots.VMAT.TransSys`<br>`Grassroots.VMAT.TransSys.IsRun`<br>`Grassroots.VMAT.TransSys.Safe`<br>`Grassroots.VMAT.TransSys.Live`<br>`Grassroots.VMAT.TransSys.Correct` | `Grassroots/VMAT/TransitionSystems.lean` |  |
| `def:implementation` | no |  |  |  |
| `def:implementation-properties` | no |  |  |  |
| `def:dglp-configuration` | defined | `Grassroots.GLP.DConf` | `Grassroots/GLP/DGLP.lean` |  |
| `def:dglp-ts` | in part | `Grassroots.GLP.DStep`<br>`Grassroots.GLP.DReach` | `Grassroots/GLP/DGLP.lean` | Clauses have no guards.  Lean has no identifiers. |
| `def:dglp-sigma` | in part | `Grassroots.GLP.DConf.toC` | `Grassroots/GLP/DGLP.lean` | The goals are those of the paper.  The assignments are to the same readers, with their values not yet put in the place of the readers of the same step. |
| `def:bounded-tail` | no |  |  |  |
| `def:transaction` | defined | `Grassroots.VMAT.MTrans`<br>`Grassroots.VMAT.ConfigOver` | `Grassroots/VMAT/Transactions.lean` |  |
| `def:mts` | defined | `Grassroots.VMAT.IsMultiagent` | `Grassroots/VMAT/Closure.lean` |  |
| `def:closure` | defined | `Grassroots.VMAT.closure`<br>`Grassroots.VMAT.closureSet`<br>`Grassroots.VMAT.relClosure` | `Grassroots/VMAT/Closure.lean` |  |
| `def:tbmts` | defined | `Grassroots.VMAT.inputSys` | `Grassroots/GLP/ProtocolsWithInput.lean` | With `I = ∅`. |
| `def:agent-variables` | in part | `Grassroots.GLP.MA` | `Grassroots/GLP/OriginalMaGLP.lean` | Lean has no `V_p`: a fresh variable is one that is new to the run. |
| `definition:maGLP` | in part | `Grassroots.GLP.MA`<br>`Grassroots.GLP.AStep`<br>`Grassroots.GLP.AReach` | `Grassroots/GLP/OriginalMaGLP.lean` | Not in Lean: `∼`, and in Input the condition that `T` is of the type of `X`. |
| `def:maglp-proper-run` | defined | `Grassroots.GLP.goalsOf`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/OriginalMaGLP.lean`<br>`Grassroots/GLP/Deduction.lean` |  |
| `def:local-states-function` | defined | `Grassroots.VMAT.LocalStates` | `Grassroots/VMAT/Protocols.lean` |  |
| `def:protocol` | defined | `Grassroots.VMAT.Protocol` | `Grassroots/VMAT/Protocols.lean` |  |
| `def:interleaving` | defined | `Grassroots.VMAT.IsInterleaving` | `Grassroots/VMAT/Protocols.lean` |  |
| `def:interaction` | defined | `Grassroots.VMAT.Protocol.Interaction`<br>`Grassroots.VMAT.Protocol.InteractionBetween`<br>`Grassroots.VMAT.Protocol.Interactive` | `Grassroots/VMAT/Protocols.lean` |  |
| `def:grassroots` | defined | `Grassroots.VMAT.Protocol.Oblivious`<br>`Grassroots.VMAT.Protocol.IsInteractive`<br>`Grassroots.VMAT.Protocol.IsGrassroots` | `Grassroots/VMAT/Protocols.lean` |  |
| `def:transactions-lsf` | defined | `Grassroots.VMAT.OverLS`<br>`Grassroots.VMAT.restrictTo` | `Grassroots/VMAT/TransactionsBased.lean` |  |
| `def:contained` | defined | `Grassroots.VMAT.Contained` | `Grassroots/VMAT/TransactionsBased.lean` |  |
| `def:tb-protocol` | defined | `Grassroots.VMAT.inputProtocol` | `Grassroots/GLP/ProtocolsWithInput.lean` | With `I = ∅`. |
| `def:tb-protocol-input` | defined | `Grassroots.VMAT.InputSpec`<br>`Grassroots.VMAT.inputProtocol` | `Grassroots/GLP/ProtocolsWithInput.lean` |  |

## The line at the end of each textual proof

- `lem:dglp-live`: Lean: `Grassroots.GLP.original_dglp_image`, `Grassroots.GLP.dglp_progress`, `Grassroots.GLP.dglp_waiting` (clauses without guards; not that each active goal comes to the head of the queue).
- `thm:dglp-implements-glp`: Lean: `Grassroots.GLP.original_dglp_image`, `Grassroots.GLP.dglp_progress`, `Grassroots.GLP.dglp_waiting` (as the lemma).
- `lem:maglp-so-preservation`: Lean: `Grassroots.GLP.original_maglp_so_preservation`, `Grassroots.GLP.guarded_maglp_so_preservation` (guards that are not defined).
- `lem:extension`: Lean: `Grassroots.VMAT.TransSys.extension`.
- `prop:tb-oblivious`: Lean: `Grassroots.VMAT.input_oblivious`.
- `thm:interactive-grassroots`: Lean: `Grassroots.VMAT.input_grassroots`.
