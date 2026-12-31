# GLP, the Lean proof of each statement

Paper: `EShapiro2/GLP-ICLP-2026`, commit `62bc5af`.

The number after each file is the line of the name.

| Label | Lean proves it | Lean | File | What Lean assumes, or what is by hand |
|---|---|---|---|---|
| `prop:cglp-deduction` | whole | `Grassroots.GLP.original_computation_is_deduction`<br>`Grassroots.GLP.original_solution`<br>`Grassroots.GLP.deduction_with_guards` | `Grassroots/GLP/Original.lean:728`<br>`Grassroots/GLP/Original.lean:737`<br>`Grassroots/GLP/GuardsFacts.lean:275` | The first two: clauses have no guards; the clauses and the initial goal satisfy SO.  The third: all guards, defined guards too, each guard that succeeds in the run a unit clause.  A logical consequence is a derivation by the clauses (`Grassroots.GLP.Proves`). |
| `prop:so-preservation` | whole | `Grassroots.GLP.original_so_preservation` | `Grassroots/GLP/Original.lean:718` | Clauses have no guards; the clauses and the initial goal satisfy SO. |
| `prop:glp-monotonicity` | whole | `Grassroots.GLP.original_monotonicity` | `Grassroots/GLP/Original.lean:820` | Clauses have no guards.  With guards it is by hand. |
| `cor:so-guards` | in part | `Grassroots.GLP.guarded_so_preservation` | `Grassroots/GLP/Guards.lean:484` | Proved for guards that are not defined.  Defined guards are by hand. |
| `prop:maglp-so-preservation` | whole | `Grassroots.GLP.original_maglp_so_preservation`<br>`Grassroots.GLP.guarded_maglp_so_preservation` | `Grassroots/GLP/OriginalMaGLP.lean:957`<br>`Grassroots/GLP/GuardsMaGLP.lean:33` | The first: clauses have no guards.  The second: guards that are not defined.  Defined guards are by hand. |
| `prop:maglp-deduction` | whole | `Grassroots.GLP.original_maglp_deduction`<br>`Grassroots.GLP.original_maglp_solution`<br>`Grassroots.GLP.maglp_deduction_with_guards` | `Grassroots/GLP/OriginalMaGLP.lean:1072`<br>`Grassroots/GLP/OriginalMaGLP.lean:1090`<br>`Grassroots/GLP/GuardsMaGLP.lean:152` | The first two: clauses have no guards, and satisfy SO.  The third: all guards, defined guards too. |
| `theorem:maGLP-grassroots` | no |  |  | By hand.  The theorem that its proof uses, `theorem:interactive-grassroots`, is in Lean. |
| `corollary:social-graph-grassroots` | no |  |  | By hand. |
| `lemma:extension` | whole | `Grassroots.VMAT.TransSys.extension` | `Grassroots/VMAT/TransitionSystems.lean:140` |  |
| `proposition:oblivious` | whole | `Grassroots.VMAT.partial_oblivious` | `Grassroots/GLP/ProtocolsWithInput.lean:231` | “Spanning”: the class has a transaction with a participant in `P` and a transaction with one in `P′`. |
| `proposition:oblivious-input` | whole | `Grassroots.VMAT.input_oblivious` | `Grassroots/GLP/ProtocolsWithInput.lean:125` | “Spanning”: the class has a transaction with a participant in `P` and a transaction with one in `P′`. |
| `theorem:interactive-grassroots` | whole | `Grassroots.VMAT.input_grassroots` | `Grassroots/GLP/ProtocolsWithInput.lean:244` |  |
| `prop:lp-deduction` | no |  |  | By hand. |
| `def:glp-variables` | defined | `Grassroots.GLP.Var`<br>`Grassroots.GLP.Var.mate` | `Grassroots/GLP/Terms.lean:12`<br>`Grassroots/GLP/OriginalMaGLP.lean:504` |  |
| `def:so-invariant` | defined | `Grassroots.GLP.Clause.SO`<br>`Grassroots.GLP.GoalSO` | `Grassroots/GLP/Semantics.lean:36`<br>`Grassroots/GLP/Semantics.lean:40` |  |
| `def:glp-program` | in part | `Grassroots.GLP.Clause`<br>`Grassroots.GLP.Clause.SO` | `Grassroots/GLP/Semantics.lean:15`<br>`Grassroots/GLP/Semantics.lean:36` | Lean asks of a clause SO, and not that the pair of each variable occurs.  So the theorems hold of more programs. |
| `def:ts` | defined | `Grassroots.VMAT.TransSys`<br>`Grassroots.VMAT.TransSys.IsRun`<br>`Grassroots.VMAT.TransSys.Safe`<br>`Grassroots.VMAT.TransSys.Live`<br>`Grassroots.VMAT.TransSys.Correct` | `Grassroots/VMAT/TransitionSystems.lean:27`<br>`Grassroots/VMAT/TransitionSystems.lean:57`<br>`Grassroots/VMAT/TransitionSystems.lean:61`<br>`Grassroots/VMAT/TransitionSystems.lean:76`<br>`Grassroots/VMAT/TransitionSystems.lean:82` |  |
| `def:writers-assignment` | defined | `Grassroots.GLP.Asg`<br>`Grassroots.GLP.AcyclicV`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/Terms.lean:57`<br>`Grassroots/GLP/Deduction.lean:456`<br>`Grassroots/GLP/Deduction.lean:249` | The pair completion is a solution of the assignments. |
| `def:glp-renaming` | defined | `Grassroots.GLP.renV`<br>`Grassroots.GLP.Fresh` | `Grassroots/GLP/Semantics.lean:23`<br>`Grassroots/GLP/Semantics.lean:52` |  |
| `def:writer-mgu` | in part | `Grassroots.GLP.tmatch_unifies`<br>`Grassroots.GLP.tmatch_most_general` | `Grassroots/GLP/Terms.lean:378`<br>`Grassroots/GLP/Terms.lean:420` | The term matching gives a writer mgu.  The theorems assume that each writer occurs once in the goal and the head together.  By hand: if the term matching fails or suspends, there is no writer mgu. |
| `def:glp-reduction` | defined | `Grassroots.GLP.tmatch`<br>`Grassroots.GLP.OReduce` | `Grassroots/GLP/Terms.lean:97`<br>`Grassroots/GLP/Original.lean:29` | The reduction is a part of `OReduce`. |
| `def:goal-identity` | no |  |  | Lean has no identifiers of goals. |
| `def:cglp-ts` | in part | `Grassroots.GLP.OReduce`<br>`Grassroots.GLP.Communicate`<br>`Grassroots.GLP.OReach` | `Grassroots/GLP/Original.lean:29`<br>`Grassroots/GLP/Semantics.lean:77`<br>`Grassroots/GLP/Original.lean:48` | Not in Lean: the identifiers and `∼`.  The rule is that of the paper with `comp = false`. |
| `def:cglp-proper-run` | defined | `Grassroots.GLP.OReach`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/Original.lean:48`<br>`Grassroots/GLP/Deduction.lean:249` | `σₙ⋆` is a solution of the assignments. |
| `def:guarded-clause` | defined | `Grassroots.GLP.FClause` | `Grassroots/GLP/GuardsFacts.lean:15` |  |
| `def:ground-guarded` | defined | `Grassroots.GLP.GClause` | `Grassroots/GLP/Guards.lean:16` | The ground-guarded writers of a clause are a part of `GClause`. |
| `def:guarded-srsw` | in part | `Grassroots.GLP.GClause.SO` | `Grassroots/GLP/Guards.lean:37` | Its first condition, for clauses with no defined guard. |
| `def:guarded-reduction` | defined | `Grassroots.GLP.FReduce`<br>`Grassroots.GLP.GReduce` | `Grassroots/GLP/GuardsFacts.lean:51`<br>`Grassroots/GLP/Guards.lean:41` | `FReduce` has all guards, `GReduce` the guards that are not defined. |
| `def:transaction` | defined | `Grassroots.VMAT.MTrans`<br>`Grassroots.VMAT.ConfigOver` | `Grassroots/VMAT/Transactions.lean:29`<br>`Grassroots/VMAT/Transactions.lean:23` |  |
| `def:mts` | defined | `Grassroots.VMAT.IsMultiagent` | `Grassroots/VMAT/Closure.lean:19` |  |
| `def:closure` | defined | `Grassroots.VMAT.closure`<br>`Grassroots.VMAT.closureSet`<br>`Grassroots.VMAT.relClosure` | `Grassroots/VMAT/Closure.lean:32`<br>`Grassroots/VMAT/Closure.lean:39`<br>`Grassroots/VMAT/Closure.lean:45` |  |
| `def:tbmts` | defined | `Grassroots.VMAT.inputSys` | `Grassroots/GLP/ProtocolsWithInput.lean:38` | With `I = ∅`. |
| `def:agent-variables` | in part | `Grassroots.GLP.MA` | `Grassroots/GLP/OriginalMaGLP.lean:461` | Lean has no `V_p`: a fresh variable is one that is new to the run. |
| `definition:maGLP` | in part | `Grassroots.GLP.MA`<br>`Grassroots.GLP.AStep`<br>`Grassroots.GLP.AReach` | `Grassroots/GLP/OriginalMaGLP.lean:461`<br>`Grassroots/GLP/OriginalMaGLP.lean:525`<br>`Grassroots/GLP/OriginalMaGLP.lean:563` | Not in Lean: `∼`, and in Input the condition that `T` is of the type of `X`. |
| `def:maglp-proper-run` | defined | `Grassroots.GLP.goalsOf`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/OriginalMaGLP.lean:477`<br>`Grassroots/GLP/Deduction.lean:249` |  |
| `definition:maglp-protocol` | no |  |  |  |
| `definition:uses-cold-calls` | no |  |  |  |
| `definition:local-states-function` | defined | `Grassroots.VMAT.LocalStates` | `Grassroots/VMAT/Protocols.lean:17` |  |
| `definition:protocol` | defined | `Grassroots.VMAT.Protocol` | `Grassroots/VMAT/Protocols.lean:27` |  |
| `def:interleaving` | defined | `Grassroots.VMAT.IsInterleaving` | `Grassroots/VMAT/Protocols.lean:66` |  |
| `definition:interaction` | defined | `Grassroots.VMAT.Protocol.Interaction`<br>`Grassroots.VMAT.Protocol.InteractionBetween`<br>`Grassroots.VMAT.Protocol.Interactive` | `Grassroots/VMAT/Protocols.lean:85`<br>`Grassroots/VMAT/Protocols.lean:93`<br>`Grassroots/VMAT/Protocols.lean:103` |  |
| `definition:grassroots` | defined | `Grassroots.VMAT.Protocol.Oblivious`<br>`Grassroots.VMAT.Protocol.IsInteractive`<br>`Grassroots.VMAT.Protocol.IsGrassroots` | `Grassroots/VMAT/Protocols.lean:116`<br>`Grassroots/VMAT/Protocols.lean:126`<br>`Grassroots/VMAT/Protocols.lean:133` |  |
| `definition:transactions-lsf` | defined | `Grassroots.VMAT.OverLS`<br>`Grassroots.VMAT.restrictTo` | `Grassroots/VMAT/TransactionsBased.lean:20`<br>`Grassroots/VMAT/TransactionsBased.lean:26` |  |
| `definition:contained` | defined | `Grassroots.VMAT.Contained` | `Grassroots/VMAT/TransactionsBased.lean:43` |  |
| `definition:tb-protocol` | defined | `Grassroots.VMAT.inputProtocol` | `Grassroots/GLP/ProtocolsWithInput.lean:94` | With `I = ∅`. |
| `definition:tb-protocol-input` | defined | `Grassroots.VMAT.InputSpec`<br>`Grassroots.VMAT.inputProtocol` | `Grassroots/GLP/ProtocolsWithInput.lean:80`<br>`Grassroots/GLP/ProtocolsWithInput.lean:94` |  |
| `def:lp-syntax` | no |  |  |  |
| `def:lp-reduction` | no |  |  |  |
| `def:lp-ts` | no |  |  |  |
| `def:proper-run` | no |  |  |  |
| `def:term-matching` | defined | `Grassroots.GLP.tmatch` | `Grassroots/GLP/Terms.lean:97` |  |

## The line at the end of each textual proof

- `prop:cglp-deduction`: Lean: `Grassroots.GLP.original_computation_is_deduction`, `Grassroots.GLP.original_solution`, `Grassroots.GLP.deduction_with_guards`.
- `prop:so-preservation`: Lean: `Grassroots.GLP.original_so_preservation` (clauses without guards).
- `prop:glp-monotonicity`: Lean: `Grassroots.GLP.original_monotonicity` (clauses without guards).
- `cor:so-guards`: Lean: `Grassroots.GLP.guarded_so_preservation` (guards that are not defined).
- `prop:maglp-so-preservation`: Lean: `Grassroots.GLP.original_maglp_so_preservation`, `Grassroots.GLP.guarded_maglp_so_preservation` (guards that are not defined).
- `prop:maglp-deduction`: Lean: `Grassroots.GLP.original_maglp_deduction`, `Grassroots.GLP.original_maglp_solution`, `Grassroots.GLP.maglp_deduction_with_guards`.
- `lemma:extension`: Lean: `Grassroots.VMAT.TransSys.extension`.
- `proposition:oblivious`: Lean: `Grassroots.VMAT.partial_oblivious`.
- `proposition:oblivious-input`: Lean: `Grassroots.VMAT.input_oblivious`.
- `theorem:interactive-grassroots`: Lean: `Grassroots.VMAT.input_grassroots`.
