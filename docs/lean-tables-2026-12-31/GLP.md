# GLP, the Lean proof of each statement

Paper: `EShapiro2/GLP-ICLP-2026`, commit `55d68af`.

| Label | Lean proves it | Lean | File | What Lean assumes, or what is by hand |
|---|---|---|---|---|
| `prop:cglp-deduction` | whole | `Grassroots.GLP.original_computation_is_deduction`<br>`Grassroots.GLP.original_solution`<br>`Grassroots.GLP.deduction_with_guards` | `Grassroots/GLP/Original.lean`<br>`Grassroots/GLP/GuardsFacts.lean` | The first two: clauses have no guards; the clauses and the initial goal satisfy SO.  The third: all guards, defined guards too, each guard that succeeds in the run a unit clause.  A logical consequence is a derivation by the clauses (`Grassroots.GLP.Proves`). |
| `prop:so-preservation` | whole | `Grassroots.GLP.original_so_preservation` | `Grassroots/GLP/Original.lean` | Clauses have no guards; the clauses and the initial goal satisfy SO. |
| `prop:glp-monotonicity` | whole | `Grassroots.GLP.original_monotonicity` | `Grassroots/GLP/Original.lean` | Clauses have no guards.  With guards it is by hand. |
| `cor:so-guards` | in part | `Grassroots.GLP.guarded_so_preservation` | `Grassroots/GLP/Guards.lean` | Proved for guards that are not defined.  Defined guards are by hand. |
| `prop:maglp-so-preservation` | whole | `Grassroots.GLP.original_maglp_so_preservation`<br>`Grassroots.GLP.guarded_maglp_so_preservation` | `Grassroots/GLP/OriginalMaGLP.lean`<br>`Grassroots/GLP/GuardsMaGLP.lean` | The first: clauses have no guards.  The second: guards that are not defined.  Defined guards are by hand. |
| `prop:maglp-deduction` | whole | `Grassroots.GLP.original_maglp_deduction`<br>`Grassroots.GLP.original_maglp_solution`<br>`Grassroots.GLP.maglp_deduction_with_guards` | `Grassroots/GLP/OriginalMaGLP.lean`<br>`Grassroots/GLP/GuardsMaGLP.lean` | The first two: clauses have no guards, and satisfy SO.  The third: all guards, defined guards too. |
| `theorem:maGLP-grassroots` | no |  |  | By hand.  The theorem that its proof uses, `theorem:interactive-grassroots`, is in Lean. |
| `corollary:social-graph-grassroots` | no |  |  | By hand. |
| `lemma:extension` | whole | `Grassroots.VMAT.TransSys.extension` | `Grassroots/VMAT/TransitionSystems.lean` |  |
| `proposition:oblivious` | whole | `Grassroots.VMAT.partial_oblivious` | `Grassroots/GLP/ProtocolsWithInput.lean` | “Spanning”: the class has a transaction with a participant in `P` and a transaction with one in `P′`. |
| `proposition:oblivious-input` | whole | `Grassroots.VMAT.input_oblivious` | `Grassroots/GLP/ProtocolsWithInput.lean` | “Spanning”: the class has a transaction with a participant in `P` and a transaction with one in `P′`. |
| `theorem:interactive-grassroots` | whole | `Grassroots.VMAT.input_grassroots` | `Grassroots/GLP/ProtocolsWithInput.lean` |  |
| `prop:lp-deduction` | no |  |  | By hand. |
| `def:glp-variables` | defined | `Grassroots.GLP.Var`<br>`Grassroots.GLP.Var.mate` | `Grassroots/GLP/Terms.lean`<br>`Grassroots/GLP/OriginalMaGLP.lean` |  |
| `def:so-invariant` | defined | `Grassroots.GLP.Clause.SO`<br>`Grassroots.GLP.GoalSO` | `Grassroots/GLP/Semantics.lean` |  |
| `def:glp-program` | in part | `Grassroots.GLP.Clause`<br>`Grassroots.GLP.Clause.SO` | `Grassroots/GLP/Semantics.lean` | Lean asks of a clause SO, and not that the pair of each variable occurs.  So the theorems hold of more programs. |
| `def:ts` | defined | `Grassroots.VMAT.TransSys`<br>`Grassroots.VMAT.TransSys.IsRun`<br>`Grassroots.VMAT.TransSys.Safe`<br>`Grassroots.VMAT.TransSys.Live`<br>`Grassroots.VMAT.TransSys.Correct` | `Grassroots/VMAT/TransitionSystems.lean` |  |
| `def:writers-assignment` | defined | `Grassroots.GLP.Asg`<br>`Grassroots.GLP.AcyclicV`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/Terms.lean`<br>`Grassroots/GLP/Deduction.lean` | The pair completion is a solution of the assignments. |
| `def:glp-renaming` | defined | `Grassroots.GLP.renV`<br>`Grassroots.GLP.Fresh` | `Grassroots/GLP/Semantics.lean` |  |
| `def:writer-mgu` | in part | `Grassroots.GLP.tmatch_unifies`<br>`Grassroots.GLP.tmatch_most_general` | `Grassroots/GLP/Terms.lean` | The term matching gives a writer mgu.  The theorems assume that each writer occurs once in the goal and the head together.  By hand: if the term matching fails or suspends, there is no writer mgu. |
| `def:glp-reduction` | defined | `Grassroots.GLP.tmatch`<br>`Grassroots.GLP.OReduce` | `Grassroots/GLP/Terms.lean`<br>`Grassroots/GLP/Original.lean` | The reduction is a part of `OReduce`. |
| `def:goal-identity` | no |  |  | Lean has no identifiers of goals. |
| `def:cglp-ts` | in part | `Grassroots.GLP.OReduce`<br>`Grassroots.GLP.Communicate`<br>`Grassroots.GLP.OReach` | `Grassroots/GLP/Original.lean`<br>`Grassroots/GLP/Semantics.lean` | Not in Lean: the identifiers and `∼`.  The rule is that of the paper with `comp = false`. |
| `def:cglp-proper-run` | defined | `Grassroots.GLP.OReach`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/Original.lean`<br>`Grassroots/GLP/Deduction.lean` | `σₙ⋆` is a solution of the assignments. |
| `def:guarded-clause` | defined | `Grassroots.GLP.FClause` | `Grassroots/GLP/GuardsFacts.lean` |  |
| `def:ground-guarded` | defined | `Grassroots.GLP.GClause` | `Grassroots/GLP/Guards.lean` | The ground-guarded writers of a clause are a part of `GClause`. |
| `def:guarded-srsw` | in part | `Grassroots.GLP.GClause.SO` | `Grassroots/GLP/Guards.lean` | Its first condition, for clauses with no defined guard. |
| `def:guarded-reduction` | defined | `Grassroots.GLP.FReduce`<br>`Grassroots.GLP.GReduce` | `Grassroots/GLP/GuardsFacts.lean`<br>`Grassroots/GLP/Guards.lean` | `FReduce` has all guards, `GReduce` the guards that are not defined. |
| `def:transaction` | defined | `Grassroots.VMAT.MTrans`<br>`Grassroots.VMAT.ConfigOver` | `Grassroots/VMAT/Transactions.lean` |  |
| `def:mts` | defined | `Grassroots.VMAT.IsMultiagent` | `Grassroots/VMAT/Closure.lean` |  |
| `def:closure` | defined | `Grassroots.VMAT.closure`<br>`Grassroots.VMAT.closureSet`<br>`Grassroots.VMAT.relClosure` | `Grassroots/VMAT/Closure.lean` |  |
| `def:tbmts` | defined | `Grassroots.VMAT.inputSys` | `Grassroots/GLP/ProtocolsWithInput.lean` | With `I = ∅`. |
| `def:agent-variables` | in part | `Grassroots.GLP.MA` | `Grassroots/GLP/OriginalMaGLP.lean` | Lean has no `V_p`: a fresh variable is one that is new to the run. |
| `definition:maGLP` | in part | `Grassroots.GLP.MA`<br>`Grassroots.GLP.AStep`<br>`Grassroots.GLP.AReach` | `Grassroots/GLP/OriginalMaGLP.lean` | Not in Lean: `∼`, and in Input the condition that `T` is of the type of `X`. |
| `def:maglp-proper-run` | defined | `Grassroots.GLP.goalsOf`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/OriginalMaGLP.lean`<br>`Grassroots/GLP/Deduction.lean` |  |
| `definition:maglp-protocol` | no |  |  |  |
| `definition:uses-cold-calls` | no |  |  |  |
| `definition:local-states-function` | defined | `Grassroots.VMAT.LocalStates` | `Grassroots/VMAT/Protocols.lean` |  |
| `definition:protocol` | defined | `Grassroots.VMAT.Protocol` | `Grassroots/VMAT/Protocols.lean` |  |
| `def:interleaving` | defined | `Grassroots.VMAT.IsInterleaving` | `Grassroots/VMAT/Protocols.lean` |  |
| `definition:interaction` | defined | `Grassroots.VMAT.Protocol.Interaction`<br>`Grassroots.VMAT.Protocol.InteractionBetween`<br>`Grassroots.VMAT.Protocol.Interactive` | `Grassroots/VMAT/Protocols.lean` |  |
| `definition:grassroots` | defined | `Grassroots.VMAT.Protocol.Oblivious`<br>`Grassroots.VMAT.Protocol.IsInteractive`<br>`Grassroots.VMAT.Protocol.IsGrassroots` | `Grassroots/VMAT/Protocols.lean` |  |
| `definition:transactions-lsf` | defined | `Grassroots.VMAT.OverLS`<br>`Grassroots.VMAT.restrictTo` | `Grassroots/VMAT/TransactionsBased.lean` |  |
| `definition:contained` | defined | `Grassroots.VMAT.Contained` | `Grassroots/VMAT/TransactionsBased.lean` |  |
| `definition:tb-protocol` | defined | `Grassroots.VMAT.inputProtocol` | `Grassroots/GLP/ProtocolsWithInput.lean` | With `I = ∅`. |
| `definition:tb-protocol-input` | defined | `Grassroots.VMAT.InputSpec`<br>`Grassroots.VMAT.inputProtocol` | `Grassroots/GLP/ProtocolsWithInput.lean` |  |
| `def:lp-syntax` | no |  |  |  |
| `def:lp-reduction` | no |  |  |  |
| `def:lp-ts` | no |  |  |  |
| `def:proper-run` | no |  |  |  |
| `def:term-matching` | defined | `Grassroots.GLP.tmatch` | `Grassroots/GLP/Terms.lean` |  |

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
