# TGLP, the Lean proof of each statement

Paper: `EShapiro2/Moded-Types`, commit `10f9cf6`.

The number after each file is the line of the name.

TGLP gets the names with no link for now.

| Label | Lean proves it | Lean | File | What Lean assumes, or what is by hand |
|---|---|---|---|---|
| `prop:so-preservation` | whole | `Grassroots.GLP.original_so_preservation` | `Grassroots/GLP/Original.lean:718` | Clauses have no guards; the clauses and the initial goal satisfy SO. |
| `prop:glp-monotonicity` | whole | `Grassroots.GLP.original_monotonicity` | `Grassroots/GLP/Original.lean:820` | Clauses have no guards.  With guards it is by hand. |
| `prop:glp-deduction` | whole | `Grassroots.GLP.original_computation_is_deduction`<br>`Grassroots.GLP.original_solution`<br>`Grassroots.GLP.deduction_with_guards` | `Grassroots/GLP/Original.lean:728`<br>`Grassroots/GLP/Original.lean:737`<br>`Grassroots/GLP/GuardsFacts.lean:275` | The first two: clauses have no guards; the clauses and the initial goal satisfy SO.  The third: all guards, defined guards too, each guard that succeeds in the run a unit clause.  A logical consequence is a derivation by the clauses (`Grassroots.GLP.Proves`). |
| `thm:soundness` | in part | `Grassroots.GLP.original_soundness_subtyping`<br>`Grassroots.GLP.guarded_soundness` | `Grassroots/GLP/TypingOriginal.lean:29`<br>`Grassroots/GLP/TypingGuards.lean:296` | The first: clauses have no guards.  The second: guards that are not defined.  By hand: defined guards, the wildcard, `MutualRef(X)`, and that the automaton and `<:` satisfy `TypeSys`.  Condition 4 is assumed; `Grassroots.GLP.Faults.subtyping_unsound` is the example without it. |
| `prop:input-coverage` | no |  |  | By hand. |
| `lem:parametricity` | no |  |  | By hand. |
| `prop:opaque-activation` | no |  |  | By hand. |
| `prop:lp-deduction` | no |  |  | By hand. |
| `def:glp-variables` | defined | `Grassroots.GLP.Var`<br>`Grassroots.GLP.Var.mate` | `Grassroots/GLP/Terms.lean:12`<br>`Grassroots/GLP/OriginalMaGLP.lean:504` |  |
| `def:so-invariant` | defined | `Grassroots.GLP.Clause.SO`<br>`Grassroots.GLP.GoalSO` | `Grassroots/GLP/Semantics.lean:36`<br>`Grassroots/GLP/Semantics.lean:40` |  |
| `def:glp-program` | in part | `Grassroots.GLP.Clause`<br>`Grassroots.GLP.Clause.SO` | `Grassroots/GLP/Semantics.lean:15`<br>`Grassroots/GLP/Semantics.lean:36` | Lean asks of a clause SO, and not that the pair of each variable occurs.  So the theorems hold of more programs. |
| `def:writers-assignment` | defined | `Grassroots.GLP.Asg`<br>`Grassroots.GLP.AcyclicV`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/Terms.lean:57`<br>`Grassroots/GLP/Deduction.lean:456`<br>`Grassroots/GLP/Deduction.lean:249` | The pair completion is a solution of the assignments. |
| `def:glp-renaming` | defined | `Grassroots.GLP.renV`<br>`Grassroots.GLP.Fresh` | `Grassroots/GLP/Semantics.lean:23`<br>`Grassroots/GLP/Semantics.lean:52` |  |
| `def:writer-mgu` | in part | `Grassroots.GLP.tmatch_unifies`<br>`Grassroots.GLP.tmatch_most_general` | `Grassroots/GLP/Terms.lean:378`<br>`Grassroots/GLP/Terms.lean:420` | The term matching gives a writer mgu.  The theorems assume that each writer occurs once in the goal and the head together.  By hand: if the term matching fails or suspends, there is no writer mgu. |
| `definition:GLP-goal-clause-reduction` | defined | `Grassroots.GLP.tmatch`<br>`Grassroots.GLP.OReduce` | `Grassroots/GLP/Terms.lean:97`<br>`Grassroots/GLP/Original.lean:29` | The reduction is a part of `OReduce`. |
| `def:cglp-ts` | in part | `Grassroots.GLP.OReduce`<br>`Grassroots.GLP.Communicate`<br>`Grassroots.GLP.OReach` | `Grassroots/GLP/Original.lean:29`<br>`Grassroots/GLP/Semantics.lean:77`<br>`Grassroots/GLP/Original.lean:48` | Not in Lean: the identifiers and `∼`.  The rule is that of the paper with `comp = false`. |
| `def:cglp-run-outcome` | defined | `Grassroots.GLP.OReach`<br>`Grassroots.GLP.Solves` | `Grassroots/GLP/Original.lean:48`<br>`Grassroots/GLP/Deduction.lean:249` | `σₙ⋆` is a solution of the assignments. |
| `def:term-matching` | defined | `Grassroots.GLP.tmatch` | `Grassroots/GLP/Terms.lean:97` |  |
| `def:type-automaton` | in part | `Grassroots.GLP.TypeSys` | `Grassroots/GLP/Typing.lean:16` | Lean has the type automaton as any system with the conditions of `Grassroots.GLP.TypeSys`; that the automaton and `<:` of the paper satisfy them is by hand. |
| `def:transition-function` | in part | `Grassroots.GLP.TypeSys` | `Grassroots/GLP/Typing.lean:16` | Lean has the type automaton as any system with the conditions of `Grassroots.GLP.TypeSys`; that the automaton and `<:` of the paper satisfy them is by hand. |
| `def:dual-type-automaton` | in part | `Grassroots.GLP.TypeSys` | `Grassroots/GLP/Typing.lean:16` | Lean has the type automaton as any system with the conditions of `Grassroots.GLP.TypeSys`; that the automaton and `<:` of the paper satisfy them is by hand. |
| `def:subtyping` | in part | `Grassroots.GLP.TypeSys` | `Grassroots/GLP/Typing.lean:16` | Lean has the type automaton as any system with the conditions of `Grassroots.GLP.TypeSys`; that the automaton and `<:` of the paper satisfy them is by hand. |
| `def:well-typed-clause` | defined | `Grassroots.GLP.HasT`<br>`Grassroots.GLP.ClauseT` | `Grassroots/GLP/Typing.lean:49`<br>`Grassroots/GLP/Typing.lean:77` | One judgement in place of the paths.  `k = True` is condition 4. |
| `def:well-typed-clause-subtyping` | defined | `Grassroots.GLP.HasT`<br>`Grassroots.GLP.ClauseT`<br>`Grassroots.GLP.GClauseT` | `Grassroots/GLP/Typing.lean:49`<br>`Grassroots/GLP/Typing.lean:77`<br>`Grassroots/GLP/TypingGuards.lean:27` | `GClauseT` has the guards that are not defined. |
| `def:well-typed-program` | defined | `Grassroots.GLP.ClauseT` | `Grassroots/GLP/Typing.lean:77` | Each clause is well-typed. |
| `def:well-typed-program-subtyping` | defined | `Grassroots.GLP.ClauseT` | `Grassroots/GLP/Typing.lean:77` | Each clause is well-typed. |
| `def:output-conformance` | defined | `Grassroots.GLP.Conf` | `Grassroots/GLP/Typing.lean:60` | Of the functors and the constants of a term. |
| `def:lp-syntax` | no |  |  |  |
| `def:lp-reduction` | no |  |  |  |
| `def:transition-system` | no |  |  |  |
| `def:lp-ts` | no |  |  |  |
| `def:proper-run` | no |  |  |  |
| `def:moded-term` | no |  |  |  |
| `def:moded-outcome` | no |  |  |  |
| `def:moded-atom-semantics` | no |  |  |  |
| `def:typed-glp-program` | no |  |  |  |
| `def:moded-paths` | no |  |  |  |
| `def:consistent-paths` | no |  |  |  |
| `def:moded-head` | no |  |  |  |
| `def:type-assignment` | no |  |  |  |
| `def:input-accepting-clause` | no |  |  |  |
| `def:simple-prefix` | no |  |  |  |
| `def:prefix-acceptance` | no |  |  |  |
| `def:module` | no |  |  |  |
| `def:scope` | no |  |  |  |
| `def:opaque-instance` | no |  |  |  |
| `def:parameterized-type` | no |  |  |  |
| `def:instantiation` | no |  |  |  |
| `def:abstract-type` | no |  |  |  |
| `def:parametrically-well-typed` | no |  |  |  |
| `def:program` | no |  |  |  |
| `def:well-typed-program-modular` | no |  |  |  |

## The line at the end of each textual proof

- `prop:so-preservation`: Lean: `Grassroots.GLP.original_so_preservation` (clauses without guards).
- `prop:glp-monotonicity`: Lean: `Grassroots.GLP.original_monotonicity` (clauses without guards).
- `prop:glp-deduction`: Lean: `Grassroots.GLP.original_computation_is_deduction`, `Grassroots.GLP.original_solution`, `Grassroots.GLP.deduction_with_guards`.
- `thm:soundness`: Lean: `Grassroots.GLP.original_soundness_subtyping`, `Grassroots.GLP.guarded_soundness` (guards that are not defined; the type automaton by its properties).
