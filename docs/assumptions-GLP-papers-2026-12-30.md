# The assumptions of the Lean text of the three GLP papers

Lean T4, 2026-12-30.  Papers, on the branches `revision`: GLP (GLP-ICLP-2026 2a42eb3), IGLP (CGLP d6345ba), TGLP (Moded-Types 0426178).

I checked each assumption by hand against every program in the text of the three papers.
The script `check-srsw-of-examples.py` counted the writers and the readers of each of their 64 clauses and goals.
I checked it also against the programs of `EShapiro2/GLP` at 04a5e26ae, with its compiler.
That branch has the code of the papers' branches `revision`.
894 of the program files and directories there load without an error.

## The assumptions that fail

### 1. A reader occurs once in a clause, unless a guard implies that it is ground

The papers have this assumption too (GLP, Definition SRSW of a Guarded Clause; TGLP, Readers of constant types).
The compiler also accepts a reader of a constant type many times with no guard.
TGLP has: "The language does not have this extension now".

- The smallest case is `p(N, S?) :- a(N?, X), b(N?, Y), S := X? + Y?.`  
  With the goal `p(N?, S)` the run has the goals `a(N?, X1), b(N?, X2)`.
  So SO Preservation does not hold of it.
- 225 of the 894 files and directories have such a clause, and there are at least 422 clauses.
  I counted them with a copy of the compiler that refuses these clauses.
- Two of them are in the papers: `programs/book/social_graph`, which GLP cites, and `coop_stream.glp`, which TGLP cites.
- In maGLP a Communicate removes the assignment.  If the other occurrence of the reader is at another agent, it never gets its value.

The papers stay, and the compiler is to follow them.
Udi decided this on 2026-10-15 (GLP-ICLP-2026 837b7ec, `docs/handover-2026-10-15.md`, item 1, as the coordinator of Papers Grassroots reports).
GLP T25 has the task.
I propose that each of these clauses gets a guard, as `integer(N?)`.

### 2. Clauses have no guards

Lean had this assumption.  GLP and IGLP have guards.
It is now gone for cGLP, SO Preservation, Computation is Deduction and Soundness: `Guards.lean`, decision 140.

- A writer occurs once, and only the reader of a ground-guarded writer is repeated.
- With a repeated writer Soundness is false: `repeated_writer_unsound`.  GLP #24 found the program.  Udi approved the rule on 2026-12-31, 07:43 UTC.
- By hand: a defined guard is replaced by its unit clause, in SO Preservation and in Soundness; dGLP with guards.  Deduction has the defined guards in Lean, and maGLP with guards is in Lean: decisions 141 and 142.
- The first text of this item said that a ground instantiation of a well-typed clause is well-typed.  This is false.  It holds with the values of a goal that is typed.
- The calls of MutualRef by a program break Soundness: `main(Out?) :- allocate_mutual_reference(Ref, Out), stream_append(0.5, Ref?, Ref1), close_mutual_reference(Ref1?).` with `procedure main(Stream(Integer))` has the outcome `[0.5]`.  GLP #24 proposes `MutualRef(X)`, and Udi has the question.

### 3. The types have no wildcard

The proof of Theorem Soundness has: "The types of $P$ have no wildcard".  Lean has the same assumption.
It fails of each program that calls a procedure of the root `self.glp` that is declared with a wildcard, as `sign(_?, Key?, SignedTerm)` and `term_to_string(_?, String)`.

- The theorem holds of them.  Each such procedure has a variable at the wildcard in the head of every clause, so no functor is matched below it.
- It needs this condition.  With `R ::= r(Integer?)` and `procedure bad(_?)`, the clause `bad(r(foo))` assigns `foo` to an `Integer`.  The compiler refuses the declaration, as TGLP lets only `self.glp` have a wildcard.
- Proposed, in place of the sentence: "A wildcard is only in a declaration of the root \verb|self.glp|, whose clauses have a variable there, so nothing is matched below it, and we do not examine the terms there."
- `run` posts a goal that comes as a term.  TGLP has the condition for it in Section Dynamic Activation.
- Corrected: with `run` a wildcard breaks Soundness.  `soundness-and-the-root-2026-12-30.md` has every declaration of the root and every kernel, and one rule: `Term` in place of the wildcard.  With it the papers have this assumption no more, but for guards.

### 4. Each goal is reduced with a clause of the program

A goal of a body kernel, as `'_add'(X?, Y?, Result)`, has no clause.
GLP and TGLP do not say how it is reduced, so the propositions do not cover a program that uses `:=`.

Proposed, in GLP, Section Guards, after "primitives not directly accessible to user programs": "In the semantics a body kernel is a set of unit clauses, as \verb|'_add'(2,3,5)|."
With this the Lean theorems cover it, and TGLP needs that each of these unit clauses is well-typed.

Later, 2026-12-30 15:22 UTC, for GLP fd282cb: three kinds of kernels are more than a unit clause.
- The kernels of a mutual reference assign the stream tail that it holds.
- `'_start_clock'` and `'_step_clock'` assign the pending tokens.
- `'_run'(G, M)` reduces to the goal `G` of the module `M`.  Its goal is at a wildcard, so Soundness is false of a program that calls `run/2`: `F1 ::= f(Integer?).  F2 ::= f(Real).  exported procedure q(F2?).  q(f(0.5)).  procedure go(F1?, Module?).  go(F, M) :- run(q(F?), M?).  procedure main(Integer).  main(X?) :- self_module(M), go(f(X), M?).` has the outcome `0.5`.

Lean has only kernels of a unit clause.

### 5. dGLP and madGLP: no waiting guards

IGLP has this assumption, and says so.
59 files use `wait`, 21 `widowed_writer`, 8 `wait_until`, 6 `when_idle` and 1 `widowed_reader`.
The results of IGLP do not cover them.  I propose no change now.

## Three programs of TGLP that are not right

1. Section Typed GLP Programming Examples, the monitor: no clause of `monitor/2` accepts `[]`, so condition 2 of Definition Well-Typed GLP Program fails.  The compiler refuses it: "uncovered alternative []".  Proposed: add `monitor(_,[]).`, as the monitor of IGLP has it.  Then the compiler accepts it.
2. Section Modules, the example (`sections/modules.tex`): `agent # agent(alice, UserIn?, NetIn?, Outs)` has a writer at a consumed position, as the declaration has `OutputsList?`.  Proposed: `Outs?`.  The compiler refuses the first, and the social graph has the second.
3. `agent_merge` had the writer `C` twice.  I read the example for the confirmations of 6abc2a0 and af981dd, and I did not see it.  GLP #24 found it, and it is right at 0426178.  The script above now checks this for each clause.

## The assumptions that hold

| Assumption in Lean | Check |
|---|---|
| Condition 4: at most one mode inversion on the path to a functor or a constant (`ClauseT D True`, `GoalT D True`) | Each program of the papers has it.  All 894 have it.  The compiler refuses three other files for a value at a second inversion, and the test suite expects this |
| The initial goal has SO | Each initial goal of the papers has it |
| A clause has a variable once, after the ground instantiation | Each program of the papers has it |
| The definition of subtyping gives the properties of `Sub` in `TypeSys` | By hand, for types with no wildcard.  The arity is a part of the name of a functor, and constants of different types have different names |
| A procedure has one declaration | `monitor/1` and `monitor/2` are two procedures; the arity is a part of the name |
| `person/2` and `network/2` do not occur in the program | No program declares either with two arguments |
| The assignments of the run are acyclic, for dGLP and for the outcome of maGLP | The papers have this condition too |
| A clause is renamed apart from the run | The papers have this condition too |

Three things that Lean does not assume, and the papers do: that a variable occurs in a clause only with its pair; that the reductions are acyclic, for SO Preservation and Deduction with the rule of `Semantics.lean`; and the conditions of Input on the form of `T`.

A mutual reference may occur many times too (TGLP, Readers of constant types).
In every clause of the root the guard `is_mutual_ref` is before it, so the reference is a constant when the clause is reduced, and the ground instantiation covers it.
