# Every declaration of the root and every kernel, against Theorem Soundness

Lean T4, 2026-12-30.  TGLP is Moded-Types d2d1eba, GLP is GLP-ICLP-2026 9b2cef0, and the code is GLP 04a5e26ae.
The programs are in the directory of the same name.  I ran each of them.
I ran them again at GLP 2d77fdc36, the code of GLP T25 that follows the papers.  The outcomes are the same, but `repeated_writer` is refused there.

## The result

1. Four causes break Soundness, and each has one rule that closes it.
2. The third cause is `run` with a goal at a wildcard.  The rule, by GLP #24 (q8): GLP has only `run/3`.  A goal of `run/3` is well-typed only if its clause has the `find_type` of the predicate of its goal, and the goal is well-typed by that declaration.
3. With this rule all the programs of GLP that load still load, and the programs of the third cause are refused.  I ran it at GLP 2d77fdc36 with a copy of the compiler: 789 of 789.
4. No other declaration of the root and no other kernel breaks the theorem.
5. This is by hand and by runs.  In Lean, Soundness has no wildcard, no `run` and no MutualRef.

## The causes

| Cause | Program | Outcome | Rule |
|---|---|---|---|
| 1. A writer occurs twice in a head | `repeated_writer`, `repeated_writer_2`, `repeated_writer_parameters` | `r(0.5)`, `0.5`, `0.5` | only the reader of a ground-guarded writer may be repeated (Udi approved it, 2026-12-31 07:43 UTC) |
| 2. `MutualRef` says nothing of the type of its stream | `mutual_ref`, `mutual_ref_mwm_main` | `[0.5]` for a `Stream(Integer)` | `MutualRef(X)` (Udi has the question) |
| 3. The wildcard hides a writer, and `run` posts the term that has it | `run2`, `run3_type_as_argument`, `run2_type_parameter` | `0.5` for an `Integer` | q8 |
| 4. A defined guard narrows a type, and the value may have another type (found by GLP #24) | GLP #24's `p(X, Y?) :- id(X?, Y) \| true.` | well-typed by the paper; it does not load | a defined guard is replaced by its unit clause before the type check |

## Two rules for the third cause

I first proposed another rule, `Term` in place of the wildcard (q9), and the next section has it.  It is enough for the theorem, and it is weaker than q8.
`run3_goal_in_a_term`, by GLP #24, loads with it.  There `q` takes an `Integer` and runs on `0.5`, so `X? // 2` aborts.  The outcome of the program has the right type.
With q8 every goal of a run is well-typed, and this program is refused.

With q8 the wildcards may stay:

1. A term at a wildcard reaches only wildcards, since `_` is a subtype of no other type.
2. The heads of the root have a variable there, and no kernel but `'_run'` assigns a writer below a wildcard.
3. So a writer below a wildcard is never assigned.

So q9 is not needed.  It shortens TGLP.  It changes a decision of Udi's of 2026-11-11, that `=..` and `..=` keep `_`, as GLP #24 reports.

## `Term` in place of the wildcard

1. `F1 ::= f(Integer?)` is a subtype of `_`, by the words "unless `B` has the wildcard `_` before it" of Definition Subtyping.  So a program can put a term `f(X)` with the writer `X` at the argument `_?` of a procedure of the root.
2. `_` is a subtype of no other type, so this term reaches only wildcards.  Of the kernels that have a wildcard only `'_run'` posts it as a goal, and there `X` may get a value of any type.
3. A type with a mode inversion is not a subtype of `Term`, and neither is an opaque type or `MutualRef`.  So a term at `Term?` has readers only, and a goal that `run` makes from it assigns no writer of the program.
4. A goal of `run/3` whose clause has the `find_type` of its predicate is read by that declaration, in place of `Term?`.  Then it may have writers, and the equal type identities make their types right.  `run3_find_type` is an example.  All the goals of `run/3` in the repository have it (counted by GLP #24, 99 goals).
5. `run2_no_writer` posts `q(0.5)` where `q` takes an `Integer`.  It loads, and it is harmless to the theorem: the goal can assign nothing in the program.

What the rule removes from TGLP:

1. In Definition Prefix Acceptance, case (ib).
2. In Definition Subtyping, "unless `B` has the wildcard `_` before it".
3. The paragraph "Type checking of `=..` and `..=`", since the root then declares `=..(Term, Stream(Term)?)` and `..=(Stream(Term), Term?)`.
4. In the proof of Soundness, the sentence on wildcards.

A guard assigns nothing, so its wildcard is harmless.  The type check of a guard uses the meet and not subtyping, so (ib) is not needed for guards.

How I checked it:

1. I changed the 22 declarations of the root, and with the unchanged compiler 863 of the 894 load.
2. The other 31 have a goal of `run/3` with writers.  The compiler reads it by the declaration, and also at the first argument of `run/3`.  I made it read it by the declaration only, which is one line, and all the 31 load.
3. At GLP 2d77fdc36, 789 of the 894 load, and all the 789 load with the two changes.  `term-in-place-of-the-wildcard.diff` has them, for that commit.
4. I counted it in a second way: in no body goal of the 894 does a term whose type has a mode inversion, an opaque type or `MutualRef` stand at a wildcard.

## The declarations of the root

| Declaration | Why its assignments have the declared type |
|---|---|
| all guards | they assign nothing |
| `=`, `dl_append`, `dl_to_list`, `new_channel`, `send`, `receive`, `close`, `merge`, `mwm`, `mwm1`, `mwm_copy`, `close_when_done`, `send_to_user`, `miniapp`, `miniapp_person` | GLP clauses, checked at the types of each call |
| `mwm_main`, `stream_append`, `close_mutual_reference`, `allocate_mutual_reference` | cause 2 |
| `:=` | the kernels of arithmetic below; the special types `Integer` and `Real` of its result hold, as those kernels give an integer on integers and a real where an operand is real |
| `=..`, `..=`, `'_univ_compose'` | the result reaches only a wildcard, or has only terms of `Term` in it.  See finding 1 |
| `now`, `set_clock`, `random`, `split_random_seed`, `start_clock`, `rated`, `step_clock`, `string_concat`, `term_to_string`, `hash`, `string_to_term`, `string_to_characters`, `self_module`, `decompose_module`, `load_file`, `self_key`, `sign`, `signature`, `find_type`, `opaque_type`, `authorise_link`, `peer_address`, `peer_app`, `self_app`, `punch_udp`, `declare`, `remove`, `retire` | each calls its kernel, at the same types |
| `run/2`, `run/3` | cause 3 |
| `send_to_net`, `global_send` | they assign nothing at the agent that calls them.  See finding 2 |

## The kernels

| Kernel | Why its assignments have the declared type |
|---|---|
| `'_add'`, `'_sub'`, `'_mul'`, `'_abs'`, `'_pow'` | a number |
| `'_div'`, `'_sqrt'`, `'_sin'`, `'_cos'`, `'_tan'`, `'_asin'`, `'_acos'`, `'_atan'`, `'_exp'`, `'_ln'`, `'_log10'`, `'_real'` | always a real, also `4 / 2` |
| `'_idiv'`, `'_mod'` | an integer; abort on a real operand |
| `'_integer'`, `'_round'`, `'_floor'`, `'_ceil'` | an integer; abort on an infinite real.  See finding 3 |
| `'_random'`, `'_split_random_seed'`, `'_now'` | integers |
| `'_string_concat'`, `'_term_to_string'`, `'_hash'`, `'_string_to_characters'`, `'_self_key'`, `'_sign'` | strings, or a list of strings |
| `'_string_to_term'` | a ground term; the guard `term_text` refuses a text with a variable.  See finding 4 |
| `'_list_to_tuple'`, `'_tuple_to_list'` | the parts of the input.  See finding 1 |
| `'_rated'`, `'_step_clock'` | `go(T)`, `stop`; `released(T)`, `stopped(T)`, `T` a number.  The runtime assigns the token later, at the type `Token` |
| `'_allocate_mutual_reference'`, `'_stream_append'`, `'_close_mutual_reference'` | cause 2 |
| `'_signature'` | `signed(K, H, T)` with `T` ground, or `unsigned` |
| `'_peer_address'`, `'_peer_app'`, `'_self_app'` | the alternatives of `PeerAddress` and `App` |
| `'_declare'` | itself nothing.  The runtime assigns its stream later: `seen(K)`, `gone(K)`, `connected(K)`, `lost(K)`, `address(A)`, `attached(N)`, `none`, and the four place events, as the types of the root have them |
| `'_self_module'`, `'_decompose_module'`, `'_load_file'` | a module; a key and two hashes; a module or a string |
| `'_find_type'`, `'_opaque_type'` | strings, or a list of strings |
| `'_run'` | cause 3 |
| `'_set_clock'`, `'_start_clock'`, `'_output'`, `'_send'`, `'_authorise_link'`, `'_punch_udp'`, `'_remove'`, `'_retire'` | they assign nothing at the agent that calls them; `'_remove'` closes a stream with `[]` |
| `'_compile'` | not implemented; the types of the paper are right |

I ran the kernels that a REPL or a simulation can run.  I read the code of those that need the network layer: `'_declare'`, `'_peer_address'`, `'_peer_app'`.

## Other findings

1. `X =.. [g]` gives `g()`, a compound term with no argument, which differs from `g` and is not a term of the papers (`compose_no_arguments`).  So it does not conform to `Term`.  Proposed: `T =.. [c]` assigns the constant `c`.
2. Between two agents a well-typed program can give a peer a value of the wrong type.
   - `global_send(0.5, '_w'(agent1, 1, 1), agent1)` assigns `0.5` to a writer of type `Ack ::= done` of agent1 (`global_send_agents`).
   - `send_to_net([msg(Agent2?, 0.5)])` puts `0.5` in the network input of agent2, whose type is `Stream(NetMsg(Msg))` (`send_to_net_agents`).
   - Theorem Soundness is of one agent, so it holds.  But TGLP, `sec:runtime-boundary`, says that "the peer writes every variable of the conversation as a well-typed program under the same type discipline", and here the peer runs the same well-typed module.
   - The remedy, by GLP #24: a program has no goal of `send_to_net` or `global_send`, as IGLP, Definition madGLP Transition System, already has it, and in the declaration of `agent/2` the type of the network output stream is a subtype of the type of the network input stream.
   - Then a message that fits the output type fits the input type of the peer, by Transfer of the proof of Soundness.  The input type may have other alternatives.
   - It closes the finding.  A program then writes `msg(Q, T)` on its network output stream, and its clauses are checked at the type of that stream.  I ran it: the right message arrives, and `msg(Agent2?, 0.5)` is refused.
   - The runtime also writes on the input stream: it reports a held link by `pending_link(G, S)` (IGLP, Held Links).  Most declarations of `agent/2` have `Stream(NetMsg(Msg))` there, with no such alternative.  In `held_link_report_self` a procedure with the output type `NetMsg(Msg)` has the output `pending_link('_w'(alice, 1, 1), bob)`.  So the input type also needs the alternative `pending_link(GlobalName, Key)`.  maGLP has no held links, so this is of madGLP only.
   - No other predicate of the root sends a term to a peer: `authorise_link` only releases a message that a peer has sent.
3. `floor(pow(10.0, 200))` gives 9223372036854775807.  The type is right and the value is wrong.
4. GLP main at 4230f4eef has `procedure(X) string_to_term(String?, X)`, whose result may have any type that the caller names.  The papers and GLP 2d77fdc36 have `string_to_term(String?, Term)` with the guard `term_text`, which is right.
5. TGLP has the constant `[]` in `String` by row 7 of the table of consistency, but the transitions of `String` are of string literals only.  I propose, in the type automaton: "for any string literal `s`, and for `[]`".
