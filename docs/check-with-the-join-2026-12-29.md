# Check of File 1 and File 2 of GLP T24, with the join

By Lean T3, 2026-12-29.  The files are at GLP-ICLP-2026 9129953, `docs/pending-2026-12-29/lean-findings`: File 1 has 106 items and File 2 has 75.  I read both whole.

## Verdict

I found no error in a claim or in a proof of the two files.

Six points of text were open at 9129953, in the next section.  Point 1 is a gap in the link protocol: read in one way, a reader never gets its value.  Point 2 is a false statement on Lean, in the head of File 1.  The other four bring text of the paper that the files leave as it is to the new text.

**At 1fd7a72 the six points are in, and I have no open point** (Lean T3, 2026-12-29 22:43 UTC).  File 1 has 103 items there and File 2 has 75.

## The six points, each with its repair

1. **File 2, items 10 and 26: what a closed link is.**  A request for a closed link is dropped, and no definition says when a link is closed.  When an anchor p gets its reader back, the link _r(p,i) has no goal at p.  If X is still out, p exports the reader again under the same name _r(p,i).  If p has the link as closed from the join on, it drops the request of an agent that had the reader before, and this agent may have dropped the value already.  `onepair.py abc 4 closed` finds this run, and prints it.  GLP T24's program has the right reading.
   - Repair, in item 10, before "A request for a closed link is dropped.": "The link _r(p, i) is closed while p has no `global_send` goal and no pending value for it."
2. **File 1, the head, "These are by hand".**
   - Line 1 says of the liveness of dGLP: "Lean has it for the Reduce of the 117 items."  Lean has a part of it: a goal at the head of the queue has a transition (`dglp_progress`), and no suspended or failed goal can be reduced (`dglp_waiting`).  Lean does not have that each goal of the queue comes to its head.  Repair: "Lean has a part of it, for the Reduce of the 117 items."
   - Line 3 says that maGLP, items 27 and 28, is by hand.  Lean has both, with the original Reduce, for ∘ and for ∪: `original_maglp_so_preservation` and `original_maglp_deduction` of `Grassroots/GLP/OriginalMaGLP.lean`.  Repair: move line 3 to the list of what Lean has.
3. **IGLP, `sections/appendix-implementation-notes.tex`, "Early messages" and "Persistence".**  They have only the names of the readers that an agent has applied.  By items 19 and 26 an agent drops a value also for a name that it has forwarded, and the local state has the recorded holders and the held requests.
   - "Early messages": "A value for a reader name whose value the agent has applied already, or that the agent has forwarded, is not an early assignment, and is dropped; to tell the two apart the agent keeps the set of reader names it has applied or forwarded."
   - "Persistence", 1: "the sets of the reader names it has applied or forwarded and of the names of retired link ends, the recorded holders of each link, and the early and held assignments and the held requests retained".
4. **IGLP, `sections/madglp.tex`, "Held Links".**  "At the anchor, an arriving request is held" has the exception of item 16 now.  Repair: "At the anchor, an arriving request is held, unless its requester is a recorded holder of the link, and so is an assignment arriving from an agent the anchor did not export the name to."
5. **IGLP, Definition (Imported-Writer Records).**  "It is removed when the value is sent, and when Y is re-exported and the name forwarded" does not have the join.  Repair: add "and when the agent joins the two ends of the link's pair (Definition (Localize))".
6. **File 1, item 72.**  "We use forward simulation" and "the rest of the run is the prophecy variable" do not go together, as I understand the terms: a forward simulation goes from the past to the next step, and needs no prophecy.  I have not read the cited papers for this, so please check it there.  Repair: "We use a simulation in which the implementation mapping is a function of a run of the implementation and a prefix of it."

## What I checked, and how

| Part | In Lean | Run | By hand |
|---|---|---|---|
| File 1, items 23, 24, 27, 28: SO Preservation and Computation is Deduction, of cGLP and maGLP, with the original Reduce | yes | | |
| File 1, item 58, first part: the image of a dGLP run | yes | | |
| File 1, item 58, second part: the liveness of dGLP | a part | | yes |
| File 1, item 94: Soundness of Well-Typing | the result, `soundness`, with the changed Reduce | | the proof |
| File 1, the other items | | | yes |
| File 2, items 1, 2, 10, 16, 26: the join and the link protocol | | every order, for one pair; random runs | yes |
| File 2, item 43: the mapping, with step 4 as it is written | | random runs | yes |
| File 2, items 55 and 56, claim 1 and the first three steps | | random runs | yes |
| File 2, item 55, claim 3, and its proof | | every order, for one pair; random runs | yes |
| File 2, items 57 and 58: Delivery | | every order, for one pair; random runs | yes |
| File 2, items 59 to 66: the theorem | | the end of random runs | yes |
| File 2, items 67 to 69: grassroots | | | yes |
| File 2, items 70 to 74: the traces | | | yes |
| File 2, item 75: Extension to Subtyping | the result, `original_soundness_subtyping` | | the proof |

Lean has nothing of madGLP.  No run has a crash, a retired agent, a refusal or a waiting guard.

### One pair, in every order

`onepair.py` has one pair (X, X?) of an anchor, and visits every state that the definitions reach.  An end may go to any agent, also to the agent that sends it, and also in a value that another holder applies.  In each state it checks the invariant of claim 3 of item 55: the home of the pair, and one index.  In each state where nothing is left to deliver or to authorise, it checks Delivery.

| Agents | Exports, at most | States | Failures |
|---|---|---|---|
| 3 | 6 | 2,554,329 | 0 |
| 4 | 5 | 2,466,159 | 0 |

It has these limits.  X gets a value that is no variable.  A pair that is joined at another agent is a new pair there, so the search ends.  The bound is on the number of exports, so this is no proof for all runs.

I took out each repair to see that the search finds the fault.  It does: without repair 1, 2 or 3 of the link protocol Delivery fails, and with a new index at each export claim 3 fails.

The text does not say that a held request goes when its holder forwards the reader, and GLP T24's program takes it out.  I ran both, and both are right: the variant `keepreq`, 3 agents, 5 exports, 877,129 states, no failure.

### Random runs

`step4.py` makes a run twice: first to see which readers stay, and then with steps 3 and 4 of item 43 after each transition, as they are written.  GLP T24's program does step 4 only at the end.  Mine checks claims 1 and 3 and single occurrence after each transition.  With `cut` the run ends at a random place.

| Program | Seeds | Settings | Runs | Cyclic | Failures |
|---|---|---|---|---|---|
| GLP T24's | 7000000 to 7007999 | 2 agents, n=50, sends=10 | 8000 | 193 | 0 |
| GLP T24's | 7100000 to 7103999 | 4 agents, n=60, sends=10 | 4000 | 158 | 0 |
| `step4.py` | 5000000 to 5003999 | 2 agents, n=50, sends=10 | 4000 | 79 | 0 |
| `step4.py` | 5100000 to 5101999 | 4 agents, n=60, sends=10 | 2000 | 64 | 0 |
| `step4.py` | 8000000 to 8002999 | 3 agents, n=60, sends=9 | 3000 | 87 | 0 |
| `step4.py`, many readers as values | 9000000 to 9001199 | 2 agents, n=60, sends=10 | 1200 | 65 | 0 |
| `step4.py`, cut | 6000000 to 6003999 | 2 agents, n=50, sends=10 | 4000 | | 0 |
| `step4.py`, cut | 6100000 to 6101999 | 4 agents, n=60, sends=10 | 2000 | | 0 |
| `step4.py`, cut | 8100000 to 8102999 | 3 agents, n=60, sends=9 | 3000 | | 0 |
| `step4.py`, cut, many readers as values | 9100000 to 9101499 | 2 agents, n=60, sends=10 | 1500 | | 0 |

These are 32,700 runs.  The example of the two ends gives `yes` in 340 of 400 runs, no answer in 60, and never `no`.

A rare case is a join where X already has a reader as its value.  It came 9 times in these runs, so for it the check by hand counts more than the runs.
