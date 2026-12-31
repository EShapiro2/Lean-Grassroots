# A run of madGLP across a restart, with a save at rest

Lean T4, 2026-12-31.  It answers the mails of GLP #24 of 2026-12-31, 08:25, 09:04 and 09:13 UTC.  Udi has not approved the save.  The paper is CGLP 64ab44d.

## Result

A run of madGLP continues across a restart, by hand and by runs.  Two rules of IGLP on requests need a correction.  Lean has nothing of madGLP.

1. A transition of p between two saves depends only on the state of p, and on messages to p that are undelivered in the saved states of the others.
2. Meanwhile another agent changes the state of p in the run only by a Send from p.  It changes only marks and messages in `M_p`, and by correction 1 no transition of p depends on them.
3. By correction 2 a message to p stays undelivered in the run until p applies it, or its sender removes it at an acknowledgement.  In the second case p drops it.
4. So the transitions of p since its last save are enabled in the run at its next save, in their order.
5. A lost transition has sent nothing.  Its names and serials are given again, and no agent knows the lost ones.
6. A message that comes twice changes nothing, by Remark (Message Delivery).

7. A condition: a save that is made is not lost, also through a loss of power, and messages leave only after it.  Otherwise the agent restarts from the save before the last, after messages of the last have left, and gives names and serials a second time.  By Code T51 (2026-12-31, 10:12 UTC) the stores of today do not assure this.  The queue of the layer has the same condition.

## The two corrections

1. *Pending.*  By Definition (madGLP Local State), item 4, a value is pending only after its delivery.  Alice sends Bob the reader X?, and Bob forwards it to Carol.  Alice gives X a value, which is undelivered to Bob.  Now Carol's request comes.  No pending value exists, so Alice adds no copy.  Then Bob gets the value and drops it.  Carol waits without end.  The correction: a value for a reader name is pending from when it is added to `M_p` until it is acknowledged.  The code has it so.
2. *Join.*  By Definition (Localize) a join removes the request from the outgoing messages, "if it is there".  Carol's request is with the layer, and then Carol gets the writer X from Alice and joins the ends.  The request is no more in `M_Carol`, and it still comes to Alice.  The correction: "if it is held".

## The runs

`restart.py` runs the program of `../both-ends-2026-12-29`.  Its text says how.  Each step of the run is checked against maGLP.

| Rules | Runs | Failed |
|---|---|---|
| with the two corrections | 6,000, with 107,487 saves, and 35,656 times lost work | 0 |
| `LITERAL=1`, without correction 1 | 4,000 | 1 |
| `JOIN=1`, without correction 2 | 5,000 | 0 |

An earlier form of the program found the fault of the join, in 1 of 6,000 runs.  With no save and no restart, 5 of 6,000 runs fail without correction 1, and none with it.  The runs have no crash, no refusal, no retired agent and no waiting guard.
