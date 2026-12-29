# Check of file 2 of GLP T24

By Lean T3, 2026-12-29. File 2 is `file-2-marked-items.md` of GLP-ICLP-2026 at 062067c, 61 items. I read all of it with the marks applied. The check is by hand, but for the runs named below. No part of madGLP is in Lean.

## Verdict

One proof has a gap: item 46, Delivery. It needs one more sentence in Definition (Localize). I found no fault in the other items.

## The gap in item 46

The last case of the proof says that a copy addressed to b is undelivered after b has its entry. This fails when b had the reader before.

1. Agent a has the pair (X, X?), and sends X? to b under the name G = `_r(a,i)`.
2. b sends the reader back to a. So b has removed its entry for G.
3. a assigns X. The value of G is pending at a.
4. a sends the reader to b again. It is forwarded under the name G. By item 1, clause 3, a records b and adds a copy of the value addressed to b.
5. The copy comes to b before the message that has G. b has removed its entry for G, so by item 18 b drops the copy.
6. The message that has G comes to b, which makes a new entry. G comes from its anchor, so b sends no request.

The copy at a is pending and not undelivered. So the reader at b never gets its value.

The program of GLP T24 has this fault: seeds 104, 724 and 4124 of `python3 -I madglp-check-2026-12-29.py 0 4500 "dict(P='pq',n=50,sends=10)"` fail. In seed 724 a and b are one agent.

## The repair

1. Definition (Localize), case 2. In place of "If the sending agent is not p, the name was forwarded, and q adds the request": "If the sending agent is not p, or if q has removed an entry for `_r(p,i)` before, then q adds the request". The request is held only if the sending agent is not p.
2. Item 18, the values that q drops: "a value for a reader name whose entry q has removed" becomes "a value for a reader name for which q has no entry now and had one before".
3. Item 4, first point: a request is sent also by an agent that had the reader before.
4. Item 1, clause 3, last sentence: "sends no request, unless it had the reader before".
5. Item 46, the case that the message came from a: if b had an entry for G before, then b sent a request when it made its new entry. b is a recorded holder, so by item 18, case 4, the copy addressed to b becomes undelivered after b has its entry.

With the request, `both-ends-2026-12-29/madglp-check-with-request.py`, none of 6500 runs fails: seeds 0 to 4500 as above, and seeds 0 to 2000 of three agents.

This is a fault of the protocol in the paper. I have not looked at the runtime for it.

## The items, by group

| Items | Verdict |
|---|---|
| 1 to 24 | right, with the repair in 1, 4 and 18 |
| 25 to 33 | right. The mapping is of a finite run |
| 42 to 44, Images | right, with the changed Reduce of maGLP |
| 45, 46, Delivery | the claim holds with the repair |
| 47 to 54 | right, given Delivery |
| 55 to 57, grassroots | right |
| 58 to 60 | I read them, and I did not compute the tables again |
| 61, Extension to Subtyping | right. It follows `original_soundness_subtyping`. The Lean theorem has no wildcard, and the item says that a program has none |

## If Udi approves the join

Udi has a card with two repairs for the two ends of a pair (`both-ends-2026-12-29.md`). If he approves that madGLP joins the ends, then items 1, 4, 18, 30, 31, 44 and 46 change again, and so does Definition (Localize). If he approves the changed Reduce of maGLP, file 2 needs only the repair above.
