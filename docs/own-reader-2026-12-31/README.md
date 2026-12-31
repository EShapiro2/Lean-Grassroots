# A link of an agent with itself, in madGLP

Lean T4, 2026-12-31.  It answers the coordinator's message of 12:12 UTC and the mail of GLP #24 of 12:13 UTC.  The paper is IGLP, CGLP 681e572.  Udi has not approved the change.  Lean has nothing of madGLP: this is by hand and by runs.  The Veil thread found the case, and ran the change of its own words.

## Result

1. The change is right: a link whose two ends are at p is not held at p.
2. The case is a reader of p that comes back to p after its writer has a value.  There is no other one.  A writer name that comes back to its anchor has no value, so p has its entry and joins it.  A reader name that comes back before the value is joined too.
3. A join at p makes no report.  So with the change the reader makes no report before the value and none after it.
4. The Send of a request must change too, if p sends a request to itself: "Otherwise the request is held".
5. It is simpler that p sends no request to itself.  Localize then does what Globalize, item 3, does for `o = p`: p records the holder, and addresses a pending value to it.

## The runs

`own.py` runs the program of `../both-ends-2026-12-29`, with the join and the text of 681e572.  Each step is checked against maGLP, and at the end no class of maGLP may be enabled.

| Rule | Runs | Readers that came back after the value | Failed |
|---|---|---|---|
| `request`: p sends itself a request that is not held | 10,650 | 57 | 0 |
| `record`: p sends no request, and records itself | 10,650 | 57 | 0 |
| `nothing`: neither, a test of the check | 10,650 | 44, without those of the failed runs | 16 |

1,500 of the runs of each rule have saves and restarts.  In 5,000 runs of each rule the program checks also that no writer name stays unjoined at its anchor.

By the README of the Veil thread, the check in Veil of `request` had every run of three agents with one pair and four calls, and found no fault.  I did not run Veil.

## The second correction of 681e572, on the join

It has no effect in madGLP, as the Veil thread says: a request that is not delivered is in `M_p`, so after its removal it does not come.  It matters when the networking layer has the request already, as in `../restart-2026-12-31`.

## The text that I proposed

1. Held Links: "A link end at agent p is held when the agent at its other end is neither p nor the one p exchanged the name with."
2. Localize, item 2, after "with Z_q? (the reader) in T_q↓": "If q = p, then p records p among the holders of the link, and if the value of the link is pending in M_p, a copy of it addressed to p is undelivered.  Otherwise, if the sending agent is not p, the name was forwarded, and q adds the request ..."  The rest stays.
3. Requests and Acknowledgements, first item: "A request is sent by an agent, other than the anchor, that localizes a forwarded reader name".
4. The proof of Lemma Delivery, `G = _r(a,i)`, a first case: "b = a.  When a localized the name, it recorded a as a holder, and addressed a pending value to a, undelivered.  The end is not held."
5. Implementation notes, Held links: "A link end whose other end is at another agent, with which the runtime did not exchange the name, is held and reported".
6. Cases 1 to 4 of Held Links and the Send stay as they are.

## A shorter rule: Localize joins the reader with its value (2026-12-31, 12:48 UTC)

GLP T25 proposed it, 12:27 UTC, and the Veil thread corrected it.  I recommend it in place of the text above: no link of an agent with itself is made, so Held Links, the requests and the Send stay as they are.

1. As GLP T25 wrote it (`pending`) it has a fault, which the Veil thread found.  A value that is pending may have a reader name of p whose goal `global_send` has a value and is not yet reduced.  Then p makes a pair with no request, and its reader waits for ever.
2. My random runs of `pending`, 24,650, did not find it.  `case.py` replays the run of the Veil thread: `pending` fails, and `text`, `request`, `record` and `join` do not.
3. The corrected rule is `join`.  24,650 runs, 1,500 of them with saves and restarts, and 10,000 with slow goals `global_send`: none fails.  In them at least 72 readers joined a pending value, and 68 the term of a goal.  No random run has the two together, as the run of the Veil thread has; `case.py` and Veil have it.  In each run the program checks that no link of an agent with itself is made, and that Globalize never forwards a name of the agent itself.
4. So the two sentences of Globalize, item 3, that begin with "If o = p" can go.

### The text

1. Localize, a third case of the join: "(iii) If _r(p,i), and q = p: if p has a goal global_send(T, _r(p,i), s), for any term T, replace _r(p,i) with T, and remove the goal.  If the value of _r(p,i) is pending in M_p, replace _r(p,i) with its localization by p, with p the sending agent, and remove every copy of the value from M_p."  Case (ii) is then of `_w(p,i)` only: "If _r(p,i), and q has the goal global_send(V?, _w(p,i), p) for a reader V?: replace _r(p,i) with V?, and remove the goal and the record of the link."
2. Globalize, item 3: delete "If o = p, then p records q among the holders of the link.  If the value of the link is pending in M_p, then p adds to M_p a copy of it addressed to q".
3. Images, claim 2, a cold call: "A name and what replaces it have one image, or, by a join, a reader name is replaced by the first argument T of a global_send goal, or by the localization of its pending value T.  The reader of the maGLP pair of the name unfolds to the image of T, by the claim.  The same holds of the names in the pending value.  The assignments are acyclic, so this ends."
4. Images, claim 3: the copies of a value count as one message until one of them is applied, "or localized by a join".  "A join may also put the argument of a goal, or a localized value, in the place of a name of another pair, whose writer was assigned."
5. Delivery, who holds a writer: a value for a reader name is localized by the one agent that has the entry for the name, "or by its anchor in a join, when no agent has the entry".
6. Delivery, the route stays: "A join takes an entry, a global_send goal, or a pending value."  The name of the value is in the message, so no agent has an entry for it, and the route does not have it.
7. Delivery, `G = _r(a,i)`, the first case: delete "or a forwarded its own name, and recorded b as a holder and addressed a pending value to b".  There `b` is not `a`.
8. The implementation notes stay, also "If the reader came back to the anchor and the anchor exported it again under the same name": it is so when the writer has no value yet, and is at another agent.
