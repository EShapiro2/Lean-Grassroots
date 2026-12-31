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
