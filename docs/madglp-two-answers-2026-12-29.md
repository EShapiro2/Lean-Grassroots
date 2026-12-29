# Can madGLP have two answers?

By Lean T3, 2026-12-29.  Udi, 20:41 UTC: "but madGLP cannot have two answers".

Each run has one answer.  Two runs of one goal may have two, since the Sends may come in another order.  The paper has both facts:

- IGLP, Remark (Determinism): "madGLP is deterministic at the agent level: given a local state, exactly one Reduce transition is enabled".
- The same remark: "madGLP is nondeterministic at the system level due to communication asynchrony: the order in which messages arrive at an agent depends on network timing, and different arrival orders may lead to different computations."
- IGLP, Requests and Acknowledgements: "Delivery is unordered".

`docs/madglp-two-answers-2026-12-29.py` runs two goals by Definitions (madGLP Reduce Transaction), (madGLP Send Transaction), (Globalize), (Localize) and (global_send Predicate), in every order of the steps of the agents and of the Sends.  Each agent has its FIFO queue, and `global_send` and `'_send'` are goals in it.  The program and the goals are in the file.  The initial goal has shared variables, as the examples of the paper have "by a boot phase".

## Result

The first goal is the one I gave at 19:54 UTC.  My claim, by hand, that madGLP gives `no` for it was wrong.  The second goal has three goals `s` more, so that Y is assigned later, and madGLP gives `no`.

The run with `no` needs that Go, sent after f(Y?), comes to q before it.  If the messages from p to q came in the order they were sent, q would have f(Y?) when Go comes, and the answer would be `early`.

`r(p,1)` is the global name of X?, `r(p,2)` of Go?, and `r(p,14)` of Y?.

```
== my program of 19:54 UTC
madGLP ['early', 'yes']
maGLP, sigma o tau ['early', 'yes']
maGLP, sigma u tau ['early', 'no', 'yes']
== y waits a few steps more
madGLP ['early', 'no', 'yes']
maGLP, sigma o tau ['early', 'yes']
maGLP, sigma u tau ['early', 'no', 'yes']
-- a run of madGLP with the answer no
1 p: Reduce ('mk', 'X', 'Y?', 'D') by ('mk', ('f', 'V?'), 'V', 'done')
2 p: Suspend ('y', 'D3?', 'Y', 'Go')
3 p: Suspend ('s', 'D2?', 'D3')
4 p: Suspend ('s', 'D1?', 'D2')
5 p: Reduce ('s', 'done', 'D1') by ('s', 'done', 'done')
6 p: Reduce ('global_send', ('f', 'Y?'), 'r(p,1)')
7 p: ('global_send', 'Go?', 'r(p,2)') suspends
8 p: Reduce ('s', 'done', 'D2') by ('s', 'done', 'done')
9 p: Reduce ('_send', ('f', 'Y?'), 'r(p,1)'), message ('r(p,1)', ('f', 'r(p,14)'))
10 p: Reduce ('s', 'done', 'D3') by ('s', 'done', 'done')
11 p: ('global_send', 'Y?', 'r(p,14)') suspends
12 p: Reduce ('y', 'done', 'Y', 'Go') by ('y', 'done', 'a', 'go')
13 p: Reduce ('global_send', 'go', 'r(p,2)')
14 p: Reduce ('global_send', 'a', 'r(p,14)')
15 p: Reduce ('_send', 'go', 'r(p,2)'), message ('r(p,2)', 'go')
16 p: Reduce ('_send', 'a', 'r(p,14)'), message ('r(p,14)', 'a')
17 Send p to q: r(p,2) := go, so Goq := go
18 q: Reduce ('k', 'go', 'Xq?', 'Z') by ('k', 'go', 'W', 'U?')
19 Send p to q: r(p,1) := ('f', 'r(p,14)'), so Xq := ('f', 'Lq11?')
20 q: Reduce ('e', ('f', 'Lq11?'), 'U_q10') by ('e', ('f', 'T'), 'no')
21 Send p to q: r(p,14) := a, so Lq11 := a
22 q: Reduce ('drop', 'a') by ('drop', 'a')
```

## The smallest example that I found

```prolog
p(f(Y?), G?) :- p1(Y, G).
p1(Y?, G?) :- p2(Y, G).
p2(Y?, G?) :- p3(Y, G).
p3(a, go).

k(go, f(_), early).
k(go, W, U?) :- e(W?, U).
e(f(a), yes).
e(f(_), no).
```

Agent p has `p(X, Go)` and agent q has `k(Go?, X?, Z)`.

`p1` and `p2` give p the time to send f(Y?) before Y is assigned.  Without them p's queue sends f(a) whole.  With `p1` alone the result `no` depends on where the `global_send` goals start in p's queue, which the paper does not fix.  With both it comes in the two orders that I ran, first and last.

maGLP is run with the goals of the two agents in one resolvent.  No assignment of q has Y? in its term, so σ ∘ τ of p's assignments and of all of them are the same here.

```
== the smallest example
madGLP ['early', 'no', 'yes']
madGLP ['early', 'no', 'yes']
maGLP, sigma o tau ['early', 'yes']
maGLP, sigma u tau ['early', 'no', 'yes']
1 p: ('global_send', 'X?', 'r(p,1)') suspends
2 p: ('global_send', 'Go?', 'r(p,2)') suspends
3 p: Reduce ('p', 'X', 'Go') by ('p', ('f', 'Y?'), 'G?')
4 p: Reduce ('p1', 'Y_p10', 'G_p10') by ('p1', 'Y?', 'G?')
5 p: Reduce ('global_send', ('f', 'Y_p11?'), 'r(p,1)')
6 p: ('global_send', 'G_p11?', 'r(p,2)') suspends
7 p: Reduce ('p2', 'Y_p11', 'G_p11') by ('p2', 'Y?', 'G?')
8 p: Reduce ('_send', ('f', 'Y_p12?'), 'r(p,1)'), message ('r(p,1)', ('f', 'r(p,14)'))
9 p: Reduce ('p3', 'Y_p12', 'G_p12') by ('p3', 'a', 'go')
10 p: Reduce ('global_send', 'go', 'r(p,2)')
11 p: Reduce ('global_send', 'a', 'r(p,14)')
12 p: Reduce ('_send', 'go', 'r(p,2)'), message ('r(p,2)', 'go')
13 p: Reduce ('_send', 'a', 'r(p,14)'), message ('r(p,14)', 'a')
14 Send p to q: r(p,2) := go, so Goq := go
15 q: Reduce ('k', 'go', 'Xq?', 'Z') by ('k', 'go', 'W', 'U?')
16 Send p to q: r(p,1) := ('f', 'r(p,14)'), so Xq := ('f', 'Lq11?')
17 q: Reduce ('e', ('f', 'Lq11?'), 'U_q10') by ('e', ('f', 'T'), 'no')
18 Send p to q: r(p,14) := a, so Lq11 := a
```
