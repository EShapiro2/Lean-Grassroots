"""madGLP by its definition (IGLP, sections/madglp-spec.tex, CGLP a61b594), all runs of a small
goal of two agents, beside maGLP with sigma o tau and with sigma u tau.  Lean T3, 2026-12-29.
Each agent has a FIFO queue of goals; the first clause that succeeds reduces the goal at the head;
a goal that no clause reduces waits, and goes to the end of the queue when a reader it waits for has
a value; global_send and '_send' are goals of the queue; a Send takes any undelivered message.
Left out, since they are not met here: imported readers sent on, requests, cold calls, crashes.
Acknowledgements change no resolvent and are left out.
python3 -I madglp-two-answers-2026-12-29.py"""
import sys
sys.setrecursionlimit(100000)
W = lambda x: isinstance(x, str) and x[0].isupper() and x[-1] != "?"
R = lambda x: isinstance(x, str) and x[-1] == "?"
def vs(t):
    if isinstance(t, tuple):
        for x in t[1:]: yield from vs(x)
    elif W(t) or R(t): yield t
def ap(t, e): return (t[0], *(ap(x, e) for x in t[1:])) if isinstance(t, tuple) else e.get(t, t)
def close(t, e):
    while True:
        u = ap(t, e)
        if u == t: return t
        t = u
def match(a, h):
    """The writer mgu; or 'fail'; or the readers it waits for."""
    env, wait, bad = {}, set(), False
    def go(a, b):
        nonlocal bad
        if W(a) or W(b):
            if W(a) and W(b): bad = True
            elif W(a): env[a] = b
            else: env[b] = a
        elif R(a): 
            if R(b): bad = True
            else: wait.add(a)
        elif isinstance(a, tuple) and isinstance(b, tuple) and a[0] == b[0] and len(a) == len(b):
            for x, y in zip(a[1:], b[1:]): go(x, y)
        elif a != b: bad = True
    go(a, h)
    return "fail" if bad else (wait if wait else env)

def ren(t, n):
    if isinstance(t, tuple): return (t[0], *(ren(x, n) for x in t[1:]))
    if W(t): return f"{t}_{n}"
    if R(t): return f"{t[:-1]}_{n}?"
    return t

def madglp(prog, qp, wp, qq, wq, out):
    """All runs.  State of an agent: queue, waiting goals, table {name: writer}, messages, counter."""
    answers, seen = {}, set()
    def wake(ag, val):
        q, s, tab, msg, n = ag
        rd = {x + "?": v for x, v in val.items()}
        up = [a for a, w in s if w & set(rd)]; st = [(a, w) for a, w in s if not (w & set(rd))]
        f = lambda t: close(t, rd)
        return (tuple(map(f, q + tuple(up))), tuple((f(a), w) for a, w in st), tab, msg, n)
    def step(me, ag):
        (a, *rest), s, tab, msg, n = ag; rest = tuple(rest); other = "q" if me == "p" else "p"
        if a[0] == "global_send":
            if R(a[1]): return (rest, s + ((a, frozenset([a[1]])),), tab, msg, n), {}, f"{a} suspends"
            return (rest + (("_send", *a[1:]),), s, tab, msg, n), {}, f"Reduce {a}"
        if a[0] == "_send":
            new, t2 = [], dict(tab); k = n; ren_ = {}
            for v in vs(a[1]):
                k += 1
                if R(v): ren_[v] = f"r({me},{k})"; new.append(("global_send", v, ren_[v]))
                else: ren_[v] = f"w({me},{k})"; t2[ren_[v]] = v
            m = (a[2], ap(a[1], ren_))
            return (rest + tuple(new), s, tuple(sorted(t2.items())), msg + (m,), k), {}, f"Reduce {a}, message {m}"
        w = set()
        for h, b in prog:
            g = match(a, ren(h, f"{me}{n}"))
            if g == "fail": continue
            if isinstance(g, set): w |= g; continue
            rd = {x + "?": v for x, v in g.items()}
            b = tuple(close(ren(x, f"{me}{n}"), rd) for x in b)
            av = {x: close(v, rd) for x, v in g.items() if x in set(vs(a))}
            q, s2, *r = wake((rest + b, s, tab, msg, n + 1), av)
            return (q, s2, *r), av, f"Reduce {a} by {h}"
        assert w, a
        return (rest, s + ((a, frozenset(w)),), tab, msg, n), {}, f"Suspend {a}"
    def local(t, tab, me, n):
        if isinstance(t, tuple):
            r = [t[0]]; new = []
            for x in t[1:]:
                y, tab, g, n = local(x, tab, me, n); r.append(y); new += g
            return tuple(r), tab, new, n
        if isinstance(t, str) and t.startswith("r("):
            return f"L{me}{n}?", {**tab, t: f"L{me}{n}"}, [], n + 1
        if isinstance(t, str) and t.startswith("w("):
            return f"L{me}{n}", tab, [("global_send", f"L{me}{n}?", t)], n + 1
        return t, tab, [], n
    def visit(st, z, tr):
        if (st, z) in seen: return
        seen.add((st, z)); moved = False
        for me in "pq":
            i = "pq".index(me)
            if st[i][0]:
                ag, av, why = step(me, st[i]); z2 = close(z, {**av, **{x + '?': v for x, v in av.items()}})
                visit(tuple(ag if j == i else st[j] for j in (0, 1)), z2, tr + [f"{me}: {why}"]); moved = True
            for m in st[i][3]:
                o = 1 - i; name, t = m; q, s, tab, msg, n = st[o]; tab = dict(tab)
                x = tab.pop(name, None)
                if x is None: continue          # early: it waits for its entry
                t, tab, new, n = local(t, tab, "pq"[o], n)
                ag = wake((q + tuple(new), s, tuple(sorted(tab.items())), msg, n), {x: t})
                me2 = (*st[i][:3], tuple(y for y in st[i][3] if y != m), st[i][4])
                visit(tuple(ag if j == o else me2 for j in (0, 1)), close(z, {x: t, x + '?': t}),
                      tr + [f"Send {me} to {'pq'[o]}: {name} := {m[1]}, so {x} := {t}"]); moved = True
        if not moved: answers.setdefault(z, tr)
    visit(((qp, (), wp, (), 10), (qq, (), wq, (), 10)), out, [])
    return answers

def maglp(prog, goal, comp, out):
    done, seen = set(), set()
    def visit(goals, sig, z, n):
        key = (goals, sig, z)
        if key in seen: return
        seen.add(key); moved = False
        for i, a in enumerate(goals):
            for h, b in prog:
                g = match(a, ren(h, n))
                if not isinstance(g, dict): continue
                rd = {x + "?": v for x, v in g.items()}
                new = {x + "?": close(v, rd) for x, v in g.items() if x in set(vs(a))}
                old = {x: ap(v, new) for x, v in sig} if comp else dict(sig)
                b = tuple(close(ren(x, n), rd) for x in b)
                visit(goals[:i] + b + goals[i+1:], tuple(sorted({**old, **new}.items(), key=repr)),
                      z, n + 1); moved = True; break
        for x, v in sig:
            if any(x in vs(g) for g in goals):
                visit(tuple(ap(g, {x: v}) for g in goals), sig, z, n); moved = True
        if not moved: done.add(close(z, {**dict(sig), **{x[:-1]: v for x, v in sig}}))
    visit(goal, (), out, 0); return sorted(done, key=repr)

prog = [(("mk", ("f", "V?"), "V", "done"), ()), (("s", "done", "done"), ()),
        (("y", "done", "a", "go"), ()),
        (("k", "go", ("f", "T"), "early"), (("drop", "T?"),)), (("k", "go", "W", "U?"), (("e", "W?", "U"),)),
        (("e", ("f", "a"), "yes"), ()), (("e", ("f", "T"), "no"), (("drop", "T?"),)), (("drop", "a"), ())]
def run(title, qp, show=()):
    print("==", title)
    qq = (("k", "Goq?", "Xq?", "Z"),); tq = (("r(p,1)", "Xq"), ("r(p,2)", "Goq"))
    gs = (("global_send", "X?", "r(p,1)"), ("global_send", "Go?", "r(p,2)"))
    ans = madglp(prog, qp + gs, (), qq, tq, "Z")
    print("madGLP", sorted(ans))
    whole = qp + (("k", "Go?", "X?", "Z"),)
    print("maGLP, sigma o tau", maglp(prog, whole, True, "Z"))
    print("maGLP, sigma u tau", maglp(prog, whole, False, "Z"))
    for z in show:
        if z in ans:
            print("-- a run of madGLP with the answer", z)
            for i, l in enumerate(ans[z], 1): print(i, l)
run("my program of 19:54 UTC", (("mk", "X", "Y?", "D"), ("y", "D?", "Y", "Go")))
run("y waits a few steps more", (("mk", "X", "Y?", "D"), ("y", "D3?", "Y", "Go"),
     ("s", "D2?", "D3"), ("s", "D1?", "D2"), ("s", "D?", "D1")), ("no",))

print("== the smallest example")
k = [(("k", "go", ("f", "T"), "early"), ()), (("k", "go", "W", "U?"), (("e", "W?", "U"),)),
     (("e", ("f", "a"), "yes"), ()), (("e", ("f", "T"), "no"), ())]
p = [(("p", ("f", "Y?"), "G?"), (("p1", "Y", "G"),)), (("p1", "Y?", "G?"), (("p2", "Y", "G"),)),
     (("p2", "Y?", "G?"), (("p3", "Y", "G"),)), (("p3", "a", "go"), ())]
gs = (("global_send", "X?", "r(p,1)"), ("global_send", "Go?", "r(p,2)"))
goal = (("p", "X", "Go"),)
for queue in (goal + gs, gs + goal):      # the paper does not fix this order
    ans = madglp(p + k, queue, (), (("k", "Goq?", "Xq?", "Z"),), (("r(p,1)", "Xq"), ("r(p,2)", "Goq")), "Z")
    print("madGLP", sorted(ans))
whole = goal + (("k", "Go?", "X?", "Z"),)
print("maGLP, sigma o tau", maglp(p + k, whole, True, "Z"))
print("maGLP, sigma u tau", maglp(p + k, whole, False, "Z"))
for i, l in enumerate(ans["no"], 1): print(i, l)
