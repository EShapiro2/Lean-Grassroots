"""Answers over all schedules by three rules of Reduce of cGLP.  Lean T3, 2026-12-29.
original: body and new values closed, and the new values put into the assignments that wait (sigma o tau)
union:    body and new values closed, sigma union tau
marked:   the head writers' values applied once, sigma union tau
python3 -I three.py <the outside audit's file of checks>"""
import importlib.util, sys
s = importlib.util.spec_from_file_location('chk', sys.argv[1])
m = importlib.util.module_from_spec(s); s.loader.exec_module(m)

def explore(program, goal, rule, out):
    done, seen = set(), set()
    def visit(goals, sigma):
        key = (goals, tuple(sorted(sigma.items(), key=repr)))
        if key in seen: return
        seen.add(key); moved = False
        for i, a in enumerate(goals):
            for h, body in program:
                g = m.match(a, h)
                if g is None: continue
                hv, av = set(m.variables(h)), set(m.variables(a))
                eta = {m.dual(x): v for x, v in g.items() if x in hv}
                rd = {m.dual(x): v for x, v in g.items()}
                rw = (lambda t: m.apply(t, eta)) if rule == 'marked' else (lambda t: m.close(t, rd))
                new = {m.dual(x): rw(v) for x, v in g.items() if x in av}
                old = {x: m.apply(v, new) for x, v in sigma.items()} if rule == 'original' else sigma
                visit(goals[:i] + tuple(rw(b) for b in body) + goals[i+1:], {**old, **new}); moved = True
                break
        for x, v in sigma.items():
            if any(x in m.variables(g) for g in goals):
                visit(tuple(m.apply(g, {x: v}) for g in goals), sigma); moved = True
        if not moved:
            done.add((m.close(out, m.pairs(sigma)), len(goals)))
    visit(goal, {}); return done

one = [(("p","a","W","U?"), (("d","W?","U"),)), (("d","a","yes"),()), (("d","T","no"),(("drop","T?"),)), (("drop","a"),())]
two = [(("mk",("f","V?"),"V","go"),()), (("g","a","W","go","U?"),(("e","W?","U"),)),
       (("e",("f","a"),"yes"),()), (("e",("f","T"),"no"),(("drop","T?"),)), (("drop","a"),())]
# mk and y are goals of agent p; k is a goal of agent q
three = [(("mk",("f","V?"),"V","done"),()), (("y","done","a","go"),()),
         (("k","go",("f","T1"),"early"),(("drop","T1?"),)), (("k","go","W","U?"),(("e","W?","U"),)),
         (("e",("f","a"),"yes"),()), (("e",("f","T"),"no"),(("drop","T?"),)), (("drop","a"),())]
for name, pr, goal in [("writer and reader in one goal", one, (("p","Y","Y?","Z"),)),
                       ("reader in a value that waits", two, (("mk","X","Y?","G"),("g","Y","X?","G?","Z"))),
                       ("two agents", three, (("mk","X","Y?","D"),("y","D?","Y","Go"),("k","Go?","X?","Z")))]:
    for rule in ("original", "union", "marked"):
        print(name, '|', rule, '|', sorted(explore(pr, goal, rule, "Z")))
# SO of goals and assignments together, original rule
g = m.match(("p","Y","Y?"), ("p",("f","V?"),"W")); rd = {m.dual(x): v for x, v in g.items()}
print("goals", m.close(("q","W?"), rd), ("r","V"), "assignment Y? :=", m.close(g["Y"], rd))
