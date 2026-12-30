"""Agent p exports V?, assigns V := Y?, and exports the writer Y: the index rule of Globalize in Definition Globalize of CGLP bcb4ad2.
python3 -I alias.py CHECK.py.  Lean T3, 2026-12-30."""
import sys,random
from collections import Counter
src=open(sys.argv[1]).read(); g={'__name__':'M'}; exec(compile(src,'c','exec'),g)
S,R,cons,Mad,walk=g['S'],g['R'],g['cons'],g['Mad'],g['walk']
def go(seed):
    rng=random.Random(seed);P='pqr' if seed%2 else 'pq';m=Mad(P,rng)
    q2=rng.choice(P)
    seq=[S(c) for c in 'newpair rot'.split()]+[S('send',S('q'))]+[S(c) for c in 'newpair rot3 rot alias'.split()]+[S('send',S(q2))]
    left={p:([*seq] if p=='p' else [rng.choice([S('fill'),S('fillf'),S('fillg'),S('rot'),S('pack'),S('unpack'),S('wait'),S('inner'),S('send',S(rng.choice(P)))]) for _ in range(8)]) for p in P}
    left['p']+= [S('fill'),S('rot'),S('fill')]
    while True:
        E=m.enabled(); I=[]
        for p in P:
            if m.a[p].started and left[p] and any(t[1]=='person' for i,t in m.a[p].F): I.append(p)
        if not E and not I: break
        if I and (not E or rng.random()<.3):
            p=rng.choice(I);u=next(t for i,t in m.a[p].F if t[1]=='person')[3]
            while u[0]=='S': u=u[3]
            e=('input',p,u[1],cons(left[p].pop(0),R(m.new(p))))
        else: e=rng.choice(E)
        m.step(e)
    m.live_end();return m
c=Counter();T=Counter();first={}
for s in range(int(sys.argv[2])):
    try: m=go(s);c['ok']+=1;T.update(m.stats)
    except g['Cyclic']: c['cyclic']+=1
    except AssertionError as x: c['FAIL']+=1;first.setdefault('seed %d'%s,str(x)[:700])
print(c,{k:T[k] for k in T if not k.startswith('clause')})
for k in list(first)[:4]: print(k,first[k])
