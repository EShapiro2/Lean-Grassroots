"""One variable pair (X,X?) of an anchor a, in every order of the transactions: Definitions (Globalize), (Localize) with the
join, (madGLP Send), Requests and Acknowledgements, and Held Links of File 2 (GLP-ICLP-2026 9129953).  Lean T3, 2026-12-29.
python3 -I onepair.py AGENTS EXPORTS [variant ...]
It visits every state with at most EXPORTS exports of an end, for a value of X that is no variable.  In each state it checks
claim 3 of Lemma (Images): the home of the pair, by the two bullets and the index.  In each state with no Send, no
authorisation and no global_send enabled it checks Delivery: a reader whose writer is assigned has the value.
A pair that is joined at an agent that is not a is a new pair of that agent, so the search ends there.
Variants: keepreq   a forward leaves a held request where it is (the text does not say that it goes)
          norec     without repair 1, nohome without repair 2, noagain without repair 3, noindex a new index at each export,
          closed  a join at the anchor closes the link for ever."""
import sys
AG=sys.argv[1];BUD=int(sys.argv[2]);V=set(sys.argv[3:]);a=AG[0]
E=frozenset()
# n, entry (i,o), goal (j,s), W, R, holders (j,q), had (j,q), reqs (j,q,held), acks (j,q), pend j, und dests, queue of (j,q), kept (j,q), wv, budget
F='n entry goal W R hold had reqs acks pend und queue kept wv bud'.split()
from collections import namedtuple
S=namedtuple('S',F)
s0=S(1,None,None,'home','home',E,E,E,E,None,E,(),E,None,BUD)
def locR(s,q,j,src):
    if q!=a and s.W[0]=='l' and s.W[1]==q and s.W[2]==j: return 'joined'
    if q==a and s.goal and s.goal[0]==j and s.W!='X': return s._replace(R='home',goal=None,hold=s.hold|({(j,'closed')} if 'closed' in V else E))
    r=s.reqs
    if src!=a: r=r|{(j,q,True)}
    elif (j,q) in s.had and 'noagain' not in V: r=r|{(j,q,False)}
    return s._replace(R=('l',q,j,src),reqs=r,had=s.had-{(j,q)})
def locW(s,q,i,src):
    if q==a: assert s.entry[0]==i;return s._replace(W='home',entry=None)
    if s.R[0]=='l' and s.R[1]==q and s.R[2]==i: return 'joined'
    return s._replace(W=('l',q,i,src))
def apply(s): return s._replace(R='A')
def known(s):                       # X is assigned at a
    s=s._replace(W='X',wv=None,entry=None)
    return s._replace(R='A') if s.R=='home' else s
def fair(s):
    if s.R[0]=='m': 
        _,j,src,d,c=s.R;t=locR(s,d,j,src)
        yield 'locR',t if t=='joined' or not c else t._replace(acks=t.acks|{(j,d)})
    if s.W[0]=='m': yield 'locW',locW(s,s.W[3],s.W[1],s.W[2])
    if s.W=='X' and s.goal: yield 'fire',s._replace(goal=None,pend=s.goal[0],und=frozenset({s.goal[1]}|{q for j,q in s.hold if j==s.goal[0] and q in AG}))
    if s.wv:
        i,q,st=s.wv
        if st=='held': yield 'authW',s._replace(wv=(i,q,'und'))
        elif st=='und': yield 'val',(known(s) if s.entry[1]==q else s._replace(wv=(i,q,'ath')))
        else: yield 'authA',known(s)
    for r in s.reqs:
        j,q,h=r;t=s._replace(reqs=s.reqs-{r})
        if h:
            t=t._replace(reqs=t.reqs|{(j,q,False)})
            yield 'authR',apply(t) if (j,q) in s.kept and s.R[:3]==('l',q,j) else t
        else:
            if (j,'closed') in s.hold or not(s.pend==j or s.goal and s.goal[0]==j): yield 'req',t
            elif (j,q) in s.hold: yield 'req',t._replace(und=t.und|{q}) if s.pend==j and 'norec' not in V else t
            elif (j,q) in s.queue: yield 'req',t
            else: yield 'req',t._replace(queue=t.queue+((j,q),))
    if s.queue:
        j,q=s.queue[0];t=s._replace(queue=s.queue[1:],hold=s.hold|{(j,q)});yield 'authQ',t._replace(und=t.und|{q}) if s.pend==j else t
    for k in s.acks:
        j,q=k;t=s._replace(acks=s.acks-{k},hold=s.hold|{k});yield 'ack',t._replace(und=t.und|{q}) if s.pend==j else t
    for d in s.und:
        j=s.pend;t=s._replace(und=s.und-{d})
        if s.R[:3]==('l',d,j): yield 'value',t._replace(kept=t.kept|{(j,d)}) if (j,d,True) in s.reqs else apply(t)
        elif (j,d) in s.had: yield 'drop',t
def free(s):
    if s.W=='home': yield known(s._replace(entry=None))
    if s.W[0]=='l': yield s._replace(W='sent',wv=(s.W[2],s.W[1],'held' if s.W[3]!=a else 'und'))
    if not s.bud: return
    b=s.bud-1
    if s.W=='home':
        i=s.goal[0] if s.goal and 'noindex' not in V else s.n
        for d in AG: yield s._replace(n=max(s.n,i+1),entry=(i,d),W=('m',i,a,d),bud=b)
    if s.W[0]=='l':
        for d in AG: yield s._replace(W=('m',s.W[2],s.W[1],d),bud=b)
    if s.R=='home':
        j=s.entry[0] if s.entry and 'noindex' not in V else s.n
        for d in AG:
            yield s._replace(n=max(s.n,j+1),goal=(j,d),R=('m',j,a,d,False),bud=b)
            for e in AG:            # in a value for a reader name, that another holder e applies: its ack records e
                if e!=d: yield s._replace(n=max(s.n,j+1),goal=(j,d),R=('m',j,a,e,True),bud=b)
    if s.R[0]=='l':
        _,q,j,src=s.R
        t=s._replace(had=s.had|{(j,q)},kept=s.kept-{(j,q)},bud=b)
        if 'keepreq' not in V: t=t._replace(reqs=t.reqs-{(j,q,True),(j,q,False)})
        for d in AG:
            u=t._replace(R=('m',j,q,d,False))
            if q==a and 'nohome' not in V: u=u._replace(hold=u.hold|{(j,d)},und=u.und|({d} if u.pend==j else set()))
            yield u
def check(s):
    """claim 3"""
    if s.W in('X','sent'): return
    nm=lambda e:None if e=='home' else e[1] if e[0]=='m' else e[2]
    i,j=nm(s.W),nm(s.R)
    assert (s.entry[0] if s.entry else None)==i,('entry',s)
    assert (s.goal[0] if s.goal else None)==j,('goal',s)
    if i and j: assert i==j,('index',s)
    if s.W[0]=='l' and s.R[0]=='l': assert s.W[1]!=s.R[1],('two pairs',s)
    if s.W[0]=='l': assert s.W[1]!=a
    if s.R[0]=='l': assert s.R[1]!=a
seen={s0:None};todo=[s0];nj=quiet=0;ev={}
def trace(s):
    L=[]
    while s: L.append(s);s=seen[s]
    return '\n'.join(map(str,L[::-1]))
while todo:
    s=todo.pop()
    try: check(s)
    except AssertionError as x: print('CLAIM 3 FAILS',x.args[0][0]);print(trace(s));break
    if s.R=='A': continue
    L=list(fair(s))
    if not L:
        quiet+=1
        if s.W=='X': print('DELIVERY FAILS after',len(seen),'states');print(trace(s));break
    for k,_ in L: ev[k]=ev.get(k,0)+1
    for t in [t for _,t in L]+list(free(s)):
        if t=='joined': nj+=1;continue
        if t not in seen: seen[t]=s;todo.append(t)
else: print('agents',AG,'exports',BUD,sorted(V),'states',len(seen),'joins at another agent',nj,'quiet',quiet,'no failure',ev)
