"""Step 4 of the mapping pi of File 2, item 43, as written: a reader that stays in its goal in the rest of the run.
Lean T3, 2026-12-29.  python3 -I step4.py CHECK.py FROM TO [KEYWORDS] [cut]
Each run is made twice.  The first time gives, for each configuration, the readers and reader names that stay.  The second
time does steps 3 and 4 with them after each transition, and checks claims 1 and 3 of Lemma (Images).  With "cut" the run r'
is a random prefix of the run, and not the whole of it."""
import sys,random
src=open(sys.argv[1]).read()
def sub(a,b):
    global src
    assert src.count(a)==1,(src.count(a),a); src=src.replace(a,b)
sub("    def finish(s):","    def finish0(s):")
sub("s.live_end" if 0 else "m.live_end();return m,'end'","return m,'end'")
g={'__name__':'M'}; exec(compile(src,'check','exec'),g)
Mad,run,walk,Cyclic=g['Mad'],g['run'],g['walk'],g['Cyclic']
def places(t,pre=()):
    if t[0]=='S':
        for i,x in enumerate(t[2:]): yield from places(x,pre+(i,))
    elif t[0]=='R' or t[0]=='N' and t[1]=='r': yield pre,t
class Stop(Exception): pass
mode={}
def finish(s):
    if mode['pass']==1:
        mode['snap'].append({(q,i,pl,u) for q in s.P for i,t in s.goals(q).items() for pl,u in places(t)})
        return s.finish0()
    k=mode['k'];mode['k']+=1; stay=mode['stay'][k]
    if stay-mode['seen']: s.stat('stays')
    def comm(q,x):
        own=[r for r in s.P if x[1] in s.sig[r]];assert len(own)==1,('not pending',x)
        s.stat('comm' if own[0]==q else 'commpq');return own[0]
    while True:
        n=0
        for q in s.P:
            gs=s.goals(q);assert set(gs)==set(s.G[q])
            for i in gs:
                def rec(c,t,pl):
                    nonlocal n
                    if t[0]=='R':
                        if (q,i,pl,c) in stay:
                            own=[r for r in s.P if t[1] in s.sig[r]]        # step 4
                            if own and s.sig[own[0]][t[1]][0]=='R': n+=1;s.stat('step4');return s.sig[own[0]].pop(t[1])
                        elif t!=s.img(c): n+=1;return s.sig[comm(q,t)].pop(t[1])      # step 3
                        return t
                    if t[0]=='S' and c[0]=='S':
                        assert t[1]==c[1] and len(t)==len(c),(c,t)
                        return t[:2]+tuple(rec(x,y,pl+(j,)) for j,(x,y) in enumerate(zip(c[2:],t[2:])))
                    return t
                s.G[q][i]=rec(gs[i],s.G[q][i],())
        if not n: break
    def unf(x,y):
        while x!=y:
            if x[0]!='R' or x[1] not in s.asg: return False
            x=s.asg[x[1]]
        return True
    def claim1(q,i,c,t,pl):
        if c[0]=='S': return t[0]=='S' and c[1]==t[1] and len(c)==len(t) and all(claim1(q,i,x,y,pl+(j,)) for j,(x,y) in enumerate(zip(c[2:],t[2:])))
        if (q,i,pl,c) in stay:
            if t!=s.img(c): s.stat('ahead')
            return t[0]=='R' and unf(s.img(c),t)
        return s.img(c)==t
    seen=set()
    for q in s.P:
        H={}
        for i,t in s.goals(q).items():
            assert claim1(q,i,t,s.G[q][i],()),('claim 1',q,i,t,s.G[q][i])
            for x in walk(t):
                if x[0]!='N': assert H.setdefault(s.nu[x[1]],x[1])==x[1],('claim 3',q,x)
            for x in walk(s.G[q][i]): assert x not in seen,('SO',x);seen.add(x)
    if mode['k']==len(mode['stay']):
        if mode['whole']: 
            save={q:dict(s.G[q]) for q in s.P}; s.live_end(); assert save=={q:dict(s.G[q]) for q in s.P},'step 4 was not complete'
        raise Stop
Mad.finish=finish
def one(sd,kw,cut):
    def go():
        try: return run(sd,**kw)
        except Stop: return None,'cut'
    mode.clear();mode.update({'pass':1,'snap':[],'cut':0}); m,r=go()
    if cut: 
        n=len(mode['snap']);c=random.Random(sd).randrange(1,n+1);mode['snap']=mode['snap'][:c]
    snap=mode['snap'];stay=[None]*len(snap);cur=None
    for k in range(len(snap)-1,-1,-1): cur=stay[k]=snap[k] if cur is None else snap[k]&cur
    if r!='end' and not cut: return None,r
    mode.update({'pass':2,'stay':stay,'k':0,'seen':set(),'whole':r=='end' and not cut})
    box={};old=Mad.__init__
    def init(s,*a): old(s,*a);box['m']=s
    Mad.__init__=init
    try: x=go()
    finally: Mad.__init__=old
    return box['m'],('cyclic' if x[1]=='cyclic' else r if not cut else 'cut')
a,b=int(sys.argv[2]),int(sys.argv[3]);kw=eval(sys.argv[4]) if len(sys.argv)>4 else {};cut='cut' in sys.argv[5:]
tot={};res={}
for sd in range(a,b):
    try: m,r=one(sd,kw,cut)
    except AssertionError as x:
      if 'tb' in sys.argv: import traceback;traceback.print_exc()
      print('seed',sd,'FAIL',str(x)[:700]);r='FAIL';m=None
    res[r]=res.get(r,0)+1
    if m:
        for k,v in m.stats.items(): tot[k]=tot.get(k,0)+v
print(res);print({k:v for k,v in sorted(tot.items()) if not k.startswith('clause')})
