"""madGLP with a save at rest and restarts, checked against a run of madGLP.  Lean T4, 2026-12-31.
python3 -I restart.py ../both-ends-2026-12-29 ../both-ends-2026-12-29/madglp-check-with-request.py 0 2000 "dict(n=40,sends=12)"
LITERAL=1: a request gets a copy only of a value that was delivered, as IGLP 64ab44d has it.  JOIN=1: a join removes also a
request that is not held, as IGLP 64ab44d has it.
A is the run: only what is saved is in it, and each of its steps is checked against maGLP by the program of GLP T24
and Lean T3.  B is the application of one agent since its last save.  The agent takes a batch of transitions in B; then
it saves, and the batch is put in the run at once, or its application ends, and the batch is lost.  While a batch is
open the other agents go on.  At a save the state of the agent in the run and in B must agree, up to the marks
undelivered and pending.  A message leaves an agent only from A.  Delivered messages come again at random."""
import sys,copy,random,os
D,CHECK=sys.argv[1],sys.argv[2]; a0,b0=int(sys.argv[3]),int(sys.argv[4]); KW=eval(sys.argv[5]) if len(sys.argv)>5 else {}
sys.argv=['join.py',CHECK]
g={'__name__':'M'}; exec(compile(open(D+'/join.py').read(),'join.py','exec'),g)
src=g['src']
def sub(a,b):
    global src
    assert src.count(a)==1,(src.count(a),a); src=src.replace(a,b)
if 'JOIN' not in os.environ: sub("if not(m['k']=='req' and m['n']==n)]","if not(m['k']=='req' and m['n']==n and m['held'])]")
if 'LITERAL' in os.environ: sub("if m['k']=='val' and m['n']==n and m['pend']:","if m['k']=='val' and m['n']==n and m['pend'] and not m['und']:")
# the variables of an agent are numbered by the agent, so that a lost batch gives its numbers back
sub("s.nv+=1;v=s.nv;s.nu[v]=v;s.owner[v]=p;return v","a=s.a[p];a.nv=getattr(a,'nv',0)+1;v=p+str(a.nv);s.nu[v]=v;s.owner[v]=p;return v")
M={'__name__':'J'}; exec(compile(src,'joined','exec'),M)
Mad,Cyclic,cons,S,R,W,walk,CM=(M[k] for k in('Mad','Cyclic','cons','S','R','W','walk','CM'))
mid=lambda p,m:(p,m['k'],m.get('n'),m['to'],m.get('ser'))
def local(m,p):
    a=m.a[p]
    ms=sorted((repr((mid(p,x),x['t'] if 't' in x else None,x['held'])) for x in a.M))
    return (a.A,a.S,a.F,a.W,a.U,ms,{k:({x:y for x,y in v.items() if y} if isinstance(v,dict) else v) for k,v in a.H.items()},a.ng,a.ni,getattr(a,'nv',0),a.started)
def same(A,B,p,done):
    """the run A and the application B agree at p.  B may still have a message whose Send is in the run since B began:
    the application sends it again, and it is a repeat"""
    x,y=local(A,p),local(B,p)
    if x[:5]+x[6:]!=y[:5]+y[6:]: return False
    more=list(y[5])
    for m in x[5]:
        if m not in more: return False
        more.remove(m)
    ids=[repr(k)[:-1] for k,_ in done]
    if more: st('sent again')
    return all(any(m.startswith('('+i) for i in ids) for m in more)
def play(m,p,ev):
    """one transition of p, named so that it can be put in another state"""
    if ev[0]=='in':
        for _ in range(ev[3]): m.new(p)
        m.step(('input',p,ev[1],ev[2]))
    elif ev[0]=='recv':
        r=ev[1][0]
        c=[x for x in m.a[r].M if mid(r,x)==ev[1]]
        c=[x for x in c if x['und'] and not x['held']]       # two equal requests are one message of the set M_p
        if not c and ev[1][1]=='val' and ev[1][2][1]=='r' and ev[1][2] in m.a[p].H['gone'] and not m.entry(m.a[p],ev[1][2]):
            st('dropped, acknowledged by another'); return    # its sender removed it at an acknowledgement; p drops it
        assert c and (len(c)==1 or ev[1][1]=='req'),('no message undelivered',ev[1],len(c)); x=c[0]
        m.step(('send',r,x))
    else: m.step((ev[0],p))
def inputs(B,p,rng,sends):
    gs=next((t for i,t in B.a[p].F+B.a[p].A if t[1]=='person'),None)
    if gs is None: return None
    ws=[x[1] for x in walk(gs[2]) if x[0]=='W']; n0=getattr(B.a[p],'nv',0)
    if ws and rng.random()<.5:
        X=rng.choice(ws);v=B.new(p);T=rng.choice([S('a'),S('f',S('a')),R(v),S('f',R(v)),S('f',W(v))])
    else:
        u=gs[3]
        while u[0]=='S': u=u[3]
        X=u[1];c=rng.choice(CM+['send']*sends+['newpair']*2);q=rng.choice(B.P);y=B.new(p)
        C=S('send',S(q)) if c=='send' else S('take',R(y)) if c=='take' else S(c)
        T=cons(C,R(B.new(p)))
    k=B.a[p].nv-n0; B.a[p].nv=n0
    return('in',X,T,k)
ST={}
def st(k): ST[k]=ST.get(k,0)+1
def run(seed,P='pqr',n=12,sends=8,crash=.25,dup=.3):
    rng=random.Random(seed);A=Mad(P,rng);open_={};left=n;done=[];steps=0
    while True:
        steps+=1
        if steps>3000: return A,'long'
        ps=[p for p in P if p in open_ or left>0 or enab(A,p)]
        if not ps: break
        p=rng.choice(ps)
        if p not in open_:
            B=copy.deepcopy(A)
            for x in B.a[p].M:            # the marks of the saved state may be older or newer than those of the run
                if x['k']=='val' and x['pend'] and rng.random()<.3: x['und']=not x['und']; st('mark')
            open_[p]=(B,[])
        B,evs=open_[p]
        es=enab(B,p,A)
        used={e[1] for e in evs if e[0]=='recv'}
        es=[e for e in es if e[0]!='recv' or e[1] not in used]
        if left>0 and B.a[p].started and rng.random()<.35:
            e=inputs(B,p,rng,sends)
            if e: es=[e]; left-=1
        if es and not(evs and rng.random()<.06):
            e=rng.choice(es)
            if e[0]=='recv':
                N=copy.deepcopy(A)          # the other agents may have gone on: put the batch after what they saved
                for x in evs: play(N,p,x)
                assert same(N,B,p,done),('commute',p,local(N,p),local(B,p)); st('moved')
                B=N
            try: play(B,p,e)
            except Cyclic: return A,'cyclic'
            evs.append(e);open_[p]=(B,evs);continue
        # at rest: save, or the application ends and the batch is lost
        del open_[p]
        if not evs: continue
        if rng.random()<crash: st('lost'); ST['lost steps']=ST.get('lost steps',0)+len(evs); continue
        for x in evs:
            if x[0]=='recv': r=x[1][0]; done.append((x[1],copy.deepcopy(next(y for y in A.a[r].M if mid(r,y)==x[1])) if any(mid(r,y)==x[1] for y in A.a[r].M) else None))
            play(A,p,x)
        assert same(A,B,p,done),('save',p,local(A,p),local(B,p)); st('save')
        if done and rng.random()<dup:
            k,m=rng.choice(done)
            if m and not any(mid(k[0],y)==k and y['und'] for y in A.a[k[0]].M): repeat(A,k,m)
    A.live_end();return A,'end'
def enab(X,p,layer=None):
    """the transitions of p in X; its messages come from the saved states of the others"""
    L=layer or X;E=[]
    a=X.a[p]
    if not a.started: return[('start',)]
    if a.A: E.append(('red',))
    for r in X.P:
        for m in (X if r==p else L).a[r].M:
            if m['to']==p and m['und'] and not m['held']:
                if m['k']=='val' and m['n'][1]=='r' and not(X.entry(a,m['n']) or m['n'] in a.H['gone']): continue
                E.append(('recv',mid(r,m)))
    return E
def repeat(A,k,m):
    """the message comes a second time, after its Send"""
    if m['k']=='cold': st('repeat cold'); return      # dropped by its serial
    q=k[3]; C=copy.deepcopy(A)
    if m['k']=='val' and m['n'][1]=='w':
        assert m['n'][3] not in C.a[q].W,('writer index in use',m['n']); st('repeat w'); return
    if m['k']=='ack' and not any(x['k']=='val' and x['n']==m['n'] for x in C.a[q].M): st('repeat ack'); return
    b=[local(C,p) for p in C.P]; x=dict(m,pend=False,und=True,held=False)
    if m['k']=='val' and C.entry(C.a[q],m['n']): st('repeat val, reader is back'); return   # it is the value of the reader
    C.dsend(k[0],x); st('repeat '+m['k'])
    c=[local(C,p) for p in C.P]
    if m['k']!='req': assert b==c,('repeat changes',k)
    else: assert [y[:5]+y[7:] for y in b]==[y[:5]+y[7:] for y in c],('repeat changes',k)
if __name__=='__main__':
    res={}
    for sd in range(a0,b0):
        try: m,r=run(sd,**KW)
        except AssertionError as x: print('seed',sd,'FAIL',str(x)[:700]); r='FAIL'
        except Cyclic: r='cyclic'
        res[r]=res.get(r,0)+1
        if r!='FAIL':
            for k,v in m.stats.items(): ST[k]=ST.get(k,0)+v
    print(res);print(dict(sorted(ST.items())))
