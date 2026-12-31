"""madGLP when a reader comes back to its anchor after its writer was assigned.  Lean T4, 2026-12-31.
python3 -I own.py ../both-ends-2026-12-29 ../both-ends-2026-12-29/madglp-check-with-request.py RULE FROM TO [KEYWORDS]
RULE: text    IGLP 681e572: the request of the anchor to itself is held at both ends
      request it is not held, and at its Send the anchor records itself as a holder (the change that Veil proposes)
      record  no request: Localize records the anchor as a holder, and a pending value is addressed to it, undelivered
      nothing no request and no record; the runs are to fail
BIAS=1 gives more readers that come back.  RESTART=1 runs it with the saves and restarts of ../restart-2026-12-31/restart.py."""
import sys,os
D,CHECK,RULE=sys.argv[1:4]; rest=sys.argv[4:]
src0=open(D+'/join.py').read(); base=open(CHECK).read()
def sub(t,a,b):
    assert t.count(a)==1,(t.count(a),a); return t.replace(a,b)
base=sub(base,"            if snd==o and again:","""            if o==q:
                s.stat('own')
                n0=[g for _,g in a.A+[y for y,_ in a.S] if g[1]=='global_send' and un(g[3])==x]
                s.stat('own, value pending' if any(m['k']=='val' and m['n']==x for m in a.M) else 'own, value not sent' if n0 else 'own, link closed')
            if o==q and RULE in('record','nothing'):
                if RULE=='record':
                    h=a.H['hold'].setdefault(x,[])
                    if q not in h: h.append(q)
                    s.resend(q,x,q)
                return R(v)
            if o==q and RULE=='request' and snd!=o:
                a.M.append(dict(k='req',n=x,to=o,und=True,held=False,pend=False));return R(v)
            if snd==o and again:""")
base=sub(base,"            if p in b.H['hold'].get(n,[]):","""            if RULE=='request' and p==q and p not in b.H['hold'].setdefault(n,[]): b.H['hold'][n].append(p)
            if p in b.H['hold'].get(n,[]):""")
# a writer name that comes back to its anchor is always joined, so no record has the agent itself as its anchor
base=sub(base,"            if k=='w':\n                a.U[v]","            if k=='w':\n                assert o!=q,('own writer not joined',x)\n                a.U[v]")
# BIAS=1: more pairs, values and sends, so that more readers come back
if 'BIAS' in os.environ: base=sub(base,"CM=['newpair','send','fill','fillf','fillg','alias','open','wait','rot','rot3','pack','unpack','ask','give','take','inner']","CM=['newpair','fill','fillg','fillf','rot','rot','send','alias']")
base="RULE=%r\n"%RULE+base
import tempfile
f=tempfile.NamedTemporaryFile('w',suffix='.py',delete=False);f.write(base);f.close()
if 'RESTART' in os.environ:
    p=D+'/../restart-2026-12-31/restart.py'; sys.argv=[p,D,f.name]+rest
    exec(compile(open(p).read(),p,'exec'),{'__name__':'__main__'})
else:
    j=sub(src0,"if not(m['k']=='req' and m['n']==n)]","if not(m['k']=='req' and m['n']==n and m['held'])]")
    sys.argv=['join.py',f.name]+rest
    exec(compile(j,'join.py','exec'),{'__name__':'__main__'})
os.unlink(f.name)
