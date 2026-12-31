"""madGLP when a reader comes back to its anchor after its writer was assigned.  Lean T4, 2026-12-31.
python3 -I own.py ../both-ends-2026-12-29 ../both-ends-2026-12-29/madglp-check-with-request.py RULE FROM TO [KEYWORDS]
RULE: text    IGLP 681e572: the request of the anchor to itself is held at both ends
      request it is not held, and at its Send the anchor records itself as a holder (the change that Veil proposes)
      record  no request: Localize records the anchor as a holder, and a pending value is addressed to it, undelivered
      nothing no request and no record; the runs are to fail
      pending the rule of GLP T25: if the value is pending, Localize puts its localization in the place of the name, and
              removes the value; the rest is as in text
      join    pending, and if the goal global_send of the name has a term, Localize puts the term there and removes the
              goal; no link of an agent with itself may stay, and Globalize may forward no name of the agent itself
BIAS=1 gives more readers that come back, and BIAS=2 also more values inside values.  SLOW=1 delays the goals
global_send, and gives more runs than madGLP has.  RESTART=1 runs it with the saves and restarts of ../restart-2026-12-31/restart.py."""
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
base=sub(base,"            if x[0]!='N': return x\n            _,k,o,i=x;v=s.new(q)","""            if x[0]!='N': return x
            if RULE in('pending','join') and x[1]=='r' and x[2]==q:
                vs=[m for m in a.M if m['k']=='val' and m['n']==x]
                gs=[g for g in a.A if g[1][1]=='global_send' and un(g[1][3])==x and g[1][2][0]!='R']
                if vs:
                    a.M=[m for m in a.M if not(m['k']=='val' and m['n']==x)]
                    s.stat('valueJoin');s.stat('valueJoin, copies %d'%len(vs))
                    for y in walk(vs[0]['t']):
                        if y[0]=='N': s.stat('valueJoin, name '+('of p ' if y[2]==q else 'of another ')+y[1])
                    s.inval=getattr(s,'inval',0)+1;u,rr=s.localize(q,q,vs[0]['t']);s.inval-=1;rep.extend(rr);return u
                if gs and RULE=='join':
                    assert len(gs)==1;a.A=[g for g in a.A if g is not gs[0]];s.stat('goalJoin');s.stat(('goalJoin inside a value' if getattr(s,'inval',0) else 'goalJoin of a call to itself') if snd==q else 'goalJoin of a message');return gs[0][1][2]
            _,k,o,i=x;v=s.new(q)""")
base=sub(base,"            if o==q:\n                s.stat('own')","            if o==q:\n                assert RULE!='join',('link of an agent with itself',x)\n                s.stat('own');s.stat('own, inside a value') if getattr(s,'inval',0) else None")
base=sub(base,"                    if e[1]==p:\n                        a.H['hold']","                    if e[1]==p:\n                        assert RULE!='join',('own name forwarded',n)\n                        a.H['hold']")
# a writer name that comes back to its anchor is always joined, so no record has the agent itself as its anchor
base=sub(base,"            if k=='w':\n                a.U[v]","            if k=='w':\n                assert o!=q,('own writer not joined',x)\n                a.U[v]")
# BIAS=1: more pairs, values and sends, so that more readers come back
if 'BIAS' in os.environ: base=sub(base,"CM=['newpair','send','fill','fillf','fillg','alias','open','wait','rot','rot3','pack','unpack','ask','give','take','inner']","CM=['newpair','fill','fillg','fillf','rot','rot','send','alias']")
if os.environ.get('BIAS')=='2': base=sub(base,"CM=['newpair','fill','fillg','fillf','rot','rot','send','alias']","CM=['newpair','fillg','fillg','fill','rot','rot3','send','send']")
# SLOW=1: a goal global_send of an even index that has a value goes to the back of the queue 98 times of 100, so that names come back meanwhile
if 'SLOW' in os.environ: base=sub(base,"            n=un(g[3]);s.gsv=None","            if un(g[3])[3]%2==0 and s.rng.random()<.98: a.A.append((i,g));return []\n            n=un(g[3]);s.gsv=None")
base="RULE=%r\n"%RULE+base
import tempfile
f=tempfile.NamedTemporaryFile('w',suffix='.py',delete=False);f.write(base);f.close()
if 'RESTART' in os.environ:
    p=D+'/../restart-2026-12-31/restart.py'; sys.argv=[p,D,f.name]+rest
    exec(compile(open(p).read(),p,'exec'),{'__name__':'__main__'})
else:
    j=sub(src0,"if not(m['k']=='req' and m['n']==n)]","if not(m['k']=='req' and m['n']==n and m['held'])]")
    if rest==['CASE']:
        sys.argv=['join.py',f.name];g={'__name__':'M'};exec(compile(j,'join.py','exec'),g);M={'__name__':'J'};exec(compile(g['src'],'joined','exec'),M)
        c={};exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'case.py')).read(),c);c['case'](M);os.unlink(f.name);sys.exit()
    sys.argv=['join.py',f.name]+rest
    exec(compile(j,'join.py','exec'),{'__name__':'__main__'})
os.unlink(f.name)
