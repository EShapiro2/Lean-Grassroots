"""madGLP in which each agent has a program of its own, checked against maGLP in which Reduce p is over the program of p.
Lean T4, 2026-12-31, for GLP #24.  It runs join.py of docs/both-ends-2026-12-29 with a random program for each agent:
for some commands of the person the agent has a clause that only passes over the command, and the clauses are in an order of the agent.
python3 -I two-programs.py ../both-ends-2026-12-29 0 2000 "dict(n=40,sends=12)" """
import sys,random
D=sys.argv[1]; a,b=int(sys.argv[2]),int(sys.argv[3]); kw=eval(sys.argv[4]) if len(sys.argv)>4 else {}
sys.argv=['join.py',D+'/madglp-check-with-request.py']
g={'__name__':'M'}; exec(compile(open(D+'/join.py').read(),'join.py','exec'),g); src=g['src']
def sub(x,y,n=1):
    global src
    assert src.count(x)==n,(src.count(x),x); src=src.replace(x,y)
sub("    def red(s,p):\n","    def red(s,p):\n        PROG.at=p\n")
sub("                if g[1] not in('person','network'):\n","                PROG.at=q\n                if g[1] not in('person','network'):\n")
sub("def match(g,h):","PROG=Own(PROG)\ndef match(g,h):")
def skip(x):
    c=x[0][2][2]; c=c[1]+'(_)'*(len(c)-2)
    p=M['parse']; return p('d([%s|U],N,V?,O?,St)'%c)[0],p('d(U?,N?,V,O,St?)')
class Own:
    def __init__(s,all): s.all=all; s.at=None; s.of={}
    def draw(s,seed,P):
        r=random.Random('programs%d'%seed)
        for p in P:
            c=[skip(x) if x[0][1]=='d' and x[0][2][0]=='S' and r.random()<.3 else x for x in s.all[1:]]; r.shuffle(c); s.of[p]=s.all[:1]+c
    def __iter__(s): return iter(s.of[s.at])
    def __getitem__(s,k): return s.of[s.at][k]
    def __len__(s): return len(s.of[s.at])
M={'__name__':'J','Own':Own}; exec(compile(src,'joined','exec'),M)
tot={};res={}
for sd in range(a,b):
    M['PROG'].draw(sd,'pqr')
    try: m,r=M['run'](sd,**kw)
    except AssertionError as x: r='FAIL'; print('seed',sd,'FAIL',str(x)[:400])
    else:
        for k,v in m.stats.items():
            if not k.startswith('clause'): tot[k]=tot.get(k,0)+v
    res[r]=res.get(r,0)+1
print(res); print(dict(sorted(tot.items())))
