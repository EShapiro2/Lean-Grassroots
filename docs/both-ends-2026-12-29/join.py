"""madGLP in which the two ends of a pair have one index, and Localize joins them when both are at the agent.
Lean T3, 2026-12-29.  It changes the program of GLP T24, madglp-check-2026-12-29.py, given as the first argument.
maGLP has the original Reduce with sigma u tau.  python3 -I join.py CHECK.py FROM TO [KEYWORDS]"""
import sys, itertools
src=open(sys.argv[1]).read()
def sub(a,b,n=1):
    global src
    assert src.count(a)==n,(src.count(a),a); src=src.replace(a,b)
# the original Reduce in maGLP
if 'B2=[s.img(mu(t)) for t in B]' in src: sub('B2=[s.img(mu(t)) for t in B]','B2=[close(s.img(t),sg2) for t in B]')
# Globalize: the second end of a pair gets the index of the first
sub("i=a.ni;a.ni+=1;a.W[i]=(x[1],q);n=('N','w',p,i);s.namev[n]=x;return n",
"""i=s.gsidx(p,x[1])
                if i is None: i=a.ni;a.ni+=1
                else: s.stat('sameIndex')
                assert i not in a.W;a.W[i]=(x[1],q);n=('N','w',p,i);s.namev[n]=x;return n""")
sub("i=a.ni;a.ni+=1;n=('N','r',p,i);s.namev[n]=x\n",
"""i=next((k for k,e in a.W.items() if k and len(e)==2 and e[0]==x[1]),None)
            if i is None: i=a.ni;a.ni+=1
            else: s.stat('sameIndex')
            n=('N','r',p,i);s.namev[n]=x\n""")
sub("    def resend(s,p,n,q):","""    def gsidx(s,p,v):
        for i,g in s.a[p].A+[y for y,_ in s.a[p].S]:
            if g[1]=='global_send' and g[2]==R(v):
                n=un(g[3])
                if n[1]=='r' and n[2]==p and s.namev[n]==R(v): return n[3]   # the index of this pair, not of a pair whose value is v?
    def unhold(s,q,n):
        \"\"\"the end n of q is joined: its request is not sent, and its report has no effect\"\"\"
        b=s.a[q];b.M=[m for m in b.M if not(m['k']=='req' and m['n']==n)]
        b.H.get('endheld',set()).discard(n);b.H['gone'].add(n)
    def join(s,q,x):
        \"\"\"the variable at q for the name x, if q has the other end of its pair\"\"\"
        b=s.a[q];_,k,o,i=x
        def close(v):
            # both links with the anchor o end: q tells it by the message gone of the paper
            for c in 'wr': b.M.append(dict(k='gone',n=('N',c,o,i),t=None,to=o,und=True,held=False,pend=False))
            return v
        if k=='w':
            if o==q:
                v=b.W.pop(i)[0];s.stat('joinHomeW');return W(v)
            j=s.entry(b,('N','r',o,i))
            if j is not None:
                v=b.W.pop(j)[0];s.unhold(q,('N','r',o,i));s.stat('joinW');return close(W(v))
        else:
            if o==q:
                for i2,g in b.A+[y for y,_ in b.S]:
                    if g[1]=='global_send' and un(g[3])==x and g[2][0]=='R':
                        v=g[2][1];s.dropgs(q,v);s.stat('joinHomeR');return R(v)
            for v,r in list(b.U.items()):
                if (r[0],r[1])==(o,i):
                    # the reader that the goal global_send for the writer waits for; it is v? if v has no value
                    y=next((g[2] for _,g in b.A+[y for y,_ in b.S] if g[1]=='global_send' and un(g[3])==('N','w',o,i)),None)
                    if y is None or y[0]!='R': return
                    del b.U[v];s.dropgs(q,y[1]);s.stat('joinR');return close(y)
    def resend(s,p,n,q):""")
sub("_,k,o,i=x;v=s.new(q)","""_,k,o,i=x
            y=s.join(q,x)
            if y: return y
            v=s.new(q)""")
sub("        n=m['n']\n        if k=='val':","""        n=m['n']
        if k=='gone':
            if n[1]=='w':
                if len(b.W.get(n[3],()))==2: del b.W[n[3]];s.stat('goneW')
            else:
                y=next((g[2] for _,g in b.A+[y for y,_ in b.S] if g[1]=='global_send' and un(g[3])==n),None)
                if y: s.dropgs(q,y[1]);s.stat('goneR')
            return []
        if k=='val':""")
# the mapping: a reader X? of q, whose value X? := Z? is at another agent, stays X? in maGLP until q gets its value (LAZY)
LAZY='EAGER' not in __import__('os').environ
if LAZY:
    sub("return('ok',k,[mp(x,rn) for x in b],m[1])","return('ok',k,[mp(x,rn) for x in b],m[1],hh)")
    sub("_,k,B,sg=r;","_,k,B,sg,hh0=r;")
    sub("assert s.img(g)==ig","assert s.norm(ig)==s.img(g)")
    sub("    def record(s,v,t):","""    def norm(s,t):
        def f(x):
            v=x[1]
            while x[0]=='R' and v in s.alpha: v=s.alpha[v]
            return (x[0],v)
        return mp(t,f)
    def record(s,v,t):""")
    sub("""        sg2={}
        for v,t in sg.items():
            sg2[s.nu[v]]=s.img(t)
""","""        mm=match(ig,hh0);assert mm[0]=='ok',mm
        sg2=mm[1]
""")
    sub("B2=[close(s.img(t),sg2) for t in B]","B2=[close(t,sg2) for t in B]")
    sub("""            x,T=s.record(v,t);s.sig[p][x]=T
            assert T==s.img(t)""","""            x,T=s.record(v,t);assert s.norm(tau[v])==s.norm(T),(tau[v],T);s.sig[p][x]=tau[v]""")
    sub("if t[0]=='R' and (t[1] in s.alpha or c[0]=='S'):","if t[0]=='R' and (c[0]=='S' or (t[1] in s.alpha and t[1]!=s.nu[(s.namev[c] if c[0]=='N' else c)[1]])):")
    sub("assert s.img(g)==s.G[q][i],(q,i,s.img(g),s.G[q][i])","assert s.img(g)==s.norm(s.G[q][i]),(q,i,s.img(g),s.G[q][i])")
    sub("                if t[2]==im:","                if s.norm(t[2])==s.norm(im):")
    sub("x,T=s.record(N,c);assert T==cons(im,R(N1));s.sig[q][x]=T","x,T=s.record(N,c);T=cons(t[2],R(N1));s.sig[q][x]=T")
    # at the end each Communicate that waits is done; then no class of maGLP may be enabled
    sub("no class of maGLP is enabled in the image of a run that has ended\"\"\"","no class of maGLP is enabled in the image of a run that has ended\"\"\"\n        s.flush()")
    sub("    def live_end(s):","""    def flush(s):
        def f(x):
            while x[0]=='R' and x[1] in s.alpha:
                own=[r for r in s.P if x[1] in s.sig[r]];assert len(own)==1
                x=s.sig[own[0]].pop(x[1]);s.stat('commLate')
            return x
        for q in s.P:
            for i in s.G[q]: s.G[q][i]=mp(s.G[q][i],f)
    def live_end(s):""")
# a report of an end that was joined: the answer has no effect
sub("assert 0,('nothing held',p,n)","s.stat('nothingHeld');return []")
src=src.replace("if __name__=='__main__':\n    a,b=int(sys.argv[1]),int(sys.argv[2])","if __name__=='__main__':\n    a,b=int(sys.argv[2]),int(sys.argv[3])").replace("eval(sys.argv[3]) if len(sys.argv)>3","eval(sys.argv[4]) if len(sys.argv)>4")
if __name__=='__main__': exec(compile(src,'joined','exec'))
