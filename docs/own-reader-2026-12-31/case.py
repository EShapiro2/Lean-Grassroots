"""The run of the Veil thread, fault-T25-rule.txt, in the program of own.py.  Lean T4, 2026-12-31.
Alice p sends Bob q the reader X?, and assigns X := f(Y?).  Its value is pending.  She assigns Y := a.  Before the goal
global_send of Y? is reduced, Bob sends X? back.
python3 -I own.py ../both-ends-2026-12-29 ../both-ends-2026-12-29/madglp-check-with-request.py RULE CASE"""
def case(ns):
    m=ns['Mad']('pq',__import__('random').Random(1)); S,R,cons=ns['S'],ns['R'],ns['cons']; un=ns['un']
    slow=lambda p:m.a[p].A and m.a[p].A[0][1][1]=='global_send' and un(m.a[p].A[0][1][3])==('N','r','p',Y[0]) and m.a[p].A[0][1][2][0]!='R'
    Y=[None]; stop=[False]
    def settle(send=True):
        while True:
            E=[]
            for e in m.enabled():
                if e[0]=='red' and stop[0] and slow(e[1]):
                    a=m.a[e[1]]
                    if len(a.A)==1: continue
                    a.A.append(a.A.pop(0))          # the other goals are first
                    if slow(e[1]): continue
                if e[0]=='send' and not send: continue
                E.append(e)
            if not E: return
            m.step(E[0])
    def say(p,c):
        t=next(t for i,t in m.a[p].F+m.a[p].A if t[1]=='person'); u=t[3]
        while u[0]=='S': u=u[3]
        m.step(('input',p,u[1],cons(c,R(m.new(p)))))
    m.step(('start','p'));m.step(('start','q'));settle()
    for c in(S('newpair'),S('rot'),S('send',S('q')),S('fillf')): say('p',c); settle(False)
    V=[x for x in m.a['p'].M if x['k']=='val']; assert len(V)==1,'the value is pending'
    n=next(x for x in ns['walk'](V[0]['t']) if x[0]=='N'); Y[0]=n[3]; stop[0]=True
    say('p',S('fill')); settle(False)
    # Bob gets the call and not the value, and sends the reader back
    m.step(next(e for e in m.enabled() if e[0]=='send' and e[2]['k']=='cold'))
    while m.a['q'].A: m.step(('red','q'))
    say('q',S('send',S('p')))
    while m.a['q'].A: m.step(('red','q'))
    m.step(next(e for e in m.enabled() if e[0]=='send' and e[2]['k']=='cold'))
    settle(); stop[0]=False; settle()
    print({k:v for k,v in m.stats.items() if 'own' in k or 'Join' in k or k=='report'})
    try: m.live_end(); print('no fault')
    except AssertionError as x: print('FAULT',str(x)[:200])
