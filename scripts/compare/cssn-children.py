import re
L=[]
for l in open('/tmp/sch'):
    m=re.match(r'(.+?) [■◆○] (\w[\w ]*): (.*?) <- (.*)$',l.strip())
    if m:
        b=m[4]; poss=re.search(r' possibly (.*?)\.?$',b); b=re.sub(r' possibly .*$','',b)
        g=re.search(r' guarded by (.*?)\.?$',b); b=re.sub(r' guarded by .*$','',b).rstrip('.')
        f=lambda s:[(x[0]=='~',re.match(r'~?(\w+)\(',x)[1],re.search(r'\((.*)\)',x)[1].split(',')) for x in re.findall(r'~?\w+\([^)]*\)',s)]
        L.append((m[2],f(m[3]),f(b),g[1].split(', ') if g else [],poss and poss[1]))
print(len(L),'implications')
for p in ['knows','friend','member','leader','has_guardian','guardian','child','retired','made_known']:
    print(p,'+',[ (n,a) for n,h,b,g,_ in L for (neg,q,a) in h if q==p and not neg])
    print(p,'-',[ n for n,h,b,g,_ in L for (neg,q,a) in h if q==p and neg])
# mutuality
for n,h,b,g,_ in L:
    H={(neg,q,tuple(a)) for neg,q,a in h}
    for neg,q,a in H:
        if q=='friend': assert (neg,q,(a[1],a[0])) in H,n
        if q=='guardian': assert (neg,'has_guardian',(a[1],a[0])) in H,n
        if q=='has_guardian': assert (neg,'guardian',(a[1],a[0])) in H,n
        if q=='member': assert (neg,'listed',(a[2],a[0],a[1])) in H,n
        if q=='listed': assert (neg,'member',(a[1],a[2],a[0])) in H,n
print('mutuality ok')
for n,h,b,g,_ in L:
    for neg,q,a in h:
        if q in('friend',) and not neg:
            print(n,a,'knows required or added:', any(s[1]=='knows' and s[2]==a and not s[0] for s in b+h))
