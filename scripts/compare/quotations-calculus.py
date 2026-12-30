import re,glob
def pw(t):
    t=re.sub(r'(?<!\\)%.*','',t)
    t=re.sub(r'\\(ref|label|cite|eqref)(\[[^]]*\])?\{[^}]*\}',' ',t)
    t=re.sub(r'\$[^$]*\$',' ',t); t=re.sub(r'\\\[.*?\\\]',' ',t,flags=re.S)
    t=re.sub(r'\\[a-zA-Z]+\*?(\[[^]]*\])?',' ',t)
    return re.findall(r'[a-z]{2,}',t.lower())
P={c:' '+' '.join(pw(open(f'/tmp/p_{c}.tex').read()))+' ' for c in('29b5f61d','465894fd')}
def qw(q):
    q=re.sub(r'`[^`]*`',' ',q); return re.findall(r'[A-Za-z]{2,}',q)
stop=set()
for f in sorted(glob.glob('/home/user/Lean-Grassroots/Grassroots/Calculus/*.lean')):
    s=open(f).read()
    for m in re.finditer(r'/-.*?-/',s,flags=re.S):
        for q in re.findall(r'"([^"]{12,})"',m[0],flags=re.S):
            for part in re.split(r'…|\.\s+',q):
                w=[x.lower() for x in qw(part)]
                if len(w)<4: continue
                k=' '+' '.join(w)+' '
                a,b=k in P['29b5f61d'],k in P['465894fd']
                if not b: print(f.split('/')[-1],s[:m.start()].count('\n')+1,'OLD-ONLY' if a else 'neither','|',' '.join(part.split())[:260])
