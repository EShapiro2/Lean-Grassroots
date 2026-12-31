import re,glob
def pw(t):
    t=re.sub(r'(?<!\\)%.*','',t)
    t=re.sub(r'\\(ref|label|cite|eqref)(\[[^]]*\])?\{[^}]*\}',' ',t)
    t=re.sub(r'\$[^$]*\$',' ',t); t=re.sub(r'\\\[.*?\\\]',' ',t,flags=re.S)
    t=re.sub(r'\\[a-zA-Z]+\*?(\[[^]]*\])?',' ',t)
    return re.findall(r'[a-z]{2,}',t.lower())
C=('259839e','d09b717','68a9a10'); P={c:' '+' '.join(pw(open(f'/tmp/iv_{c}.tex').read()))+' ' for c in C}
def qw(q):
    q=re.sub(r'`[^`]*`',' ',q); q=re.sub(r'(Lemma|Definition|Definitions|Proposition|Theorem|Corollary|Section|Figure|Observation) \([^)]*\)',r'\1',q); return re.findall(r'[A-Za-z]{2,}',q)
stop=set()
for f in sorted(glob.glob('/home/user/Lean-Grassroots/Grassroots/IVMAT/*.lean')):
    s=open(f).read()
    for m in re.finditer(r'/-.*?-/',s,flags=re.S):
        for q in re.findall(r'"([^"]{12,})"',m[0],flags=re.S):
            for part in re.split(r'…|\.\s+',q):
                w=[x.lower() for x in qw(part)]
                if len(w)<4: continue
                k=' '+' '.join(w)+' '
                if k in P[C[-1]]: continue
                last=[c for c in C if k in P[c]]
                print(f.split('/')[-1][:-5],s[:m.start()].count('\n')+1,last[-1] if last else 'neither','|',' '.join(part.split())[:300])
