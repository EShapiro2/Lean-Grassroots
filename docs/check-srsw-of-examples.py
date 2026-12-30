"""Prints each clause of the programs in the text of GLP, TGLP and IGLP in which a variable does
not occur once as a writer and once as a reader.  Lean T4, 2026-12-30.  Each printed clause is to
be read: a ground guard may allow it."""
import re,sys,glob,os
root=sys.argv[1].rstrip('/')+'/'  # the folder that has the clones glp-iclp-2026, moded-types and cglp
out=[]
for r in ['glp-iclp-2026','moded-types','cglp']:
    main={'glp-iclp-2026':'main-GLP-ICLP-2026.tex','moded-types':'main_tglp.tex','cglp':'main_iglp.tex'}[r]
    seen=[]
    def walk(f):
        p=os.path.join(root,r,f if f.endswith('.tex') else f+'.tex')
        if not os.path.exists(p) or p in seen: return
        seen.append(p); s=open(p).read()
        for m in re.finditer(r'(?m)^[^%\n]*?\\(?:input|include)\{([^}]+)\}',s): walk(m.group(1))
    walk(main)
    for p in seen:
        s=open(p).read()
        for m in re.finditer(r'\\begin\{(verbatim|lstlisting|glp|code)\}(.*?)\\end\{\1\}',s,re.S):
            out.append(f"{os.path.relpath(p,root)}:{s[:m.start()].count(chr(10))+1}\n"+m.group(2).strip('\n'))
import collections
def clauses(t):
    t=re.sub(r'%[^\n]*','',t); out=[];cur='';d=0
    for i,ch in enumerate(t):
        cur+=ch
        if ch in '([{': d+=1
        if ch in ')]}': d-=1
        if ch=='.' and d==0 and (i+1==len(t) or t[i+1].isspace()) and not cur.rstrip().endswith('...'): out.append(cur.strip());cur=''
    if cur.strip(): out.append(cur.strip())
    return out
blocks=out
n=0
for b in blocks:
    w,t=b.split('\n',1)
    for c in clauses(t):
        if '::=' in c or re.match(r'(exported |imported )?procedure',c) or '(' not in c or '↓' in c: continue
        n+=1
        u=re.sub(r"'[^']*'",'q',c)
        cnt=collections.Counter()
        for m in re.finditer(r'(?<![A-Za-z0-9_])([A-Z][A-Za-z0-9_]*)(\??)',u): cnt[(m.group(1),m.group(2))]+=1
        bad=[v for v in {k[0] for k in cnt} if cnt[(v,'')]!=1 or cnt[(v,'?')]!=1]
        if bad: print(w,'|',' '.join(c.split())[:230],'|',{v:(cnt[(v,'')],cnt[(v,'?')]) for v in bad})
print(n,'clauses')
