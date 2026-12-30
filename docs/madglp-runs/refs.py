import re,sys,glob,os
for d in ['glp','tglp','cglp']:
    t=''
    for f in glob.glob(f'/tmp/rv/{d}/**/*.tex',recursive=True):
        if '/docs/' in f: continue
        t+=re.sub(r'(?<!\\)%.*','',open(f,errors='replace').read())
    L=re.findall(r'\\label\{([^}]*)\}',t); 
    R=set(x.strip() for m in re.findall(r'\\(?:[cC]?ref|appref|eqref|autoref|pageref)\{([^}]*)\}',t) for x in m.split(','))
    print(d,'missing',sorted(R-set(L)))
    print(' unused def/lem',[l for l in set(L)-R if re.match('(def|lem|prop|cor|rem|thm|theorem|definition|proposition|corollary|lemma|remark)',l)])
