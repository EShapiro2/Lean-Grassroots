"""The example t(Y, Y?, Z), and the case of GLP #23, X := Z?, in madGLP that joins the ends.  Lean T3, 2026-12-29.
python3 -I example.py madglp-both-ends-2026-12-29.py    (the program of GLP T24)
Each run is checked against maGLP with the original Reduce, sigma u tau."""
import sys,types
from collections import Counter
text=open(sys.argv[1]).read().split('\n',2)[2]
g={'__name__':'M'}; sys.argv=['join.py','madglp-check-with-request.py']
exec(compile(open('join.py').read(),'join.py','exec'),g); exec(compile(g['src'],'joined','exec'),g)
M=types.SimpleNamespace(**g)
print('t(Y, Y?, Z)'); exec(compile('import random\n'+text,'example','exec'),{'M':M})
old="[S('newpair'),S('send',S(q)),S('send',S(q))]"
new="[S('newpair'),S('send',S(q)),S('newpair'),S('rot'),S('send',S(q)),S('alias')]"
assert text.count(old)==1; M.PROG[:]=[c for c in M.PROG if c[0][1] not in('t','e') and 'tt' not in str(c[0])]
print('t(Z, X?, V) with X := Z? at p'); exec(compile('import random\n'+text.replace(old,new),'case','exec'),{'M':M})
