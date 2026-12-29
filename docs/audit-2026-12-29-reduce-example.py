"""The answers of the old and of the marked Reduce of cGLP on two programs, over all schedules.
Lean T3, 2026-12-29.  It uses `explore` of the outside audit's file of checks:
python3 -I audit-2026-12-29-reduce-example.py <that file>"""
import importlib.util,sys
s=importlib.util.spec_from_file_location('chk',sys.argv[1]);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
def ans(prog,goal):
    st=(("go","Z0?"),goal)
    return {o:{y for y,_ in m.explore(prog+[st],("go","Z"),o,"Z")} for o in (True,False)}
d=[(("d","a","yes"),()),(("d","T","no"),(("drop","T?"),)),(("drop","a"),())]
# A: writer and reader in two unit goals
print('split goals', ans(d+[(("w","a"),())], (("w","Y"),("d","Y?","Z0"))))
# B: no unit goal has a writer with its reader; reader inside a pending value
B=[(("mk",("f","V?"),"V","go"),()),
   (("g","a","W","go","U?"),(("e","W?","U"),)),
   (("e",("f","a"),"yes"),()),(("e",("f","T"),"no"),(("drop","T?"),)),(("drop","a"),())]
r=ans(B,(("mk","X","Y?","G"),("g","Y","X?","G?","Z0")))
print('pending value', r)
