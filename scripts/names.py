"""Prints the table of the Lean theorems of the statements of a paper: the full name, the file and the lines.

usage: python3 scripts/names.py FOLDER [LABELS_FILE...]     FOLDER is Calculus, Digital, IVMAT or CSSN

The statements are in scripts/names.txt.  Each file of labels is a .tex file of the paper: the script fails if a
statement of the paper is not in names.txt, unless it is in NOT_IN_LEAN, or if a label of names.txt is not in the paper.
"""
import os, re, sys, glob
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
NOT_IN_LEAN = {'lem:inputs', 'obs:wellformed'}
KIND = r'(?:theorem|def|abbrev|structure|inductive|lemma)'
def declarations(folder):
    out = {}
    for f in sorted(glob.glob(os.path.join(ROOT, 'Grassroots', folder, '*.lean'))):
        lines = open(f, encoding='utf-8').read().split('\n'); stack = []; comment = 0
        for i, l in enumerate(lines):
            if not comment:
                m = re.match(r'(namespace|section|end)\b ?(\S*)', l)
                if m and m[1] == 'end': stack.pop()
                elif m: stack.append(m[2] if m[1] == 'namespace' else '')
                m = re.match(r'(?:@\[[^\]]*\] ?|noncomputable |private |protected )*section\b', l)
                if (m and not l.startswith('section')) or l.strip() == 'mutual': stack.append('')
                m = re.match(r'(?:@\[[^\]]*\] ?|noncomputable |private |protected )*' + KIND + r' ([^\s:({\[]+)', l)
                if m:
                    j = i + 1
                    while j < len(lines) and (lines[j].startswith(' ') or (lines[j] == '' and j + 1 < len(lines) and lines[j + 1].startswith('  '))): j += 1
                    out.setdefault('.'.join([s for s in stack if s] + [m[1]]), []).append((os.path.relpath(f, ROOT), i + 1, j))
            comment = max(0, comment + l.count('/-') - l.count('-/'))
    return out
def main():
    folder = sys.argv[1]; D = declarations(folder); bad = 0; seen = set()
    print('| Statement | Part | Lean theorem | File | Lines | What Lean assumes more, or proves less |\n|---|---|---|---|---|---|')
    for r in open(os.path.join(ROOT, 'scripts', 'names.txt'), encoding='utf-8'):
        if r.startswith('#'): continue
        fo, label, part, names, note = [x.strip() for x in r.split('|')]
        if fo != folder: continue
        seen.add(label)
        for n in names.split(', '):
            hits = [(k, h) for k, v in D.items() for h in v if k == f'Grassroots.{folder}.{n}']
            if len(hits) != 1: print(f'FAILED: {n} is {len(hits)} declarations', file=sys.stderr); bad = 1; continue
            k, (f, a, b) = hits[0]
            print(f'| {label} | {part} | {k} | {f} | {a}-L{b} | {note} |')
    if sys.argv[2:]:
        t = '\n'.join(re.sub(r'(?<!\\)%.*', '', open(f, encoding='utf-8').read()) for f in sys.argv[2:])
        labels = set(re.findall(r'\\label\{((?:thm|lem|prop|cor|obs):[^}]*)\}', t))
        for x in sorted(labels - seen - NOT_IN_LEAN): print('FAILED: not in names.txt:', x, file=sys.stderr); bad = 1
        for x in sorted(seen - labels): print('FAILED: not in the paper:', x, file=sys.stderr); bad = 1
    return bad
sys.exit(main())
