#!/usr/bin/env python3
"""children.py CHILDREN CALCULUS SPHERES [--check] --- prints the implications of Children, of Child Browsing and of Carers as Lean data.

CHILDREN is a clone of EShapiro2/Children, read at COMMIT, which is confirmed, and for Carers at CARERS, below.  CALCULUS is calculus/ of GLP at the
commit of CHILDREN/contracts/MASTER.txt, and SPHERES a tree of its tools, calculus/tools/spheres.py --tree SPHERES, and then
tools/gcsas.py in SPHERES/abstract.  It writes Children.lean and CarersData.lean of Grassroots/CSSN, or with --check compares them.

Each implication is a line of contracts/<name>/full-schemas.txt.  Its origin is of the contract of its first label, as
'Guardians:3' of 'Guardians:3+Children:2', and is the act of that clause in abstract/sasx that it augments.  An act that
schemas.txt cites and full-schemas.txt has not, since the tools leave out an act that needs one agent to be a person and
a child, is its origin with its additions: Make child guardian.
"""
import os, re, subprocess, sys

COMMIT = 'bf6abfd'
CARERS = '9f777c0'                               # of the branch whereabouts-rest: Carers:3 is not yet on revision
CH, CALC, SPH = sys.argv[1:4]
DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'Grassroots', 'CSSN')
DATA = {'Grupo', 'Text', 'Act', 'Site'}         # the names that are no agent, from the names line of each contract
CONTRACTS = {'Con'}
CONSTANTS = {'WardEnd'}                           # 'a constant is itself': an act, in 'Wendy is allowed the act WardEnd'


def show(path):
    return subprocess.run(['git', '-C', CH, 'show', '%s:contracts/%s' % (COMMIT, path)], capture_output=True, text=True, check=True).stdout


def lits(s):
    out = [(m[1] == '~', m[2], tuple(a.strip() for a in m[3].split(','))) for m in re.finditer(r'(~?)(\w+)\(([^)]*)\)', s)]
    assert re.sub(r'~?\w+\([^)]*\)|[, ]', '', s) == '', s
    return out


def act(line):
    m = re.match(r'(.+?) [■◆○] (\w[\w ]*): (.*?) ?<- ?(.*?)\.?$', line)
    if not m or line.split(' ', 1)[1:2] and re.search(r' [■◆○-] \|', line):
        return None
    tags, name, head, rest = m.groups()
    rest, one = (re.split(r' ?possibly ', rest) + [''])[:2]
    body, guards = (re.split(r' ?guarded by ', rest) + [''])[:2]
    return dict(tags=tags.split('+'), name=name, headtext=head, body=lits(body), guards=[g.strip() for g in guards.split(',') if g.strip()],
                one=[tuple(p.strip().split('=')) for p in one.split(',') if p.strip()])


def acts(text):
    out = []
    for l in text.split('\n'):
        a = act(l)
        if a:
            a['head'] = lits(a['headtext'])
            out.append(a)
    return out


def ren(a, f):
    g = lambda ls: [(n, p, tuple(f.get(x, x) for x in xs)) for n, p, xs in ls]
    return dict(a, head=g(a['head']), body=g(a['body']), guards=[f.get(x, x) for x in a['guards']], one=[tuple(f.get(x, x) for x in p) for p in a['one']])


def names(a):
    return {x for k in ('head', 'body') for _, _, xs in a[k] for x in xs} | set(a['guards'])


def augments(a, o):
    return set(o['head']) <= set(a['head']) and set(o['body']) <= set(a['body']) and set(o['guards']) <= set(a['guards']) and \
        {frozenset(p) for p in a['one']} == {frozenset(p) for p in o['one']}


def sasx(c):
    return acts(open(os.path.join(SPH, 'abstract', 'sasx', c.replace(' ', '-') + '.txt'), encoding='utf-8').read())


def origin(a, contract):
    c, n = a['tags'][0].rsplit(':', 1)
    if c == contract:
        return c, a
    of = [o for o in (OWN[c] if c in OWN else sasx(c)) if a['tags'][0] in o['tags']]
    fs = [{}] + [{x: y} for o in of for x in sorted(names(o)) for y in sorted(names(a) - names(o))]
    for f in fs:
        hit = [ren(o, f) for o in of if augments(a, ren(o, f))]
        if hit:
            size = lambda h: len(h['head']) + len(h['body'])
            hit.sort(key=size, reverse=True)            # Resign is in Guardian unfriend: the origin is the larger
            assert len(hit) == 1 or size(hit[0]) > size(hit[1]), (a['name'], [h['name'] for h in hit])
            return c, hit[0]
    raise SystemExit('%s: no origin in %s' % (a['name'], c))


OWN = {}


def contract(name):
    d = name.replace(' ', '-')
    out = acts(show(d + '/full-schemas.txt'))
    have = {a['name'] for a in out}
    for l in show('Children/schemas.txt').split('\n'):
        m = re.match(r'(Children:\d+) [■◆○] ([\w ]+): ([\w ]+):(\d+) ([\w ]+) <- ?(.*)\.$', l)
        if m and m[2] not in have:
            o = [x for x in sasx(m[3]) if x['name'] == m[5]]
            assert len(o) == 1 and 'guarded' not in m[6], l
            out.append(dict(o[0], tags=o[0]['tags'] + [m[1]], name=m[2], body=o[0]['body'] + lits(m[6])))
            print('added, as full-schemas.txt has it not: %s: %s' % (name, m[2]))
    OWN[name] = out
    return out


def imp(a):
    def arg(x):
        return '.any' if x == '_' else '.str "%s"' % x if x in CONSTANTS else '.var "%s"' % x

    def l(t):
        return '%s "%s" "%s" [%s]' % ('no' if t[0] else 'at', t[2][0], t[1], ', '.join(map(arg, t[2][1:])))
    ns = names(a)
    return '⟨[%s],\n     [%s],\n     [%s], [%s], [%s], [%s]⟩' % (',\n      '.join(map(l, a['head'])), ',\n      '.join(map(l, a['body'])),
        ', '.join('"%s"' % g for g in a['guards']), ', '.join('("%s", "%s")' % p for p in a['one']),
        ', '.join('"%s"' % x for x in sorted(ns & DATA)), ', '.join('"%s"' % x for x in sorted(ns & CONTRACTS)))


def declarations(name):
    """The predicates of the pragmas Vocabulary of the contracts that it inherits from, each with its first contract."""
    out, comp, refl = [], set(), set()
    chain = ['Acquaintance', 'Friendship', 'Groups', 'Ward', 'Guardians', 'Warded Groups', 'Children'] + ([name] if name != 'Children' else [])
    for c in chain:
        d = c.replace(' ', '-')
        t = show(d + '/logic-pragmas.txt') if c in ('Children', name) else \
            open(os.path.join(CALC, 'abstract', d, 'logic-pragmas.txt'), encoding='utf-8').read()
        phrase = {}
        for l in t.split('\n'):
            if l.startswith('Vocabulary: '):
                for s in l[len('Vocabulary: '):].rstrip('.').split('; '):
                    w, at = s.rsplit(' = ', 1)
                    p = at.split('(')[0]
                    phrase[w] = p
                    assert p not in [q for q, _ in out]
                    out.append((p, c))
        for l in t.split('\n'):
            m = re.match(r'(Computable|Reflexive|Persistent|Functional|Counted|Derived): (.*)\.$', l)
            if m:
                assert m[1] in ('Computable', 'Reflexive'), l
                {'Computable': comp, 'Reflexive': refl}[m[1]].update(phrase[w] for w in m[2].split('; '))
    return [(p, p in comp, p in refl, c) for p, c in out]


DEFINED = {}


def define(a, ident, doc, out):
    """The name of the implication, with its definition if it has none."""
    t = imp(a)
    if t not in DEFINED:
        DEFINED[t] = ident
        out.append('/-- %s. -/\ndef %s : FImp :=\n    %s\n' % (doc, ident, t))
    return DEFINED[t]


def lean(name, ident):
    acts_, out, rows = contract(name), [], []
    b = lambda x: 'true' if x else 'false'
    for i, a in enumerate(acts_):
        c, o = origin(a, name)
        x = define(a, '%s%d' % (ident, i + 1), '%s of %s' % (a['name'], ', '.join(a['tags'])), out)
        y = define(o, '%s%do' % (ident, i + 1), '%s of %s, the origin of %s' % (o['name'], a['tags'][0], a['name']), out)
        rows.append('⟨"%s", %s, "%s", "%s", %s⟩' % (a['name'], x, c, o['name'], y))
    decls = ',\n    '.join('⟨"%s", %s, %s, "%s"⟩' % (p, b(x), b(r), c) for p, x, r, c in declarations(name))
    out.append('/-- %s, with its %d implications. -/\ndef %s : FContract where\n  name := "%s"\n  text := "%s"\n  decls := [\n    %s]\n  acts := [\n    %s]\n'
               % (name, len(acts_), ident, name, name, decls, ',\n    '.join(rows)))
    return '\n'.join(out)


def module(names_, import_, body):
    text = '''/-
The implications of %s, printed by scripts/children.py.  Do not edit.
Source: EShapiro2/Children, commit %s, %s.
-/
import Grassroots.CSSN.%s

namespace Grassroots.CSSN

%s
end Grassroots.CSSN
''' % (names_, COMMIT, ' and '.join('contracts/' + n.replace(' ', '-') for n in names_.split(' and of ')), import_, body)
    return text.replace('[at "', '[at_ "').replace('      at "', '      at_ "')


files = {'Children': module('Children and of Child Browsing', 'Flat', lean('Children', 'children') + '\n' + lean('Child Browsing', 'browsing'))}
COMMIT = CARERS
files['CarersData'] = module('Carers', 'Children', lean('Carers', 'carers'))
bad = 0
for f, text in files.items():
    out = os.path.join(DIR, f + '.lean')
    if '--check' in sys.argv:
        ok = open(out, encoding='utf-8').read() == text
        print('OK: %s.lean is what the script prints' % f if ok else 'FAILED: %s.lean differs' % f)
        bad += not ok
    else:
        open(out, 'w', encoding='utf-8').write(text)
sys.exit(bad)
