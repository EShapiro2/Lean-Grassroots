#!/usr/bin/env python3
"""vocabularies.py TREE --- what Lean assumes of the vocabularies of the contracts (Lexicon.Wf, Lexicon.decls and
Lang.Wf of Grassroots/Calculus), checked on the contracts of calculus/abstract and calculus/digital of GLP.

TREE is the directory calculus of a clone of GLP.  It reads the first line and the logic pragmas of each contract, and
prints a line for each failure, then the counts.  docs/assumptions.md has the list of the assumptions."""
import collections, itertools, os, re, sys

TREE = sys.argv[1]
KINDS = ('Counted', 'Functional', 'Persistent', 'Reflexive', 'Computable', 'Environment')
fails = collections.Counter()


def fail(kind, c, *a):
    fails[kind] += 1
    print('FAIL', kind + ':', c + ':', *a)


def split_top(s, sep=','):
    out, d, cur = [], 0, ''
    for ch in s:
        if ch == sep and d == 0:
            out.append(cur.strip()); cur = ''
            continue
        d += (ch == '(') - (ch == ')')
        cur += ch
    return out + [cur.strip()] if cur.strip() or out else []


def term(s, places):
    s = s.strip()
    m = re.fullmatch(r'([^()]+)\((.*)\)', s)
    if m:
        return ('f', m[1].strip(), [term(x, places) for x in split_top(m[2])])
    if s in places:
        return ('v', s)
    return ('_',) if s in ('_', 'any') else ('f', s, [])


def tvars(t):
    if t[0] == 'v':
        yield t[1]
    elif t[0] == 'f':
        for x in t[2]:
            yield from tvars(x)


def ren(t, k):
    return ('v', (k, t[1])) if t[0] == 'v' else ('f', t[1], [ren(x, k) for x in t[2]]) if t[0] == 'f' else t


def walk(t, s):
    while t[0] == 'v' and t[1] in s:
        t = s[t[1]]
    return t


def unify(a, b, s):
    a, b = walk(a, s), walk(b, s)
    if a == b:
        return s
    if a[0] == 'v':
        return {**s, a[1]: b}
    if b[0] == 'v':
        return {**s, b[1]: a}
    if a[0] != 'f' or b[0] != 'f' or a[1] != b[1] or len(a[2]) != len(b[2]):
        return None
    for x, y in zip(a[2], b[2]):
        s = unify(x, y, s)
        if s is None:
            return None
    return s


def inst(a, b, s):
    """a is an instance of b, the variables of b bound by s."""
    if b[0] == 'v':
        if b[1] in s:
            return s if s[b[1]] == a else None
        return {**s, b[1]: a}
    if a[0] != 'f' or b[0] != 'f' or a[1] != b[1] or len(a[2]) != len(b[2]):
        return None
    for x, y in zip(a[2], b[2]):
        s = inst(x, y, s)
        if s is None:
            return None
    return s


def places(phrase):
    """The places of a phrase are its words of one letter, with a number after it or not."""
    out = []
    for w in re.findall(r"(?<![A-Za-z0-9_'’])([a-z][0-9]?)(?![A-Za-z0-9_'’]|’s? )|(?<![A-Za-z0-9_])([a-z][0-9]?)(?=['’]s\b)", phrase):
        w = w[0] or w[1]
        if w != 'a' and w not in out:
            out.append(w)
    return out


class C:
    pass


ALL = {}
for sphere in ('abstract', 'digital'):
    base = os.path.join(TREE, sphere)
    for d in sorted(os.listdir(base)):
        f = os.path.join(base, d, 'logic-pragmas.txt')
        if not os.path.exists(f):
            print('NO PRAGMAS', sphere, d)
            continue
        t = open(f).read().split('\n')
        c = C(); c.name, c.line, c.sphere, c.text = t[0].strip(), t[1].strip(), sphere, t
        c.voc, c.kinds, c.defs = [], collections.defaultdict(set), []
        prag = t[t.index('Logic pragmas.') + 1:] if 'Logic pragmas.' in t else []
        c.prag = prag
        for l in prag:
            m = re.match(r'([A-Z][A-Za-z ]*?): (.*)$', l)
            if m and m[1] == 'Vocabulary':
                for it in split_top(m[2].rstrip().rstrip('.'), ';'):
                    if ' = ' not in it:
                        fail('unread', c.name, it); continue
                    ph, a = it.rsplit(' = ', 1)
                    c.voc.append((ph.strip(), a.strip()))
            elif m and m[1] in KINDS:
                for s in split_top(m[2].rstrip().rstrip('.'), ';'):
                    c.kinds[m[1]].add(s)
        ln = re.sub(r'\s*\([^()]*\)', '', c.line).rstrip('.')
        c.inh, c.sub = [], []
        for part in re.split(r',? and (?=inherits|is a subcontract)|; ', ln[len(c.name):] if ln.startswith(c.name) else ''):
            m = re.match(r'\s*(inherits from|inherits|is a subcontract of|is (?!a subcontract)|)\s*(.*)', part)
            names = [x.strip() for x in re.split(r', and |, | and ', m[2]) if x.strip()]
            (c.sub if 'subcontract' in part else c.inh).extend(names)
        ALL[c.name] = c


def closure(c, how):
    seen, todo = [], [c.name]
    while todo:
        n = todo.pop()
        for p in [x for h in how for x in getattr(ALL[n], h)] if n in ALL else []:
            if p not in seen:
                seen.append(p); todo.append(p)
    return seen


def atoms(c):
    """(contract, phrase, places, predicate, terms) of each phrase of the vocabulary of c itself."""
    for ph, a in c.voc:
        pl = places(ph)
        m = re.fullmatch(r'([a-z][A-Za-z_0-9]*)\((.*)\)', a)
        if not m:
            fail('unread', c.name, ph, '=', a); continue
        yield c.name, ph, pl, m[1], [term(x, pl) for x in split_top(m[2])]


def related(x, y):
    fx, fy = ('f', '', x[4]), ('f', '', y[4])
    if unify(ren(fx, 0), ren(fy, 1), {}) is None:
        return 'apart'
    a, b = inst(fx, fy, {}) is not None, inst(fy, fx, {}) is not None
    return 'same' if a and b else 'nested' if a or b else 'fail'


if __name__ == '__main__':
    print(len(ALL), 'contracts,', sum(len(c.voc) for c in ALL.values()), 'phrases')
    own = {c.name: list(atoms(c)) for c in ALL.values()}
    npairs = lifts = 0
    positions = collections.defaultdict(collections.Counter)
    for c in ALL.values():
        for q in c.inh + c.sub:
            if q not in ALL:
                fail('no such contract', c.name, q)
        # places, occurs, the agent first, the last argument of a functional or counted phrase
        for _, ph, pl, p, ts in own[c.name]:
            vs = [v for t in ts for v in tvars(t)]
            if ts[0][0] != 'v' or (pl and ts[0][1] not in pl):
                fail('agent', c.name, ph, p, ts[0])
            for x in pl:
                if x not in vs:
                    fail('occurs', c.name, repr(x), 'of', ph, '=', p)
            for k in ('Functional', 'Counted'):
                if ph in c.kinds[k] and ts[-1][0] != 'v':
                    fail(k + ' last', c.name, ph, p)
        phs = [x[1] for x in own[c.name]]
        for k in KINDS:
            for s in c.kinds[k]:
                if s not in phs:
                    fail('kind of no phrase', c.name, k, s)
        # the phrases of one predicate are declared alike, with those of the contracts above
        kinds_of = collections.defaultdict(set)
        for q in [c.name] + closure(c, ('inh', 'sub')):
            for x in own.get(q, []):
                kinds_of[x[3]].add(tuple(k for k in KINDS if x[1] in ALL[q].kinds[k]))
        for p, l in kinds_of.items():
            if len(l) > 1:
                fail('alike', c.name, p, l)
            if p == 'undertake':
                fail('undertake', c.name)
        # nested, over the phrases of c and of the contracts that it inherits from or is a subcontract of
        has = {}
        for q in [c.name] + closure(c, ('inh', 'sub')):
            for x in own.get(q, []):
                has.setdefault((x[1], x[3], repr(x[4])), x)
        has = list(has.values())
        # new places: the atoms of a predicate with fewer arguments take new ones, at one choice of positions for all,
        # so that each is the atom of a phrase of c, or has the relation of `nested` to each
        ar = collections.defaultdict(set)
        for x in has:
            ar[x[3]].add(len(x[4]))
        for p, l in ar.items():
            top = max(l)
            for n in sorted(l - {top}):
                low = [x for x in has if x[3] == p and len(x[4]) == n]
                high = [x for x in has if x[3] == p and len(x[4]) == top]
                good = []
                for pos in itertools.combinations(range(1, top), top - n):
                    up = []
                    for x in low:
                        ts, k = list(x[4]), 0
                        for q in pos:
                            ts.insert(q, ('v', 'new%d' % k)); k += 1
                        up.append((x[0], x[1], x[2], p, ts))
                    if all(related(a, b) != 'fail' for a in up for b in high):
                        good.append((pos, sum(any(related(a, b) == 'same' for b in high) for a in up), len(up)))
                lifts += 1
                if not good:
                    fail('new places', c.name, p, n, 'to', top)
                positions[p, n, top].update(g[0] for g in good if g[1] == max(h[1] for h in good))
        for i, x in enumerate(has):
            for y in has[i + 1:]:
                if x[3] != y[3] or len(x[4]) != len(y[4]):
                    continue
                npairs += 1
                r = related(x, y)
                if r in ('fail', 'same'):
                    fail('nested', c.name, '|', x[0], ':', x[1], '|', y[0], ':', y[1], '|', x[3], r)
    print(npairs, 'pairs of phrases of one predicate;', lifts, 'predicates with new places')
    for k, v in positions.items():
        print('  new places of', k, dict(v))
    print('Failures:', dict(fails))
