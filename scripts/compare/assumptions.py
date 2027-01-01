#!/usr/bin/env python3
"""assumptions.py TREE [SPHERES [roles] [delete] [list=FILE]] --- the assumptions of Lean on contracts and vocabularies, checked on the contracts.

TREE is the directory calculus of a clone of GLP: the first lines and the Logic pragmas of the contracts of
TREE/abstract and TREE/digital.  SPHERES is what `TREE/tools/spheres.py --tree SPHERES` writes, with
`tools/gcsas.py` run in SPHERES/abstract and in SPHERES/digital: the implications of each contract.  Without it the
checks of the implications are left out.  FILE is the list of the open roles of `check_roles`, by default roles.txt
beside this script.  With the word roles it prints those that it finds.  With the word delete it takes out each condition
is/person in turn, and prints those that the check does not find.

It prints a line for each failure, then the counts.  docs/assumptions.md has the list of the assumptions, and those
that `tools/syntax.py` of the Calculus checks.  It exits with 1 if an assumption fails, or if there is a line that it
does not read.  test_assumptions.py has its tests."""
import collections, functools, itertools, os, re, sys

TREE = sys.argv[1]
ROLES = next((a[5:] for a in sys.argv if a.startswith('list=')), os.path.join(os.path.dirname(os.path.abspath(__file__)), 'roles.txt'))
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
                own = {ph for ph, _ in c.voc}
                for s in split_top(m[2].rstrip().rstrip('.'), ';'):
                    parts = s.split(', ')     # the paper has `Functional: s, ...', and the contracts have a semicolon too
                    c.kinds[m[1]] |= set(parts) if s not in own and set(parts) <= own else {s}
        ln = re.sub(r'\s*\([^()]*\)', '', c.line).rstrip('.')
        c.inh, c.sub = [], []
        for part in re.split(r',? and (?=inherits|is a subcontract)|; ', ln[len(c.name):] if ln.startswith(c.name) else ''):
            m = re.match(r'\s*(inherits from|inherits|is a subcontract of|is (?!a subcontract)|)\s*(.*)', part)
            names = [x.strip() for x in re.split(r', and |, | and ', m[2]) if x.strip()]
            (c.sub if 'subcontract' in part else c.inh).extend(names)
        f = os.path.join(base, d, 'contract.txt')
        c.clauses = [l for l in open(f).read().split('\n') if re.match(r'\d+\. ', l)] if os.path.exists(f) else []
        ALL[c.name] = c



K5 = ('Counted', 'Functional', 'Persistent', 'Reflexive', 'Computable')


def atoms(c):
    """(contract, phrase, places, predicate, terms) of each phrase that c itself writes in its pragma Vocabulary."""
    for ph, a in c.voc:
        pl = places(ph)
        m = re.fullmatch(r'([a-z][A-Za-z_0-9]*)\((.*)\)', a)
        if not m:
            fail('unread', c.name, ph, '=', a); continue
        yield c.name, ph, pl, m[1], [term(x, pl) for x in split_top(m[2])]


OWN = {c.name: list(atoms(c)) for c in ALL.values()}


@functools.lru_cache(None)
def inh(n):
    """The contracts that n inherits from."""
    return frozenset(ALL[n].inh).union(*[inh(i) for i in ALL[n].inh])


@functools.lru_cache(None)
def subs(n):
    """The contracts that n is a subcontract of, by its first line or by a contract that it inherits from."""
    return frozenset(ALL[n].sub).union(*[subs(i) for i in ALL[n].inh]) - inh(n)


@functools.lru_cache(None)
def supers(n):
    return frozenset(subs(n)).union(*[supers(s) for s in subs(n)])


@functools.lru_cache(None)
def declared(n):
    """The predicates that n declares: those of its phrases and of the phrases of the contracts it inherits from."""
    return frozenset(x[3] for q in {n} | inh(n) for x in OWN[q])


@functools.lru_cache(None)
def phrases(n):
    d = {}
    for i in ALL[n].inh:
        d.update(phrases(i))
    d.update({x[1]: x[3] for x in OWN[n]})
    return d


@functools.lru_cache(None)
def kinds(n):
    d = {p: set() for p in declared(n)}
    for i in ALL[n].inh:
        for p, k in kinds(i).items():
            d[p] |= k
    for k in K5:
        for s in ALL[n].kinds[k]:
            if s in phrases(n):
                d[phrases(n)[s]].add(k)
    return {p: frozenset(k) for p, k in d.items()}


@functools.lru_cache(None)
def origins(n, p):
    r = frozenset().union(*[origins(i, p) for i in ALL[n].inh if p in declared(i)])
    return r or frozenset([n])


def related(x, y):
    fx, fy = ('f', '', x[4]), ('f', '', y[4])
    if unify(ren(fx, 0), ren(fy, 1), {}) is None:
        return 'apart'
    a, b = inst(fx, fy, {}) is not None, inst(fy, fx, {}) is not None
    return 'same' if a and b else 'nested' if a or b else 'fail'


def check_vocabulary(c):
    n = c.name
    for _, ph, pl, p, ts in OWN[n]:
        vs = [v for t in ts for v in tvars(t)]
        if ts[0][0] != 'v' or ts[0][1] != pl[0]:
            fail('the first place is the agent', n, ph)
        for x in pl:
            if x not in vs:
                print('read as a constant:', n + ':', repr(x), 'of', ph)
        for k in ('Functional', 'Counted'):
            if ph in c.kinds[k] and ts[-1][0] != 'v':
                fail('functional, counted (Lexicon.Wf)', n, ph)
            elif k == 'Functional' and ph in c.kinds[k] and ts[-1][1] != pl[-1]:
                print('the value is not the last place:', n + ':', ph)
        k = {k for k in K5 if ph in c.kinds[k]}
        if 'Computable' in k and k - {'Computable', 'Functional'} or 'Counted' in k and k - {'Counted'} \
                or 'Reflexive' in k and (len(ts) != 2 or 'Functional' in k):
            fail('kinds of a predicate (DeclForm)', n, ph, sorted(k))
        if p == 'undertake':
            fail('undertake (Lexicon.Wf)', n, ph)
    for k in K5:
        for s in c.kinds[k]:
            if s not in phrases(n):
                fail('a kind of a phrase that is not of the vocabulary', n, k, s)
    if len(set(x[1] for x in OWN[n])) < len(OWN[n]):
        fail('one atom for a phrase', n)
    # the atoms of the vocabulary: its phrases and those of the contracts that it inherits from or is a subcontract of
    has = {}
    for q in [n] + sorted(inh(n) | supers(n)) + sorted({j for s in supers(n) for j in inh(s)}):
        for x in OWN[q]:
            has.setdefault((x[1], x[3], repr(x[4])), x)
    has = list(has.values())
    by = collections.defaultdict(list)
    for x in has:
        by[x[3]].append(x)
    for p, l in by.items():
        top = max(len(x[4]) for x in l)
        high = [x for x in l if len(x[4]) == top]
        for x, y in itertools.combinations(l, 2):
            if len(x[4]) == len(y[4]) and related(x, y) in ('fail', 'same'):
                fail('nested (Lexicon.Wf)', n, x[1], '|', y[1])
        for k in sorted({len(x[4]) for x in l} - {top}):       # new places, at the same positions of all atoms
            def fits(pos):
                for x in l:
                    if len(x[4]) == k:
                        ts = list(x[4])
                        for q in pos:
                            ts.insert(q, ('v', 'new%d' % q))
                        if any(related((0, 0, 0, 0, ts), y) == 'fail' for y in high):
                            return False
                return True
            if not any(fits(pos) for pos in itertools.combinations(range(1, top), top - k)):
                fail('new places (NewPlaces)', n, p, k, 'to', top)
    for p in declared(n):
        ks = {tuple(sorted(k for k in K5 if x[1] in ALL[x[0]].kinds[k])) for x in OWN[n] if x[3] == p}
        if len(ks) > 1:
            fail('the phrases of a predicate are declared alike (Lexicon.decls)', n, p, ks)


def check_contract(c):
    n = c.name
    for q in c.inh + c.sub:
        if q not in ALL:
            fail('a contract of the set (S2)', n, q)
    if n in inh(n) | supers(n):
        fail('no contract is above itself (Lang.Wf.wf, irrefl)', n)
        return
    declared_names(n)
    if c.inh and set(c.sub) - {s for i in c.inh for s in subs(i)}:
        fail('sub_iff (Lang.Wf)', n)
    if ('person' in declared(n)) == bool(supers(n)):
        fail('C2', n)
    seen = {}
    for q in [n] + sorted(supers(n)):
        for p in declared(q):
            if p in seen:
                fail('C3, distinct names of predicates', n, p, 'of', seen[p], 'and of', q)
            seen[p] = q
    for p in declared(n):
        if len(origins(n, p)) > 1:
            fail('union, one origin of a predicate', n, p, sorted(origins(n, p)))
        above = {i: kinds(i)[p] for i in c.inh if p in declared(i)}
        if len(set(above.values())) > 1:
            fail('union, one declaration of a predicate', n, p, {i: sorted(k) or ['primitive'] for i, k in above.items()})


def literals(s):
    out = []
    for x in filter(None, split_top(s)):
        m = re.match(r'(~?)([a-z][A-Za-z_0-9]*)\((.*)\)$', x)
        if not m:
            fail('unread, a literal', '', x)
            continue
        out.append((m[1] == '~', m[2], [a.lstrip('*#') for a in split_top(m[3])]))
    return out


def implications(spheres):
    file = {c.name.replace(' ', '-').replace("'", ''): c.name for c in ALL.values()}
    for s in ('abstract', 'digital'):
        d = os.path.join(spheres, s, 'sasx')
        for f in sorted(os.listdir(d)):
            for l in open(os.path.join(d, f)):
                m = re.match(r"(.*?:\d+\S*) \S+ ([^|:]+): (.*?)<-(.*)$", l.rstrip())
                if not m and not re.match(r'.*?:\d+\S* \S+ \| |.* \(expanded schemas\)$|$', l.rstrip()):
                    fail('unread, an implication', f, l.rstrip())
                if m:
                    g = re.search(r'guarded by (.*?)(?: possibly | must |\.?$)', m[4])
                    one = re.search(r' possibly (.*?)\.?$', m[4])
                    yield file[f[:-4]], m[1] + ' ' + m[2], literals(m[3]), \
                        literals(re.split(r' ?guarded by| ?possibly ', m[4])[0].rstrip('. ')), \
                        [x.strip() for x in g[1].rstrip('.').split(',')] if g else [], \
                        [frozenset(x.strip().split('=')) for x in one[1].split(',')] if one else []


def parse(x):
    """A term of an implication: ('v', name), ('_',), or (functor or constant, the arguments)."""
    m = re.fullmatch(r'([^(),]+)\((.*)\)', x)
    if m:
        return m[1], tuple(parse(a) for a in split_top(m[2]))
    return ('_',) if x == '_' else ('v', x) if x[:1].isupper() else (x, ())


def anonymous(t):
    return t == ('_',) or t[0] != 'v' and len(t) > 1 and any(map(anonymous, t[1]))


def match(p, t, s):
    """s extended so that the term p, with the terms of s for its variables, is t; None if there is none."""
    if p[0] == 'v':
        if p[1] in s:
            return s if s[p[1]] == t else None
        return None if anonymous(t) else {**s, p[1]: t}
    if p[0] != t[0] or t[0] == 'v' or len(p) != len(t) or len(p) > 1 and len(p[1]) != len(t[1]):
        return None
    for x, y in zip(p[1], t[1]) if len(p) > 1 else ():
        s = match(x, y, s)
        if s is None:
            return None
    return s


def instances(small, large, s):
    """Each s with a term in place of each variable of small, by which each literal of small is one of large."""
    if not small:
        yield s
        return
    a = small[0]
    for b in large:
        if a[:2] == b[:2] and len(a[2]) == len(b[2]):
            t = match(('', tuple(map(parse, a[2]))), ('', tuple(map(parse, b[2]))), s)
            if t is not None:
                yield from instances(small[1:], large, t)


NAME = r'[A-Z][A-Za-z0-9]*'
VALUES = {'le', 'ge', 'gt', 'lt', 'eq', 'ne', 'sum', 'product', 'difference', 'today', 'author'}     # their first place may have a number or a date
# the kinds of agents of the Calculus, and the kinds that the contracts use with no definition 'A *K* is a K2'
UNDER = {'person': {'party'}, 'ward': {'party'}, 'child': {'ward'}, 'organisation': {'ward'}, 'service': {'ward'},
         'AI agent': {'ward'}, 'member': {'person'}, 'rider': {'person'}, 'driver': {'person'}, 'community network': {'organisation'}}


def sentences(n):
    """The sentences of the header of n: the lines after its first line and before its first clause."""
    out = []
    for l in ALL[n].text[2:]:
        if re.match(r'\d+\. |Logic pragmas', l):
            break
        out += re.split(r'(?<=\.) (?=[A-Z])', l.strip())
    return out


# the kinds of the names that are over no agent, and that the contracts use with no definition 'A *K* is a K2'
OF_NO_AGENT = set('''act, ad, agreement, answer, bid, call, code, condition, contract, copy, date, dispute, dividend, email address,
fiat currency, freedom, game, good, group, hours, incident, invitation link, item, job, joint account, list, listing, market, maturity date,
meeting key, message, motion, name, night, number, page, path, permission, place, position, post, profile, proposal, request,
reason, remarks, resource, role, rule, ruling, serial, site, skill, slot, something wanted, text, thing, time, type, visibility, web address'''.replace('\n', ' ').split(', '))


def plural(k):
    return 'children' if k == 'child' else re.sub(r'(?<=[^aeiou])y$', 'ie', k) + 'es' * bool(re.search(r'(s|x|z|ch|sh)$', k)) \
        + 's' * (not re.search(r'(s|x|z|ch|sh)$', k))


def kind_of(word, n):
    """The known kind that word names, in the singular or in the plural.  A word that names none, or two, is a failure:
    'branches' was once cut to 'branche', which is of no agent, with nothing said (Grassroots-Audit, pull request 384)."""
    known = set(kinds_above()) | {'party'} | OF_NO_AGENT | {k for k, _ in definitions()}
    found = {k for k in known if word in (k, plural(k))}
    if len(found) != 1:
        fail('unread, a kind', n, word, sorted(found))
        return word
    return found.pop()


@functools.lru_cache(None)
def names_line(n):
    """The kinds of each name that n declares, 'Alice and Bob are persons, Wendy a ward.': a set of kinds, of which each
    is a set of alternatives, 'a person or a ward'.  A definition, 'A *pet* is a ward.', is no declaration of a name."""
    out = collections.defaultdict(set)
    for s in sentences(n):
        if '*' in s or re.match('(An?|It|Each|The) ', s) or not re.match(r'%s(?:,| and| is| are) ' % NAME, s):
            continue
        waits, maybe = [], False
        for item in re.split(r', and (?=[A-Z])|, (?=[A-Z])| and (?=[A-Z])', re.split(r'; ', s.rstrip('.'))[0]):
            m = re.fullmatch(r'(%s)(?: (?:is|are))?(?: an?)? ([A-Za-z].*)' % NAME, item)
            if m and re.match(r'possibly |or |any of ', m[2]):
                waits, maybe = [], True
            elif m:
                kind = re.split(r' (?:that|who|whom|which|whose|with|of|for|in|at|by|and|named|may)\b|, ', m[2])[0]
                for x in waits + [m[1]]:
                    out[x].add(frozenset(kind_of(re.sub(r'^an? ', '', k), n) for k in kind.split(' or ')))
                waits, maybe = [], False
            elif re.fullmatch(NAME, item) and not maybe:
                waits.append(item)
            elif not maybe and not re.match(NAME + ' or ', item):
                fail('unread, a declaration of names', n, item)
        if waits:
            fail('unread, names with no kind', n, waits)
    return out


@functools.lru_cache(None)
def definitions():
    """The definitions of all the contracts, 'A *K* is a K2 ...': each kind K, with the words after 'is a'."""
    return [(k, m) for n in ALL for s in sentences(n) for k, m in re.findall(r"\*([A-Za-z][A-Za-z'’ -]*)\*(?:,| is) an? ([^,;:.]+)", s)]


@functools.lru_cache(None)
def kinds_above():
    """The kinds that each kind is under: UNDER, and the definitions."""
    up = {k: set(v) for k, v in UNDER.items()}
    found = definitions()
    known = set(up) | {'party'} | {k for k, _ in found}
    for k, phrase in found:
        for part in re.split(r' that is an? | and an? ', phrase):
            noun = re.split(r' (?:that|who|whom|which|whose|with|of|for|in|at|by|named|created|hosted|governed|holding|its|has)\b', part)[0].split(' ')
            for i in range(len(noun)):
                if ' '.join(noun[i:]) in known and ' '.join(noun[i:]) != k:
                    up.setdefault(k, set()).add(' '.join(noun[i:]))
                    break
    return up


@functools.lru_cache(None)
def of_agents(kind):
    """The kind is party, or a kind under it."""
    seen, todo = set(), [kind]
    while todo:
        k = todo.pop()
        if k == 'party':
            return True
        if k not in seen:
            seen.add(k)
            todo += kinds_above().get(k, ())
    return False


@functools.lru_cache(None)
def declared_names(n):
    """Each name that n declares, or else a contract that it inherits from, or else one that it is a subcontract of:
    True if it is over agents, and else False."""
    out = {}
    for q in ALL[n].sub + ALL[n].inh:
        out.update(declared_names(q))
    for x, ks in names_line(n).items():
        over = {all(map(of_agents, k)) for k in ks}
        if len(over) > 1:
            fail('a name with two kinds', n, x, sorted(map(sorted, ks)))
        out[x] = over == {True}
    return out


def over_agents(imps):
    """The names of each contract that are over agents, by their declared kinds.  A name that has an atom or guards is
    declared of a kind of agent, and each name of an implication is declared: a name that is not is a failure, so that
    nothing is left out unseen."""
    out, all_names, owns = {}, collections.defaultdict(set), collections.defaultdict(set)
    for n, _, H, B, G, _ in imps:
        owns[n] |= set(G) | {l[2][0] for l in H + B if l[2] and l[1] not in VALUES}
        all_names[n] |= owns[n] | {v for l in H + B for a in l[2] for v in re.findall(r'\b[A-Z]\w*', a)}
    for n in all_names:
        d = declared_names(n)
        for x in sorted(all_names[n]):
            if x not in d:
                if x in owns[n]:
                    fail('a name that has an atom or guards, with no declared kind', n, x)
                else:
                    print('read as a constant, a name with no declared kind:', n + ':', x)
            elif x in owns[n] and not d[x]:
                fail('a name that has an atom or guards, and its kind is of no agent', n, x)
        out[n] = {x for x in d if d[x]} | owns[n]
    return out


def created(H, B, G):
    inside = {v for l in B for a in l[2] for v in re.findall(r'\b[A-Z]\w*', a)}
    return {l[2][0] for l in H if G and l[2] and l[2][0] not in G and l[2][0] not in inside}


def check_once(imps):
    """C3: an implication has one origin, so a contract has no implication twice: the same head, body, guards and pairs."""
    seen = {}
    for n, act, H, B, G, one in imps:
        key = n, *(frozenset((l[0], l[1], tuple(l[2])) for l in s) for s in (H, B)), frozenset(G), frozenset(one)
        if key in seen:
            fail('C3, one implication in two acts', n, seen[key], 'and', act)
        seen.setdefault(key, act)


def check_implications(imps):
    of = collections.defaultdict(list)
    for i in imps:
        of[i[0]].append(i)
    used = collections.Counter()
    people = over_agents(imps)
    for n, act, H, B, G, one in imps:
        mine = declared(n) | {'undertake'}
        every = mine.union(*[declared(q) for q in supers(n)])
        for neg, p, a in H + B:
            if p not in every:
                fail('C1, a predicate of the contract', n, act, p)
        rest = [l for l in H if l[1] not in mine]
        if not rest:
            continue
        good = []
        for q in supers(n):
            for _, act1, H1, B1, G1, one1 in of[q]:
                for s in (t for t0 in instances(H1, H, {}) for t in instances(B1, B, t0)):
                    agents = sorted(x for x in s if x in people[q])
                    # and in the other direction, as tools/syntax.py has it; no proof of Lean needs this one
                    if not all((x in people[q]) == (s[x][0] == 'v' and s[x][1] in people[n]) for x in s):
                        continue
                    image = {v: ('v', v) for v in G1}
                    image.update(s)
                    if not all(image[g][0] == 'v' and image[g][1] in G for g in G1):
                        continue
                    if {image[x] for x in created(H1, B1, G1)} != \
                            {image[l[2][0]] for l in H1 + B1 if l[2]} & {('v', x) for x in created(H, B, G)}:
                        continue
                    head = [(l[0], l[1], tuple(sub(parse(a), s) for a in l[2])) for l in H1]
                    if not all((l[0], l[1], tuple(map(parse, l[2]))) in head for l in rest):
                        continue
                    merged = [(x, y) for x, y in itertools.combinations(agents, 2)
                              if s[x] == s[y] and frozenset((x, y)) not in one1]
                    wider = [tuple(sorted(o)) for o in one for x, y in itertools.product(agents, agents)
                             if x != y and {s[x], s[y]} == {('v', z) for z in o} and frozenset((x, y)) not in one1]
                    good.append((len(merged), len(wider), q, act1, merged, wider, s))
        if not good:
            fail('C1, the head literals of one instance of an implication of a supercontract', n, act,
                 ', '.join('~' * l[0] + '%s(%s)' % (l[1], ','.join(l[2])) for l in rest))
            continue
        m = min(good, key=lambda g: g[:2])
        used[m[2] + ' | ' + m[3]] += 1
        if m[4]:
            fail('C1, two variables over agents with one term that are not possibly one', n, act, 'of', m[3], m[4])
        if m[5]:
            fail('possibly one in an act, and not in the act of the supercontract', n, act, 'of', m[3], m[5])
        if any(t[0] != 'v' for t in m[6].values()) or len(set(map(repr, m[6].values()))) < len(m[6]):
            print('an instance, and no renaming:', n + ':', act, 'of', m[3], m[6])
    for u in sorted(used):
        print("of an implication of a supercontract:", u)
    print(sum(used.values()), 'implications with a head literal of a supercontract, of', len(used), 'implications')
    return used


def sub(t, s):
    return s[t[1]] if t[0] == 'v' else t if len(t) == 1 else (t[0], tuple(sub(x, s) for x in t[1]))


def role_kinds(n):
    """Of each name of n over agents, 'person' if each kind it is declared with is a person, 'other' if none may be, and
    else None."""
    out = {}
    for q in ALL[n].sub + ALL[n].inh:
        out.update(role_kinds(q))
    for x, ks in names_line(n).items():
        if all(map(of_agents, (k for a in ks for k in a))):
            each = {'person' if under(k, 'person') else None if under('person', k) else 'other' for a in ks for k in a}
            out[x] = each.pop() if len(each) == 1 else None
    return out


def under(kind, top):
    """The kind is top, or a kind under it."""
    seen, todo = set(), [kind]
    while todo:
        k = todo.pop()
        if k == top:
            return True
        if k not in seen:
            seen.add(k)
            todo += kinds_above().get(k, ())
    return False


# the acts of a person that a ward takes too, by its own will: it leaves a group, removes a member of its group
# (Groups:3), and leaves an organisation (Enrolment:2)
BY_A_WARD = re.compile(r'(Digital )?(Groups:3\S*( .*)? (Leave|Remove)|Organisation:3\S*( .*)? Leave)$|Rendezvous:4 Tell of server$')    # by a guardian too


def sayer(says, acts):
    """The function that gives, of the conditions B of an act, the names of which B says that they are of a kind.  says has
    the predicates that say it, as person of a person; no act takes such an atom out, or else only these say it.  The
    others are the places that have only agents of the kind, by induction on acts: each act that adds the atom puts there
    an agent of the kind, by its conditions or since the act makes it one."""
    lost = any(l[0] and l[1] in says for i in acts for l in i[2])
    only = set() if lost else {(l[1], k) for i in acts for l in i[2] if not l[0] for k in range(len(l[2]))}

    def of_kind(B):
        return {l[2][k] for l in B if not l[0] for k in range(len(l[2])) if l[1] in says or (l[1], k) in only}
    while True:
        bad = {(l[1], k) for _, _, H, B, _, _ in acts for l in H if not l[0] for k, x in enumerate(l[2])
               if (l[1], k) in only and x not in of_kind(B + [h for h in H if h[1] in says])}
        if not bad:
            return of_kind
        only -= bad


# the kinds that no phrase 'x is a K' says.  An organisation of a contract is of the kind that its contract gives it.  An
# AI agent and a service are wards of which no condition says more (Maths #54, 2026-12-30, on a service)
NO_PHRASE = {'AI agent', 'service'}


@functools.lru_cache(None)
def kinds_of(n):
    """The kinds of each name of n, by its names line, or else by those of the contracts above it."""
    out = {}
    for q in ALL[n].sub + ALL[n].inh:
        out.update(kinds_of(q))
    return {**out, **names_line(n)}


@functools.lru_cache(None)
def other_kinds(n):
    """Of each name of n of a kind of agent other than a person: the kind, and the predicates that say it, by a phrase
    'x is a K' of the vocabulary, of the kind or of one under it.  A kind that no phrase says is a failure, but for
    those of NO_PHRASE and the kinds under organisation; the check of its names is then left out."""
    out, says = {}, collections.defaultdict(set)
    for q in ALL[n].sub + ALL[n].inh:
        out.update(other_kinds(q))
    for q in {n} | inh(n) | supers(n):
        for _, ph, _, p, ts in OWN[q]:
            m = re.fullmatch(r"[a-z] is an? ([A-Za-z' -]+)", ph)
            if m and len(ts) == 1:
                says[m[1]].add(p)
    for x, ks in names_line(n).items():
        out.pop(x, None)
        for alt in ks:
            if all(map(of_agents, alt)) and 'party' not in alt and not alt >= {'person', 'ward'} and not all(under(k, 'person') for k in alt):
                by = frozenset(p for k in alt for k1, ps in says.items() if under(k1, k) for p in ps)
                if by:
                    out[x] = ' or '.join(sorted(alt)), by
                elif not any(k in NO_PHRASE or under(k, 'organisation') and k != 'organisation' for k in alt):
                    fail('a kind that no phrase says', n, x, sorted(alt))
    return out


@functools.lru_cache(None)
def other_kind(act, x):
    """The kind of the name x of an act, by the names line of the last contract of its origin 'A:1+B:2' that has x, or
    of one that it is written after.  Another contract may have the name for another kind, as Dave, a service of
    Rendezvous and a party of Notes."""
    of = [c for c in re.findall(r'(?:^|\+)([^+:]+):\d+', act) if c in ALL]
    for c in [c for c in reversed(of) if x in names_line(c)] + list(reversed(of)):
        if x in kinds_of(c):
            return other_kinds(c).get(x)
    return None


def check_roles(imps, listed, say=True):
    """No ward takes the part of a person.  A names line gives a name its kind, and only the conditions of an act say
    that an agent is of it (Children, record item 80).  So Unfriend of Guardians:3, of Bob a person, was also an act of a
    ward, on 2026-12-30, though Ward unfriend has that effect only by a guardian of the ward.

    An open role is a name of an act that is declared a person, and the conditions of the act do not say that it is; and
    so of each other kind of agent, as a child.
    They say it as person(x), or as an atom whose place has only persons.  Those places are found by
    induction on the acts of the contract and of those that it is a subcontract of: an act adds the atom, which is then
    not computable, and each act that adds it puts there a person by its conditions.

    Two failures.  One is an open role that is not of listed, the file roles.txt.  So each condition is/person that an
    act loses is a failure, unless its other conditions say it, and so is each open role of a new act.  The file has the
    open roles as the contracts have them.  It does not say that a ward may take them: that is for a reader to decide.
    The other failure holds of listed roles too: x guards the act, and another act of the contract has the same effect,
    with a ward for x, and with a guardian of the ward among those who guard it, or by its judgement, which a guardian
    allowed.  An act that x takes as a guardian is left out of this one: a guardian that is a ward takes its acts by its
    guardians in turn."""
    of = collections.defaultdict(list)
    for i in imps:
        of[i[0]].append(i)
    open_roles = set()
    for n in sorted(of):
        all_acts = of[n] + [i for q in sorted(supers(n)) for i in of.get(q, ())]
        if 'guardian' not in declared(n):
            continue
        persons = sayer(frozenset({'person'}), all_acts)
        kind, say_kind = role_kinds(n), {}
        by_guardian = []
        for _, act, H, B, G, _ in of[n]:
            for neg, p, a in B:
                if p == 'guardian' and not neg and a[0] in G and a[1] not in persons(B):
                    by_guardian.append((act, H, B, a[1]))
                if p == 'allowed' and not neg and a[0] not in persons(B):
                    by_guardian.append((act, H, B, a[0]))
        for _, act, H, B, G, _ in of[n]:
            named = set(G) | {v for l in H + B for a in l[2] for v in re.findall(r'\b[A-Z]\w*', a)}
            for x in sorted(named - created(H, B, G)):
                k = other_kind(act, x)
                if k and k[1] not in say_kind:
                    say_kind[k[1]] = sayer(k[1], all_acts)
                if k and x not in say_kind[k[1]](B):
                    open_roles.add((act, x + ', of the kind ' + k[0]))
            for x in sorted(named - persons(B)):
                if kind.get(x) != 'person':
                    continue
                open_roles.add((act, x))
                if any(not l[0] and l[1] == 'guardian' and l[2][0] == x for l in B):
                    continue
                past = {a for a, H1, B1, w in by_guardian if a != act and any(s.get(x) == ('v', w) for s in instances(H, H1, {}))}
                if say and x in G and past and not BY_A_WARD.match(act):
                    fail('a ward takes the part of a person', n, act, x, 'as in', ', '.join(sorted(past)))
    if say:
        for act, x in sorted(open_roles - listed):
            fail('a kind of a name that no condition says', act, x)
        print(len(open_roles), 'open roles,', len(open_roles - listed), 'of them not in roles.txt')
    return open_roles


# the noun of a clause, and the predicates that say it of an agent, if the noun is not in the name of one
SAID_BY = {'advertiser': 'participant ad_posted ad_received', 'member': 'participant market_member', 'counterparty': 'participant', 'customer': 'participant customer_lock',
           'treasurer': 'role', 'keeper': 'role', 'officer': 'role has_role', 'seller': 'role listing_posted listing_received participant',
           'buyer': 'role listing_posted participant', 'client': 'participant job_posted job_received', 'worker': 'participant job_posted',
           'host': 'participant lodging_posted lodging_received', 'traveller': 'participant nights_booked', 'party': 'customer_lock',
           'child': 'ward', 'parent': 'guardian', 'ward': 'guardian', 'partner': 'participant', 'shareholder': 'participant'}
# nouns that no condition says, read by Lean Paper T3 on 2026-12-30: of another act of the clause, or an act that needs no such condition
NOT_OF_THE_ACT = {
    'Backed Community Bank:5 Carol treasurer': 'End insolvency ends the record, and only Record insolvency names a treasurer',
    'Community Network:2 Bob party': 'the parties are of Raise and Arbitrate',
    'Enrolment:2 Wendy guardian': 'the guardian is of Withdraw',
    'Forum:1 Alice participant': 'the participant is of Speak',
    'Growing Up:6 Alice guardian': 'Answer: Alice has the request that Wendy made to her as a guardian',
    'Making Together:1 Bob friend': 'the friend is of Add maker',
    'Mute:1 Bob member': 'Unmute ends a mute',
    'Mute:1 Carol member': 'Unmute ends a mute, and Leader mute is of a member that the leader lists',
    'Rendezvous:4 Bob ward': 'Tell of server, Show permission and Guardian withdraw are of a ward, and in the others Bob is a party',
    'Roll Call:3 Alice member': 'Alice has posted in the group',
    'Safe Places:1 Alice guardian': 'the guardian is of Declare safe',
    'Groups:3 Alice leader': 'Leave: Bob is a member of the group of Alice',
    'Groups:3 Bob friend': 'the friend is of Add',
    'Guardians:2 Bob friend': 'the friend is of Make guardian',
    'Guardians:3 Wendy ward': 'Unfriend ends a friendship of the person Bob with any other',
    'Organisation:4 Bob participant': 'the participant is of Appoint',
    'Promoted Community Market:1 Alice buyer': 'the buyer is of another act of the clause',
    'Warded Groups:3 Alice guardian': 'the guardian is of Ward withdraw'}


def check_nouns(imps):
    """Each noun that a clause puts beside the name of an agent, 'her service Dave' or 'Bob, a customer', is said by a
    condition or an effect of each act of the clause that names the agent: by a predicate that has the noun in its name,
    or one of SAID_BY; or else it is in NOT_OF_THE_ACT.  So Open server of Rendezvous:1, 'her service Dave', was an act on
    any ward of hers (Grassroots-Audit, pull request 384).  A noun that is not beside a name is not read."""
    beside = r"(?:his|her|their|its|an?|the|another|[A-Z][a-z]+['’]s) "
    of, read = collections.defaultdict(list), 0
    for i in imps:
        of[i[0]].append(i)
    known = set(kinds_above()) | set(SAID_BY) | {'friend', 'guardian', 'member', 'participant', 'leader', 'steward', 'creator', 'founder', 'arbiter'}
    for n in sorted(of):
        c, d = ALL[n], kinds_of(n)
        for l in c.clauses:
            number = l.split('.')[0]
            found = {(m[2], m[1]) for m in re.finditer(r'\b' + beside + r"((?:[a-zA-Z'’-]+ ){1,4}?)([A-Z][a-z]+)\b(?!['’])", l)}
            found |= {(m[1], m[2]) for m in re.finditer(r'\b([A-Z][a-z]+)(?:,| is| are)(?: not)? ' + beside + r"((?:[a-zA-Z'’-]+ ?){1,4})", l)}
            for x, words in sorted(found):
                if re.search(r'\b(of|to|from|with|for|and|by|in|at|that|while)\b', words) and re.search(r' $', words):
                    continue
                words = re.split(r' (?:of|who|whom|that|and|in|to|he|she|on|if|for|by|with|may)\b', words)[0].strip().split(' ')
                noun = next((' '.join(words[k:]) for k in range(len(words)) if any(' '.join(words[k:]) in (w, plural(w)) for w in known)), None)
                if x not in d or not noun or not any(all(map(of_agents, a)) for a in d[x]):
                    continue
                noun = next(w for w in sorted(known) if noun in (w, plural(w)))
                stems = [noun.replace(' ', '_').lower()] + SAID_BY.get(noun, '').split()
                for _, act, H, B, G, _ in of[n]:
                    if not re.match(re.escape(n) + ':' + number + r'(?!\d)', act) or \
                            x not in set(G) | {v for m in H + B for a in m[2] for v in re.findall(r'\b[A-Z]\w*', a)}:
                        continue
                    read += 1
                    if not any(x in m[2] and any(t in m[1] for t in stems) for m in H + B) \
                            and '%s:%s %s %s' % (re.sub('^Digital ', '', n), number, x, noun) not in NOT_OF_THE_ACT:
                        fail('a noun of a clause that no condition says', act, x, 'is a', noun)
    print(read, 'nouns beside a name of an agent, in the clauses')


def delete_each(imps, listed):
    """The test of the check: it takes out each condition is/person, of one act and one name, from all the copies of the
    act, and `check_roles` is to find it.  It prints those that it does not find, since other conditions say it."""
    def has(i, x):
        return (False, 'person', [x]) in i[3]
    roles = sorted({(i[1], l[2][0]) for i in imps for l in i[3] if l[1] == 'person' and not l[0]
                    and 'guardian' in declared(i[0]) and role_kinds(i[0]).get(l[2][0]) == 'person'})
    missed = 0
    for act, x in roles:
        where = {i[0] for i in imps if i[1] == act and has(i, x)}
        near = where.union(*[supers(n) for n in where])
        less = [(i[0], i[1], i[2], [l for l in i[3] if l != (False, 'person', [x])], *i[4:]) if i[1] == act else i
                for i in imps if i[0] in near]
        if (act, x) not in check_roles(less, listed, say=False):
            missed += 1
            print('other conditions say it:', act + ':', x)
    print(len(roles), 'conditions is/person taken out, one at a time:', len(roles) - missed, 'found,', missed,
          'that other conditions of the act say')


if __name__ == '__main__':
    for c in ALL.values():
        check_vocabulary(c)
        check_contract(c)
    print(len(ALL), 'contracts,', sum(len(c.voc) for c in ALL.values()), 'phrases')
    if len(sys.argv) > 2:
        imps = list(implications(sys.argv[2]))
        check_once(imps)
        check_implications(imps)
        listed = {tuple(l.rstrip('\n').rsplit(': ', 1)) for l in open(ROLES) if l.strip()} if os.path.exists(ROLES) else set()
        found = check_roles(imps, listed)
        check_nouns(imps)
        if 'roles' in sys.argv[3:]:
            print(*('open: %s: %s' % r for r in sorted(found)), sep='\n')
        if 'delete' in sys.argv[3:]:
            delete_each(imps, listed)
        print(len(imps), 'implications of', len({i[0] for i in imps}), 'contracts')
    for k, v in sorted(fails.items()):
        print('%4d  %s' % (v, k))
    sys.exit(1 if fails else 0)
