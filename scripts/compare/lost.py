#!/usr/bin/env python3
"""What a change of the contracts takes out of their acts.

  python3 lost.py A B

A and B are directories of files CONTRACT.txt of implications, before and after the change: the folder `sasx` that
gcsas.py of GLP writes, or the files full-schemas.txt of Children under the names of their contracts.  For each act of A
it prints each condition, guard, effect and `must` that no act of B with its name has, and each `possibly` that is new.
For an act of A that is gone it prints the act of B that is nearest to it, and what that act lacks.
Agents may have other names in B.  `lost.py --test` runs the tests.  It reads no meaning: a condition that another
one implies is printed too, and a person reads each line.
"""
import collections, os, re, sys

VAR = re.compile(r'\b[A-Z]\w*')
LINE = re.compile(r'(\S.*?) [■◆○] ([^:|]+): (.*?) ?<- ?(.*)$')


def top(s):
    """The parts of s between its outer commas."""
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch == ',' and depth == 0:
            out.append(cur.strip())
            cur = ''
            continue
        depth += (ch == '(') - (ch == ')')
        cur += ch
    return [x for x in out + [cur.strip()] if x]


def acts(lines):
    """The acts by name: label, effects, conditions, guards, possibly, must; and the lines with '<-' not read."""
    out, bad = collections.OrderedDict(), []
    for l in lines:
        m = LINE.match(l.rstrip())
        if not m:
            if '<-' in l:
                bad.append(l)
            continue
        parts = re.split(r' ?\b(guarded by|possibly|must) ', ' ' + m[4].rstrip('.'))
        tail = dict(zip(parts[1::2], parts[2::2]))
        out.setdefault(m[2], []).append((m[1], top(m[3]), top(parts[0].strip()), top(tail.get('guarded by', '')),
                                         top(tail.get('possibly', '')), top(tail.get('must', ''))))
    return out, bad


def sub(x, s):
    return VAR.sub(lambda m: s.get(m[0], m[0]), x)


def shape(x):
    return VAR.sub('V', x)


def unify(a, b, s):
    """s extended so that a becomes b, or None."""
    if shape(a) != shape(b):
        return None
    t = dict(s)
    for x, y in zip(VAR.findall(a), VAR.findall(b)):
        if t.setdefault(x, y) != y:
            return None
    return t


def missing(o, n):
    """What n lacks of o, under the names that leave the least."""
    best = None
    for swap in [None] + [(i, j) for i in range(len(o[1] + o[2])) for j in range(len(n[1] + n[2]))]:
        s = {}
        if swap:                                   # begin with one atom, then the others in order
            s = unify((o[1] + o[2])[swap[0]], (n[1] + n[2])[swap[1]], {})
            if s is None:
                continue
        lost = []
        for part in (1, 2):
            for a in o[part]:
                if sub(a, s) in n[part] and all(v in s or v == '_' for v in VAR.findall(a)):
                    continue
                t = next((t for t in ([unify(a, a, s)] if a in n[part] else []) +
                          [unify(a, b, s) for b in n[part]] if t is not None), None)
                if t is None:
                    lost.append((part, a))
                else:
                    s = t
        lost += [(3, g) for g in o[3] if sub(g, s) not in n[3]]
        eq = lambda x: tuple(sorted(x.split('=')))
        old = {eq(sub(x, s)) for x in o[4]}
        back = {v: k for k, v in s.items()}
        lost += [(4, sub(x, back)) for x in n[4] if eq(x) not in old]
        lost += [(5, x) for x in o[5] if sub(x, s) not in n[5]]
        if best is None or len(lost) < len(best):
            best = lost
        if not best:
            break
    return best


KIND = {1: 'effects', 2: 'conditions', 3: 'guards', 4: 'new possibly', 5: 'must'}


def say(lost):
    return '; '.join(KIND[k] + ': ' + ', '.join(a for p, a in lost if p == k) for k in KIND if any(p == k for p, _ in lost))


def compare(a, b):
    """Lines (label, act, what it lost) for the acts a of a contract before and b after."""
    everyone = [(k, n) for k, ns in b.items() for n in ns]
    for name, olds in a.items():
        for o in olds:
            if name in b:
                lost = min((missing(o, n) for n in b[name]), key=len)
                if lost:
                    yield o[0], name, say(lost)
            else:
                near = [(missing(o, n), k) for k, n in everyone if set(map(shape, o[1])) & set(map(shape, n[1]))]
                if near:
                    lost, k = min(near, key=lambda t: len(t[0]))
                    yield o[0], name, 'the act is gone; nearest is %s, which lacks %s' % (k, say(lost) or 'nothing')
                else:
                    yield o[0], name, 'the act is gone, and no act has an effect of it'


def test():
    mute = 'Mute:1 ■ %s: muted(%s,Bob,Grupo,Alice) <- %smember(%s,Grupo,Alice) guarded by %s%s.'
    old = acts([mute % ('Mute', 'Dave', '', 'Dave', 'Dave', ''),
                mute % ('Child mute', 'Wendy', 'child(Wendy), ~retired(Wendy), ', 'Wendy', 'Wendy', '')])[0]
    cases = [
        # the fault of 2026-12-30: Child mute went, and with it that a retired child mutes nobody
        (acts([mute % ('Mute', 'Carol', '', 'Carol', 'Carol', '')])[0], ['Child mute'], '~retired(Wendy)'),
        (acts([mute % ('Mute', 'Carol', '~retired(Carol), ', 'Carol', 'Carol', '')])[0], ['Child mute'], 'child(Wendy)'),
        (acts([mute % ('Mute', 'Carol', '', 'Carol', 'Carol', ' possibly Alice=Bob')])[0], ['Mute', 'Child mute'],
         'new possibly: Alice=Bob'),
        (old, [], None)]
    for new, names, word in cases:
        got = list(compare(old, new))
        assert [g[1] for g in got] == names, got
        assert word is None or word in got[-1][2] or word in got[0][2], got
    a = acts(['X:1 ■ Drop: ~p(A) <- p(A), q(A,Carol) guarded by A.'])[0]
    assert not list(compare(a, acts(['X:1 ■ Drop: ~p(A) <- p(A), q(A,Dave) guarded by A.'])[0]))
    assert list(compare(a, acts(['X:1 ■ Drop: ~p(A) <- p(A), q(Dave,A) guarded by A.'])[0]))
    assert acts(['X:1 ■ Drop ~p(A) <- p(A)'])[1]
    print('lost.py: tests pass')


def main(A, B):
    res, count, bad, wrong = collections.OrderedDict(), [0, 0], [], []
    names = [set(os.listdir(D)) for D in (A, B)]
    for f in sorted(names[0] - names[1]):
        wrong.append('%s is not in %s' % (f, B))
    for f in sorted(names[0] & names[1]):
        pair = []
        for i, D in enumerate((A, B)):
            got, b = acts(open(os.path.join(D, f), encoding='utf-8'))
            pair.append(got)
            bad += b
            count[i] += sum(map(len, got.values()))
        for line in compare(*pair):
            res.setdefault(line, []).append(f[:-4])
    for (label, name, what), where in res.items():
        print('%s | %s | %s | in %d: %s' % (label, name, what, len(where), ', '.join(where[:4])))
    for x in wrong + ['not read: ' + l.strip() for l in bad]:
        print(x)
    print('lost.py: %d contracts, %d acts before, %d after, %d lines to read' % (len(names[0] & names[1]), *count, len(res)))
    return bool(wrong or bad)


if __name__ == '__main__':
    sys.exit(test() if sys.argv[1:] == ['--test'] else main(*sys.argv[1:3]))
