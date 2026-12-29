"""The two examples of docs/check-of-file-1-2026-12-29.md.  Lean T3, 2026-12-29.
A variable is a string, X or X?; a constant is a small string; a term is (functor, arguments...)."""
def var(t): return isinstance(t, str) and t[0].isupper()
def reader(t): return var(t) and t.endswith('?')
def writer(t): return var(t) and not reader(t)
def match(a, h):
    """The writer mgu of a goal and a head; or the reason that it has none."""
    s = {}
    def go(a, h):
        if writer(a): s[a] = h; return None
        if writer(h): s[h] = a; return None
        if reader(a): return 'suspends: %s against %s' % (a, h)
        if reader(h): return 'fails: %s against %s' % (a, h)
        if isinstance(a, tuple) and isinstance(h, tuple) and a[0] == h[0] and len(a) == len(h):
            for x, y in zip(a[1:], h[1:]):
                r = go(x, y)
                if r: return r
            return None
        return None if a == h else 'fails: %s against %s' % (a, h)
    r = go(a, h)
    return r or s
moved = []
def close(t, s, count=False):
    """t with each reader X? that s assigns replaced by the term of X, until none occurs."""
    if isinstance(t, tuple): return (t[0], *(close(x, s, count) for x in t[1:]))
    if reader(t) and t[:-1] in s:
        if count: moved.append(t)
        return close(s[t[:-1]], s, count)
    return t

print('Item 26: goal p(Y, Y?), clause p(a, X) :- ground(X?) | q(X?, X?).')
A, H, B = ('p', 'Y', 'Y?'), ('p', 'a', 'X'), ('q', 'X?', 'X?')
s = match(A, H); print(' writer mgu', s, '| X? closed', close('X?', s), '| body', close(B, s))
Ht = ('p', 'a', close('X?', s)); print(' H with X := a is', Ht, '| the goal against it', match(A, Ht))

print('Item 54: goal p(f(Z?), Z), clause p(X, a) :- ground(X?) | q(X?, X?).')
A, H, B = ('p', ('f', 'Z?'), 'Z'), ('p', 'X', 'a'), ('q', 'X?', 'X?')
s = match(A, H); print(' writer mgu', s, '| X? closed', close('X?', s), '| body', close(B, s, True), '| replaced', moved)
