import itertools

interner = {}

def intern(key):
    if key not in interner:
        interner[key] = key
    return interner[key]

TRUE = intern(('T',))
FALSE = intern(('F',))

def make_and(children):
    s = set()
    for c in children:
        if c is None: continue
        if c[0] == 'F': return FALSE
        if c[0] == 'T': continue
        if c[0] == 'A': s.update(c[1])
        else: s.add(c)
    seen = {}
    for c in list(s):
        if c[0] == 'L':
            v = c[1]
            if -v in seen: return FALSE
            seen[v] = c
    if not s: return TRUE
    if len(s) == 1: return next(iter(s))
    return intern(('A', frozenset(s)))

def make_or(children):
    s = set()
    for c in children:
        if c is None: continue
        if c[0] == 'T': return TRUE
        if c[0] == 'F': continue
        if c[0] == 'O': s.update(c[1])
        else: s.add(c)
    seen = {}
    for c in list(s):
        if c[0] == 'L':
            v = c[1]
            if -v in seen: return TRUE
            seen[v] = c
    if not s: return FALSE
    if len(s) == 1: return next(iter(s))
    return intern(('O', frozenset(s)))

def lit(v):
    return intern(('L', v))

def restrict(f, x, val):
    if f[0] in ('T', 'F'): return f
    if f[0] == 'L':
        if f[1] == x: return TRUE if val else FALSE
        if f[1] == -x: return FALSE if val else TRUE
        return f
    if f[0] == 'A':
        return make_and(restrict(c, x, val) for c in f[1])
    if f[0] == 'O':
        return make_or(restrict(c, x, val) for c in f[1])
    return f

def exists(f, x):
    return make_or([restrict(f, x, False), restrict(f, x, True)])

def gen_rho(n):
    clauses = []
    for i, j, k in itertools.combinations(range(1, n+1), 3):
        for signs in itertools.product([-1, 1], repeat=3):
            if abs(sum(signs)) == 3: continue
            clause = make_or(lit(s*v) for s, v in zip(signs, (i, j, k)))
            clauses.append(clause)
    return make_and(clauses)

def count_nodes(f):
    seen = set()
    def visit(g):
        if id(g) in seen: return
        seen.add(id(g))
        if g[0] in ('A', 'O'):
            for c in g[1]: visit(c)
    visit(f)
    return len(seen)

def elim_all(f, n):
    log = [count_nodes(f)]
    for x in range(n, 0, -1):
        f = exists(f, x)
        log.append(count_nodes(f))
    return log

if __name__ == "__main__":
    for n in range(6, 11):
        f = gen_rho(n)
        print(n, ":", " ".join(map(str, elim_all(f, n))))
