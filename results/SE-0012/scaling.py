import random
import time
from itertools import combinations
import rho
from oracle import models, verify, project

def run(n, family, seed):
    rng = random.Random(seed)
    rho.interner.clear()
    clauses = []

    if family == "planted":
        planted = {v:rng.choice([-1,1]) for v in range(1,n+1)}

    for i,j,k in combinations(range(1,n+1),3):
        if family == "majority":
            clauses.extend([(i,j,-k),(i,-j,k),(-i,j,k)])
        else:
            c = [v*rng.choice([-1,1]) for v in (i,j,k)]
            if family == "planted":
                if not any(planted[abs(v)] == (1 if v>0 else -1) for v in c):
                    c[0] = -c[0]
            clauses.append(tuple(c))

    order = list(range(1,n+1))
    rng.shuffle(order)

    root = rho.make_and(
        rho.make_or(rho.lit(v) for v in c)
        for c in clauses
    )

    remaining = list(range(1,n+1))
    expected = models(clauses,n)
    sat = bool(expected)
    verify(root,remaining,expected)

    def edges(root):
        seen = set()
        def visit(f):
            if id(f) in seen:
                return 0
            seen.add(id(f))
            if f[0] not in ("A","O"):
                return 0
            return len(f[1])+sum(visit(c) for c in f[1])
        return visit(root)

    initial = rho.count_nodes(root)
    peak_nodes = initial
    peak_edges = edges(root)
    original = rho.restrict
    cache = {}
    work = 0
    ratio = 0
    elapsed = 0

    def restrict(f,x,val):
        nonlocal work
        key = (id(f),x,val)
        if key in cache:
            return cache[key][1]
        work += 1
        result = original(f,x,val)
        cache[key] = (f,result)
        return result

    rho.restrict = restrict
    try:
        for x in order:
            cache.clear()
            before = work
            size = rho.count_nodes(root)
            start = time.perf_counter()
            root = rho.exists(root,x)
            elapsed += time.perf_counter()-start

            assert work-before <= 2*size
            ratio = max(ratio,(work-before)/(2*size))

            expected = project(expected,remaining,x)
            remaining.remove(x)
            verify(root,remaining,expected)

            peak_nodes = max(peak_nodes,rho.count_nodes(root))
            peak_edges = max(peak_edges,edges(root))
    finally:
        rho.restrict = original

    print(n,family,seed,int(sat),initial,peak_nodes,
          peak_edges,len(rho.interner),work,
          round(ratio,4),round(elapsed*1000,3))

    return sat,n+1

if __name__ == "__main__":
    instances = stages = sats = 0
    print("n family seed SAT initial peak_nodes peak_edges registry work max_ratio ms")

    for n in [6,8,10,12]:
        for family in ["majority","random","planted"]:
            seeds = [42] if family == "majority" else [42,43,44]
            for seed in seeds:
                sat,count = run(n,family,seed)
                instances += 1
                stages += count
                sats += int(sat)

    assert instances == 28
    assert stages == 280
    print("PASS:",instances,"instances")
    print("PASS:",stages,"semantic stages")
    print("SAT:",sats,"UNSAT:",instances-sats)
    print("PASS: All memoized per-stage bounds")
