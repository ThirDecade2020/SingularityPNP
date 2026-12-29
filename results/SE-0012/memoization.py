import random
import time
from itertools import combinations
import rho
from oracle import models, verify, project

ORDER = [4, 7, 2, 8, 1, 5, 3, 6]

def clauses_for(family, n=8):
    triples = combinations(range(1, n+1), 3)
    rng = random.Random(42)
    if family == "majority":
        return [
            c for i,j,k in triples
            for c in [(i,j,-k),(i,-j,k),(-i,j,k)]
        ]
    return [
        tuple(v*rng.choice([-1,1]) for v in t)
        for t in triples
    ]

def run(family, memoized):
    rho.interner.clear()
    rho.interner[rho.TRUE] = rho.TRUE
    rho.interner[rho.FALSE] = rho.FALSE

    clauses = clauses_for(family)
    root = rho.make_and(
        rho.make_or(rho.lit(v) for v in c)
        for c in clauses
    )

    remaining = list(range(1,9))
    expected = models(clauses, 8)
    verify(root, remaining, expected)

    original = rho.restrict
    cache = {}
    requests = computations = hits = peak = 0
    elapsed = 0
    trace = [rho.count_nodes(root)]

    def restrict(f, x, val):
        nonlocal requests, computations, hits, peak
        requests += 1
        key = (id(f), x, val)

        if memoized and key in cache:
            hits += 1
            return cache[key][1]

        computations += 1
        result = original(f, x, val)

        if memoized:
            cache[key] = (f, result)
            peak = max(peak, len(cache))

        return result

    rho.restrict = restrict
    try:
        for x in ORDER:
            cache.clear()
            before = computations
            size = rho.count_nodes(root)

            start = time.perf_counter()
            root = rho.exists(root, x)
            elapsed += time.perf_counter() - start

            if memoized:
                assert computations-before <= 2*size

            expected = project(expected, remaining, x)
            remaining.remove(x)
            verify(root, remaining, expected)
            trace.append(rho.count_nodes(root))
    finally:
        rho.restrict = original

    assert requests == computations + hits

    print(family, "memoized:", memoized)
    print("Nodes:", trace)
    print("Requests:", requests)
    print("Computations:", computations)
    print("Hits:", hits)
    print("Peak cache:", peak)
    print("Registry:", len(rho.interner))
    print("Elimination ms:", round(elapsed*1000, 3))
    print("PASS: 9 semantic stages")

    return trace, computations

if __name__ == "__main__":
    for family in ["majority", "random"]:
        baseline = run(family, False)
        memoized = run(family, True)
        assert baseline[0] == memoized[0]
        reduction = 100*(1-memoized[1]/baseline[1])
        print("Computation reduction:", round(reduction,2), "%")

    print("PASS: 36 semantic stages")
    print("PASS: Memoized per-stage bounds")
