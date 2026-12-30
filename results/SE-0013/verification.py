import rho
from itertools import product

checks = 0

def verify_block(root, m, pairs):
    global checks
    peak = rho.count_nodes(root)

    for k in range(1, m+1):
        root = rho.exists(root, k)

        remaining = [
            ('O', frozenset(('L', v) for v in c))
            for c in pairs[2*k:]
        ]

        expected = frozenset(
            ('A', frozenset([
                *remaining,
                *(('L', (i+m)*s)
                  for i, s in enumerate(signs, 1))
            ]))
            for signs in product((-1, 1), repeat=k)
        )

        assert len(expected) == 2**k
        assert root == ('O', expected)
        count = rho.count_nodes(root)
        assert count == 2**k + 6*m - 4*k + 1

        peak = max(peak, count)
        checks += 1

    return root, peak

def build(clauses):
    return rho.make_and(
        rho.make_or(rho.lit(v) for v in c)
        for c in clauses
    )

for m in range(2, 11):
    rho.interner.clear()

    pairs = [
        c for i in range(1, m+1)
        for c in [(-i, i+m), (i, -(i+m))]
    ]

    original = build(pairs)
    assert rho.count_nodes(original) == 6*m + 1
    root, peak = verify_block(original, m, pairs)

    for i in range(m+1, 2*m+1):
        root = rho.exists(root, i)
    assert root == rho.TRUE

    root = original
    interleaved = rho.count_nodes(root)

    for i in range(1, m+1):
        for v in (i, i+m):
            root = rho.exists(root, v)
            interleaved = max(interleaved, rho.count_nodes(root))

    assert root == rho.TRUE
    assert interleaved == 6*m + 1

    z = 2*m + 1
    padded = [(*c, s*z) for c in pairs for s in (-1, 1)]

    assert all(len({abs(v) for v in c}) == 3 for c in padded)

    root = build(padded)
    assert rho.count_nodes(root) == 8*m + 3

    root = rho.exists(root, z)
    assert root == original

    root, _ = verify_block(root, m, pairs)
    assert rho.count_nodes(root) == 2**m + 2*m + 1

    print(f"PASS: m={m} block_peak={peak} "
          f"interleaved_peak={interleaved} "
          f"strict_3CNF_final={rho.count_nodes(root)}")

assert checks == 108
print("PASS: 108 exact structural comparisons")
print("PASS: 9 strict 3-CNF reductions")
print("PASS: 9 interleaved elimination comparisons")
