def eliminate(clauses, x):
    positive = [c for c in clauses if x in c]
    negative = [c for c in clauses if -x in c]
    remaining = {
        c for c in clauses if x not in c and -x not in c
    }

    for a in positive:
        for b in negative:
            r = (a - {x}) | (b - {-x})
            if not any(-v in r for v in r):
                remaining.add(r)

    return remaining


if __name__ == "__main__":
    clauses = {
        frozenset({1, 2}),
        frozenset({-1, 3})
    }

    result = eliminate(clauses, 1)
    print("Result:", [sorted(c) for c in result])

    assert result == {frozenset({2, 3})}
    print("PASS")
