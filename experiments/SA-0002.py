def compressed_eliminate(clauses, x):
    positive = [c - {x} for c in clauses if x in c]
    negative = [c - {-x} for c in clauses if -x in c]
    remaining = [
        c for c in clauses if x not in c and -x not in c
    ]
    return remaining, positive, negative


if __name__ == "__main__":
    n = 160
    clauses = {
        frozenset({1, i})
        for i in range(2, n + 2)
    } | {
        frozenset({-1, i})
        for i in range(n + 2, 2*n + 2)
    }

    result = compressed_eliminate(clauses, 1)
    size = sum(len(group) for group in result)

    print("Expanded clauses:", n*n)
    print("Compressed clause components:", size)
    print("Component reduction:", n*n / size)
