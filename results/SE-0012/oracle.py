from itertools import product

def models(clauses, n):
    return {
        bits for bits in product((False, True), repeat=n)
        if all(
            any(bits[abs(v)-1] == (v > 0) for v in clause)
            for clause in clauses
        )
    }

def evaluate(node, assignment):
    kind = node[0]
    if kind == "T": return True
    if kind == "F": return False
    if kind == "L":
        return assignment[abs(node[1])] == (node[1] > 0)
    if kind == "A":
        return all(evaluate(c, assignment) for c in node[1])
    if kind == "O":
        return any(evaluate(c, assignment) for c in node[1])
    raise ValueError(kind)

def verify(root, remaining, expected):
    actual = {
        bits for bits in product((False, True), repeat=len(remaining))
        if evaluate(root, dict(zip(remaining, bits)))
    }
    assert actual == expected, (remaining, actual, expected)

def project(expected, remaining, x):
    i = remaining.index(x)
    return {bits[:i] + bits[i+1:] for bits in expected}
