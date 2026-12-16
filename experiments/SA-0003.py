from itertools import product

def eliminate(table):
    return tuple(
        a or b for a, b in zip(table[::2], table[1::2])
    )

clauses = [(1, 2, 3), (-1, -2, -3)]

table = tuple(
    all(
        any(bits[abs(v)-1] == (v > 0) for v in c)
        for c in clauses
    )
    for bits in product((False, True), repeat=3)
)

while len(table) > 1:
    print("Representation size:", len(table))
    table = eliminate(table)

print("Satisfiable:", table[0])
assert table == (True,)
print("PASS")
