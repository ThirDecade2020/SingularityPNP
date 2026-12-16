def equal(a, b):
    if type(a) is not type(b):
        return False
    if isinstance(a, tuple):
        return all(equal(x, y) for x, y in zip(a, b))
    return a == b

def AND(a, b):
    if a is False or b is False:
        return False
    if a is True:
        return b
    if b is True or equal(a, b):
        return a
    return ("AND", a, b)

def OR(a, b):
    if a is True or b is True:
        return True
    if a is False:
        return b
    if b is False or equal(a, b):
        return a
    return ("OR", a, b)

def restrict(f, x, value):
    if isinstance(f, bool):
        return f
    if isinstance(f, int):
        return value == (f > 0) if abs(f) == x else f
    op, a, b = f
    operation = AND if op == "AND" else OR
    return operation(
        restrict(a, x, value),
        restrict(b, x, value)
    )

def eliminate(f, x):
    return OR(restrict(f, x, False),
              restrict(f, x, True))

f = AND(OR(1, 2), OR(-1, 3))

result = eliminate(f, 1)
print("Compressed:", result)
assert result == ("OR", 2, 3)
print("PASS")
