nodes = []
index = {}

def intern(key):
    if key not in index:
        index[key] = len(nodes)
        nodes.append(key)
    return index[key]

def literal(x):
    return intern(("LIT", x))

def combine(op, a, b):
    if a == b:
        return a
    return intern((op, min(a, b), max(a, b)))

from functools import lru_cache

FALSE = intern(("CONST", False))
TRUE = intern(("CONST", True))

def gate(op, a, b):
    if op == "AND":
        if FALSE in (a, b):
            return FALSE
        if a == TRUE:
            return b
        if b == TRUE:
            return a
    else:
        if TRUE in (a, b):
            return TRUE
        if a == FALSE:
            return b
        if b == FALSE:
            return a

    return combine(op, a, b)

@lru_cache(maxsize=None)
def restrict(node, x, value):
    restricted = {}
    stack = [(node, False)]

    while stack:
        current, expanded = stack.pop()

        if current in restricted:
            continue

        op, *args = nodes[current]

        if op == "CONST":
            restricted[current] = current
        elif op == "LIT":
            v = args[0]
            restricted[current] = (
                current if abs(v) != x
                else TRUE if value == (v > 0)
                else FALSE
            )
        elif expanded:
            a, b = args
            restricted[current] = gate(
                op, restricted[a], restricted[b]
            )
        else:
            a, b = args
            stack.append((current, True))
            stack.append((b, False))
            stack.append((a, False))

    return restricted[node]

def eliminate(node, x):
    return gate("OR", restrict(node, x, False),
                      restrict(node, x, True))

def compact(root):
    old = nodes.copy()
    nodes.clear()
    index.clear()
    restrict.cache_clear()
    cached_gate.cache_clear()
    depends.cache_clear()

    intern(("CONST", False))
    intern(("CONST", True))

    rebuilt = {}
    stack = [(root, False)]

    while stack:
        node, expanded = stack.pop()

        if node in rebuilt:
            continue

        op, *args = old[node]

        if op in ("CONST", "LIT"):
            rebuilt[node] = intern(old[node])
        elif expanded:
            a, b = args
            rebuilt[node] = gate(op, rebuilt[a], rebuilt[b])
        else:
            a, b = args
            stack.append((node, True))
            stack.append((b, False))
            stack.append((a, False))

    return rebuilt[root]

@lru_cache(maxsize=None)
def depends(node, x):
    seen = set()
    stack = [node]

    while stack:
        current = stack.pop()
        if current in seen:
            continue
        seen.add(current)

        op, *args = nodes[current]

        if op == "LIT" and abs(args[0]) == x:
            return True

        if op in ("AND", "OR"):
            stack.extend(args)

    return False


def eliminate_local(node, x):
    if not depends(node, x):
        return node

    op, *args = nodes[node]

    if op == "AND":
        a, b = args

        if not depends(a, x):
            return gate("AND", a, eliminate_local(b, x))

        if not depends(b, x):
            return gate("AND", eliminate_local(a, x), b)

    return eliminate(node, x)

def choose_variable(root, variables):
    seen = set()
    stack = [root]

    while stack:
        node = stack.pop()

        if node in seen:
            continue

        seen.add(node)
        op, *args = nodes[node]

        if op in ("AND", "OR"):
            stack.extend(args)

    return min(
        variables,
        key=lambda x: (
            sum(depends(node, x) for node in seen),
            x
        )
    )

original_gate = gate

def gate(op, a, b):
    opposite = "OR" if op == "AND" else "AND"

    for first, second in ((a, b), (b, a)):
        kind, *children = nodes[second]

        if kind == opposite and first in children:
            return first

    return original_gate(op, a, b)

absorption_gate = gate

def gate(op, a, b):
    left = nodes[a]
    right = nodes[b]

    if left[0] == right[0] == "LIT":
        if left[1] == -right[1]:
            return FALSE if op == "AND" else TRUE

    return absorption_gate(op, a, b)

complement_gate = gate

def gate(op, a, b):
    opposite = "OR" if op == "AND" else "AND"

    left = nodes[a]
    right = nodes[b]

    if left[0] == right[0] == opposite:
        shared = set(left[1:]) & set(right[1:])

        if shared:
            common = min(shared)
            u = next(v for v in left[1:] if v != common)
            v = next(v for v in right[1:] if v != common)

            return gate(opposite, common, gate(op, u, v))

    return complement_gate(op, a, b)


memoized_gate = gate

@lru_cache(maxsize=None)
def cached_gate(op, a, b):
    return memoized_gate(op, a, b)

def gate(op, a, b):
    return cached_gate(op, min(a, b), max(a, b))
