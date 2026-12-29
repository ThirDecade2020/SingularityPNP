class Engine:
    def __init__(self, disabled=None):
        self.disabled = disabled
        self.registry = {}
        self.TRUE = ("T",)
        self.FALSE = ("F",)
        self.allocations = 0
        self.calls = 0

    def intern(self, key):
        if self.disabled == "interning":
            self.allocations += 1
            return tuple(list(key))
        if key not in self.registry:
            self.registry[key] = key
            self.allocations += 1
        return self.registry[key]

    def lit(self, v):
        return self.intern(("L", v))

    def gate(self, kind, children):
        self.calls += 1
        identity = self.TRUE if kind == "A" else self.FALSE
        annihilator = self.FALSE if kind == "A" else self.TRUE
        operands = []

        for c in children:
            if self.disabled != "constants":
                if c == annihilator:
                    return annihilator
                if c == identity:
                    continue
            if self.disabled != "flattening" and c[0] == kind:
                operands.extend(c[1])
            else:
                operands.append(c)

        if self.disabled != "complement":
            literals = {c[1] for c in operands if c[0] == "L"}
            if any(-v in literals for v in literals):
                return annihilator

        if self.disabled != "idempotence":
            operands = list(set(operands))

        operands.sort(key=repr)

        if not operands:
            return identity
        if len(operands) == 1:
            return operands[0]

        return self.intern((kind, tuple(operands)))

    def restrict(self, f, x, val):
        if f[0] in ("T", "F"):
            return f
        if f[0] == "L":
            if abs(f[1]) == x:
                return self.TRUE if (f[1]>0) == val else self.FALSE
            return f
        return self.gate(
            f[0], (self.restrict(c,x,val) for c in f[1])
        )

    def exists(self, f, x):
        return self.gate("O", [
            self.restrict(f,x,False),
            self.restrict(f,x,True)
        ])

def metrics(root):
    seen = set()
    structural = set()
    edges = 0

    def visit(f):
        nonlocal edges
        if id(f) in seen:
            return
        seen.add(id(f))
        structural.add(f)
        if f[0] in ("A","O"):
            edges += len(f[1])
            for c in f[1]:
                visit(c)

    visit(root)
    return len(seen), len(structural), edges
