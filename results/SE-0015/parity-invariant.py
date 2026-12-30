import sys,itertools
from functools import cache
import rho

sys.setrecursionlimit(4096)
rho.restrict=cache(rho.restrict)

def AND(*c): return rho.make_and(c)
def OR(*c): return rho.make_or(c)
def L(v): return rho.lit(v)

def eq(a,b):
    return AND(OR(L(-a),L(b)),OR(L(a),L(-b)))

@cache
def depends(f,x):
    if f[0]=="L": return abs(f[1])==x
    return f[0] in ("A","O") and any(
        depends(c,x) for c in f[1]
    )

@cache
def eliminate(f,x):
    if not depends(f,x): return f
    if f[0]=="O":
        return rho.make_or(eliminate(c,x) for c in f[1])
    if f[0]=="A":
        a,b=[],[]
        for c in f[1]:
            (a if depends(c,x) else b).append(c)
        r=eliminate(a[0],x) if len(a)==1 else \
            rho.exists(rho.make_and(a),x)
        return AND(*b,r)
    return rho.exists(f,x)

checks=0
for m in list(range(2,17))+[24,32,64,128]:
    rho.interner.clear()
    states=list(range(m+1,2*m+2))
    gates=[]

    for i in range(m):
        vs=(states[i],i+1,states[i+1])
        gates.append(AND(*[
            OR(*(L(-v if bit else v)
                 for v,bit in zip(vs,bits)))
            for bits in itertools.product([False,True],repeat=3)
            if bits[2]!=(bits[0]^bits[1])
        ]))

    root=AND(*gates)
    peak=rho.count_nodes(root)
    assert peak==8*m+3

    p0=eq(states[0],1)
    p1=eq(states[0],-1)

    for k in range(2,m+1):
        rho.restrict.cache_clear()
        depends.cache_clear()
        eliminate.cache_clear()

        root=eliminate(root,states[k-1])

        prefix=OR(
            AND(p0,eq(k,states[k])),
            AND(p1,eq(k,-states[k]))
        )

        assert root==AND(prefix,*gates[k:])

        predicted=8*m+3 if k==m else 8*m+4
        assert rho.count_nodes(root)==predicted

        peak=max(peak,predicted)
        checks+=1

        p0,p1=(
            OR(AND(p0,L(-k)),AND(p1,L(k))),
            OR(AND(p0,L(k)),AND(p1,L(-k)))
        )

    print(m,"XOR gates | Peak:",peak,flush=True)

assert checks==364
print("PASS:",checks,"exact structural and size comparisons")
