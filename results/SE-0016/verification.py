import itertools,random,math
from functools import cache
import rho

original=rho.restrict

def AND(*c): return rho.make_and(c)
def OR(*c): return rho.make_or(c)
def L(v): return rho.lit(v)

def eq(a,b):
    return AND(OR(L(-a),L(b)),OR(L(a),L(-b)))

def xor(u,v,w):
    return AND(*[
        OR(*(L(-x if b else x)
             for x,b in zip((u,v,w),bits)))
        for bits in itertools.product([False,True],repeat=3)
        if bits[2]!=(bits[0]^bits[1])
    ])

@cache
def restrict(f,x,b):
    return original(f,x,b)

rho.restrict=restrict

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

def step(root,x):
    for fn in (restrict,depends,eliminate):
        fn.cache_clear()
    root=eliminate(root,x)
    work=sum(fn.cache_info().misses
             for fn in (restrict,depends,eliminate))
    return root,work

def evaluate(f,a):
    t=f[0]
    if t=="T": return True
    if t=="F": return False
    if t=="L": return a[abs(f[1])]==(f[1]>0)
    values=(evaluate(c,a) for c in f[1])
    return all(values) if t=="A" else any(values)

def oracle(n,edges,bits):
    graph=[[] for _ in range(n+1)]
    for (u,v),b in zip(edges,bits):
        graph[u].append((v,b))
        graph[v].append((u,b))
    labels={1:False}
    stack=[1]
    while stack:
        u=stack.pop()
        for v,b in graph[u]:
            expected=labels[u]^b
            if v in labels:
                if labels[v]!=expected: return False
            else:
                labels[v]=expected
                stack.append(v)
    return True

def metrics(root):
    seen=set()
    edges=0
    def visit(f):
        nonlocal edges
        if id(f) in seen: return
        seen.add(id(f))
        if f[0] in ("A","O"):
            edges+=len(f[1])
            for c in f[1]: visit(c)
    visit(root)
    return len(seen),edges

print("1. Network semantic verification")
semantic=0

for n in (4,6,8,10):
    h=n//2
    families={
        "Cycle":[(i,i+1) for i in range(1,n)]+[(1,n)],
        "Ladder":[(i,i+1) for i in range(1,h)]
                 +[(i,i+1) for i in range(h+1,n)]
                 +[(i,i+h) for i in range(1,h+1)],
        "Complete":list(itertools.combinations(range(1,n+1),2))
    }

    for family,edges in families.items():
        rho.interner.clear()
        root=AND(*(xor(u,v,w)
                   for w,(u,v) in enumerate(edges,n+1)))

        peak=initial=rho.count_nodes(root)
        work=0
        for x in range(1,n+1):
            root,w=step(root,x)
            work+=w
            peak=max(peak,rho.count_nodes(root))

        rng=random.Random(42)
        e=len(edges)
        if e<=12:
            samples=itertools.product([False,True],repeat=e)
        else:
            samples=[]
            for _ in range(128):
                h=[False]+[bool(rng.getrandbits(1)) for _ in range(n)]
                samples.append(tuple(h[u]^h[v] for u,v in edges))
                samples.append(tuple(bool(rng.getrandbits(1)) for _ in edges))

        checks=0
        for bits in samples:
            a=dict(zip(range(n+1,n+e+1),bits))
            assert evaluate(root,a)==oracle(n,edges,bits)
            checks+=1

        semantic+=checks
        print(family,n,e,initial,peak,work,checks,flush=True)

assert semantic==3616

print("2. Complete-graph exact structural verification")
structural=0

for n in list(range(3,13))+[14]:
    rho.interner.clear()
    edges={
        e:i for i,e in enumerate(
            itertools.combinations(range(1,n+1),2),n+1
        )
    }

    root=AND(*(xor(u,v,w) for (u,v),w in edges.items()))
    trace=[metrics(root)]

    for k in range(1,n):
        root,_=step(root,k)

        @cache
        def prefix(j,context):
            if j==0: return rho.TRUE
            branches=[]
            for b in (False,True):
                children=[prefix(j-1,(b,)+context)]
                children.extend(
                    eq(edges[j,r],-r if b else r)
                    for r in range(k+1,n+1)
                )
                children.extend(
                    L(edges[j,t] if b^v else -edges[j,t])
                    for t,v in zip(range(j+1,k+1),context)
                )
                branches.append(AND(*children))
            return OR(*branches)

        expected=AND(prefix(k,()),*[
            xor(u,v,w) for (u,v),w in edges.items() if u>k
        ])

        assert root==expected,(n,k)
        predicted=3*n*n-n+1+3*(2**k-1)-2*k*k-int(k==n-1)
        assert rho.count_nodes(root)==predicted
        trace.append(metrics(root))
        structural+=1

    intermediate=rho.count_nodes(root)

    target=AND(*[
        xor(edges[1,i],edges[1,j],edges[i,j])
        for i,j in itertools.combinations(range(2,n+1),2)
    ])
    compact=rho.count_nodes(target)
    assert compact==3*n*n-7*n+5

    root,_=step(root,n)
    trace.append(metrics(root))

    print(n,"intermediate:",intermediate,
          "final:",rho.count_nodes(root),
          "compact:",compact,
          "peak edges:",max(b for a,b in trace),
          flush=True)

assert structural==78

print("PASS:",semantic,"semantic comparisons")
print("PASS:",structural,"exact structural comparisons")
