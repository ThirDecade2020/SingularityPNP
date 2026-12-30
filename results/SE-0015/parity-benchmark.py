import itertools,time
import rho

original=rho.restrict

class BudgetExceeded(Exception): pass

def evaluate(f,a):
    t=f[0]
    if t=="T": return True
    if t=="F": return False
    if t=="L": return a[abs(f[1])]==(f[1]>0)
    values=(evaluate(c,a) for c in f[1])
    return all(values) if t=="A" else any(values)

def benchmark(m,mode,verify=False):
    rho.interner.clear()
    requests=computations=checks=0
    caches=[]
    memoized=mode=="memoized"

    def instrument(fn):
        cache={}
        caches.append(cache)
        def wrapped(f,*args):
            nonlocal requests,computations
            requests+=1
            if requests>500000: raise BudgetExceeded
            key=(id(f),args)
            if memoized and key in cache:
                return cache[key]
            computations+=1
            r=fn(f,*args)
            if memoized: cache[key]=r
            return r
        return wrapped

    @instrument
    def depends(f,x):
        if f[0]=="L": return abs(f[1])==x
        return f[0] in ("A","O") and any(
            depends(c,x) for c in f[1]
        )

    @instrument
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
            return rho.make_and(b+[r])
        return rho.exists(f,x)

    states=list(range(m+1,2*m+2))
    clauses=[]
    for i in range(m):
        vs=(states[i],i+1,states[i+1])
        for a,b,c in itertools.product([False,True],repeat=3):
            if c!=(a^b):
                clauses.append(tuple(
                    -v if bit else v
                    for v,bit in zip(vs,(a,b,c))
                ))

    root=rho.make_and(
        rho.make_or(rho.lit(v) for v in c)
        for c in clauses
    )

    peak=rho.count_nodes(root)
    step=rho.exists if mode=="baseline" else eliminate
    rho.restrict=original if mode=="baseline" else instrument(original)
    start=time.perf_counter()

    try:
        for x in states[1:-1]:
            for cache in caches: cache.clear()
            root=step(root,x)
            peak=max(peak,rho.count_nodes(root))
        status="PASS"
    except BudgetExceeded:
        root=None
        status="BUDGET"
    finally:
        rho.restrict=original

    elapsed=time.perf_counter()-start

    if verify:
        assert root is not None
        vs=list(range(1,m+1))+[states[0],states[-1]]
        for bits in itertools.product([False,True],repeat=m+2):
            expected=bits[-1]==bool(sum(bits[:-1])%2)
            assert evaluate(root,dict(zip(vs,bits)))==expected
            checks+=1

    print(m,mode,peak,requests,computations,
          round(elapsed,6),status,sep=" | ",flush=True)
    return root,checks

print("XORs | Mode | Peak | Requests | Computations | Seconds | Status")

semantic=0
for m in (4,6,8,10,12):
    for mode in ("baseline","recursive"):
        _,n=benchmark(m,mode,verify=m<=8)
        semantic+=n

assert semantic==2688

structural=0
for m in (4,8,12,16,20,24,32):
    a,_=benchmark(m,"recursive")
    b,_=benchmark(m,"memoized")
    assert b is not None
    if a is not None:
        assert a==b
        structural+=1

print("PASS:",semantic,"semantic comparisons")
print("PASS:",structural,"memoization structural comparisons")
