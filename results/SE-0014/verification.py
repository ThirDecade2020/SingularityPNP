import itertools
import random
import rho

def build(clauses):
    return rho.make_and(
        rho.make_or(rho.lit(v) for v in c) for c in clauses
    )

def pairs(m):
    return [c for i in range(1,m+1)
            for c in [(-i,i+m),(i,-(i+m))]]

def depends(f,x):
    if f[0]=="L":
        return abs(f[1])==x
    return f[0] in ("A","O") and any(
        depends(c,x) for c in f[1]
    )

def local(f,x):
    if f[0]!="A":
        return rho.exists(f,x)
    a,b=[],[]
    for c in f[1]:
        (a if depends(c,x) else b).append(c)
    if not a: return f
    return rho.make_and(b+[rho.exists(rho.make_and(a),x)])

def recursive(f,x):
    if not depends(f,x): return f
    if f[0]=="O":
        return rho.make_or(recursive(c,x) for c in f[1])
    if f[0]=="A":
        a,b=[],[]
        for c in f[1]:
            (a if depends(c,x) else b).append(c)
        r=recursive(a[0],x) if len(a)==1 else \
            rho.exists(rho.make_and(a),x)
        return rho.make_and(b+[r])
    return rho.exists(f,x)

def substitute(f,x,t,memo):
    if id(f) in memo: return memo[id(f)]
    r=f
    if f[0]=="L" and abs(f[1])==x:
        r=rho.lit(t if f[1]>0 else -t)
    elif f[0] in ("A","O"):
        gate=rho.make_and if f[0]=="A" else rho.make_or
        r=gate(substitute(c,x,t,memo) for c in f[1])
    memo[id(f)]=r
    return r

def equivalence(f,x):
    if f[0]=="A":
        for c in f[1]:
            if c[0]!="O" or len(c[1])!=2: continue
            if rho.lit(-x) not in c[1]: continue
            t=next(v for v in c[1] if v!=rho.lit(-x))
            if t[0]!="L" or abs(t[1])==x: continue
            dual=rho.make_or([rho.lit(x),rho.lit(-t[1])])
            if dual in f[1]:
                return substitute(
                    rho.make_and(f[1]-{c,dual}),x,t[1],{}
                )
    return rho.exists(f,x)

def evaluate(f,a):
    t=f[0]
    if t=="T": return True
    if t=="F": return False
    if t=="L": return a[abs(f[1])]==(f[1]>0)
    values=(evaluate(c,a) for c in f[1])
    return all(values) if t=="A" else any(values)

def run(root,order,step):
    peak=rho.count_nodes(root)
    for x in order:
        root=step(root,x)
        peak=max(peak,rho.count_nodes(root))
    return root,peak

def assignments(m):
    for bits in itertools.product([False,True],repeat=m):
        yield bits,dict(zip(range(m+1,2*m+1),bits))

print("1. Independent equality pairs")
for m in range(2,13):
    rho.interner.clear()
    root,peak=run(build(pairs(m)),range(1,2*m+1),local)
    assert root==rho.TRUE and peak==6*m+1
    print(m,max(6*m+1,2**m+2*m+1),peak)

print("2. Connected equality pairs")
connected=0
for m in range(2,13):
    peaks=[]
    for step in (rho.exists,local):
        rho.interner.clear()
        root,peak=run(
            build(pairs(m)+[(-i,-i-1) for i in range(1,m)]),
            range(1,m+1),step
        )
        if m<=8:
            for bits,a in assignments(m):
                expected=not any(bits[i] and bits[i+1]
                                 for i in range(m-1))
                assert evaluate(root,a)==expected
                connected+=1
        root,p2=run(root,range(m+1,2*m+1),step)
        assert root==rho.TRUE
        peaks.append(max(peak,p2))
    assert peaks[1]==7*m
    print(m,*peaks)

assert connected==1016

print("3–4. Strict 3-CNF selector counterexample and repair")
structural=0
for m in range(2,13):
    z,w,u=2*m+1,2*m+2,2*m+3
    clauses=[(*c,z) for c in pairs(m)]+[(-z,w,u)]

    rho.interner.clear()
    initial=build(clauses)
    root,peak=run(initial,[z]+list(range(1,m+1)),local)
    target=rho.make_or(
        [rho.lit(w),rho.lit(u)]+[
            rho.make_and(rho.lit(s*(m+i))
                         for i,s in enumerate(signs,1))
            for signs in itertools.product([-1,1],repeat=m)
        ]
    )
    assert root==target
    assert rho.count_nodes(root)==2**m+2*m+3

    rho.interner.clear()
    root=build(clauses)
    initial=rho.count_nodes(root)
    root=recursive(root,z)
    repaired=initial
    for k in range(m+1):
        expected=rho.make_or([
            build(pairs(m)[2*k:]),rho.lit(w),rho.lit(u)
        ])
        assert root==expected
        structural+=1
        repaired=max(repaired,rho.count_nodes(root))
        if k<m: root=recursive(root,k+1)
    assert root==rho.TRUE and repaired==initial
    print(m,peak,repaired)

assert structural==88

print("5–6. Planted constraints and equality substitution")
semantic=exact=0
for m in (6,8,10,12):
    for seed in (42,43,44):
        rng=random.Random(seed)
        constraints=set()
        while len(constraints)<2*m:
            vs=sorted(rng.sample(range(1,m+1),3))
            signs=[rng.choice([-1,1]) for _ in vs]
            if all(s==1 for s in signs): continue
            constraints.add(tuple(v*s for v,s in zip(vs,signs)))

        z=2*m+1
        clauses=sorted(constraints)+[
            (*c,s*z) for c in pairs(m) for s in (-1,1)
        ]

        rho.interner.clear()
        f=build(clauses)
        initial=rho.count_nodes(f)
        projected,peak=run(f,[z]+list(range(1,m+1)),recursive)

        target=build([
            tuple((abs(v)+m)*(1 if v>0 else -1) for v in c)
            for c in constraints
        ])
        if m<=8:
            for _,a in assignments(m):
                assert evaluate(projected,a)==evaluate(target,a)
                semantic+=1

        oldsize=rho.count_nodes(projected)

        rho.interner.clear()
        root=rho.exists(build(clauses),z)
        newpeak=max(initial,rho.count_nodes(root))
        for k in range(m+1):
            expected=build([
                tuple((abs(v)+m if abs(v)<=k else abs(v))
                      *(1 if v>0 else -1) for v in c)
                for c in constraints
            ]+pairs(m)[2*k:])
            assert root==expected
            exact+=1
            newpeak=max(newpeak,rho.count_nodes(root))
            if k<m: root=equivalence(root,k+1)

        assert root==target and newpeak==initial
        print(m,seed,initial,peak,oldsize,newpeak,
              rho.count_nodes(root))

assert semantic==960 and exact==120

print("7. Signed equivalence substitution")
signed=0
for t in (2,-2):
    rho.interner.clear()
    root=equivalence(build([(-1,t),(1,-t),(1,3),(-1,-3)]),1)
    for y,w in itertools.product([False,True],repeat=2):
        x=y if t>0 else not y
        assert evaluate(root,{2:y,3:w})==(x!=w)
        signed+=1

print("PASS:",connected+semantic+signed,"semantic comparisons")
print("PASS:",structural+exact+11,"exact structural comparisons")
print("PASS: All benchmark families")
