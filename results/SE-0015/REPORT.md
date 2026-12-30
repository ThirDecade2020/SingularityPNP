# SE-0015 — Parity Projection and Memoized Traversal

## Results

- 2,688 semantic comparisons passed.
- 364 exact structural and size comparisons passed.
- Three memoization structural comparisons passed.
- At 12 XOR gates: baseline peak 2,085 nodes,
  recursive peak 100 nodes.
- At 128 XOR gates: peak 1,028 nodes.
- At 12 XOR gates: memoization reduced measured
  computations from 52,984 to 2,062.
- Unmemoized traversal exceeded the 500,000-request
  budget from 16 XOR gates onward in tested sizes.

## Reproduce

    python3 results/SE-0015/parity-invariant.py
    python3 results/SE-0015/parity-benchmark.py

## Scope

Baseline traversal counters are uninstrumented.
Traversal counts and timings may vary with iteration
order and environment.

The structural benchmark uses a controlled Python
recursion limit of 4096.

See SL-0014 for the mathematical invariant.
Universal polynomial bounds remain unresolved.
Independent reproduction remains pending.
