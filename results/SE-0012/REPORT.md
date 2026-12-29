# SE-0012 — Structural Compression and Memoized Restriction

## Status

Internally reproduced and semantically verified.
Independent verification pending.

## Experimental Results

- Memoization: 36 semantic checks.
- Scaling: 280 semantic checks across 28 instances.
- Ablation: 108 semantic checks across 12 configurations.
- Total: 424 successful semantic checks.

## Memoized Restriction

| Instance | Baseline computations | Memoized | Reduction |
|---|---:|---:|---:|
| Majority-positive SAT | 6612 | 1271 | 80.78% |
| Random-sign UNSAT | 3202 | 579 | 81.92% |

Reachable-node traces remained unchanged.

All tested stages satisfied the conditional SL-0011
restriction computation bound.

## Scaling

28 instances covering 6, 8, 10 and 12 variables.
Majority-positive, random-sign and planted-SAT families.

- 20 SAT and 8 UNSAT instances.
- 252 elimination stages and 28 initial checks.
- Zero semantic discrepancies.
- Zero restriction-bound violations.
- Peak reachable-node count never exceeded initial count.

## Optimization Ablation

Percentage increase in elimination gate calls when
each optimization is individually disabled:

| Optimization | SAT | UNSAT |
|---|---:|---:|
| Constant simplification | 132.1% | 663.0% |
| Structural interning | 0.0% | 0.0% |
| Idempotence | 52.5% | 3.4% |
| Flattening | 28.1% | 1.9% |
| Complement elimination | 0.0% | 24.0% |

Structural interning reduced peak physical nodes
by 74.2% for SAT and 73.5% for UNSAT.

Counted node allocation events decreased by
84.8% and 83.2%, respectively.

Constant simplification had the largest observed
effect on elimination gate calls.

## Mathematical Connection

SL-0011 establishes a conditional bound on distinct
restriction computations under abstract DAG traversal
and memoization assumptions.

These experiments support the tested implementation
behavior but do not formally establish correspondence
between the Python implementation and Lean model.

## Reproduction

From results/SE-0012:

    PYTHONHASHSEED=42 python3 memoization.py
    PYTHONHASHSEED=42 python3 scaling.py
    PYTHONHASHSEED=42 python3 ablation-benchmark.py
    shasum -a 256 -c SHA256SUMS

Python standard library only.

## Limitations

- Bounded instances, not adversarial worst-case coverage.
- Ablation uses a tuple-based representation; memoization
  and scaling use the original frozenset representation.
- Optimization effects may interact.
- Allocation counts exclude temporary objects and constants.
- Reachable-node counts do not measure total memory.
- Gate calls do not measure total computational complexity.
- Execution timings are single-run observations.
- Memoization registry counts include two retained constants.
- Exhaustive semantic checking is an experimental oracle,
  not part of the proposed SAT decision algorithm.
- Universal polynomial representation and runtime bounds
  remain unproven.

P versus NP remains unresolved.
