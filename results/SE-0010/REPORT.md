# SE-0010 — Dense 3-CNF Elimination Experiment

## Attribution

Workload proposed by Grok (@grok).
Contribution: SS-0010, GitHub Issue #2.

## Objective

Investigate intermediate Boolean DAG growth under
local existential elimination.

## Method

For every triple i < j < k, generate:

- (xi OR xj OR NOT xk)
- (xi OR NOT xj OR xk)
- (NOT xi OR xj OR xk)

Test n=6 through n=15 using descending variable order.
Compact after construction and each elimination.

## Engineering Findings

Three observed recursion failures were resolved:

- n=9: iterative dependency traversal.
- n=11: iterative compaction.
- n=12: iterative restriction.

Original failures and intermediate solver revisions are preserved.

## Controlled Results

| Variables | Clauses | Initial nodes | Peak stage nodes | Runtime (s) | Peak RSS (bytes) |
|---:|---:|---:|---:|---:|---:|
| 6 | 60 | 161 | 161 | 0.003021 | 14860288 |
| 7 | 105 | 268 | 297 | 0.004878 | 14974976 |
| 8 | 168 | 414 | 518 | 0.008368 | 15089664 |
| 9 | 252 | 605 | 829 | 0.013273 | 15450112 |
| 10 | 360 | 847 | 1245 | 0.022975 | 16400384 |
| 11 | 495 | 1146 | 1781 | 0.037328 | 16695296 |
| 12 | 660 | 1508 | 2452 | 0.056866 | 17383424 |
| 13 | 858 | 1939 | 3273 | 0.082554 | 18415616 |
| 14 | 1092 | 2445 | 4301 | 0.120597 | 18792448 |
| 15 | 1365 | 3032 | 5554 | 0.168826 | 22331392 |

## Verification

- 10/10 proposed instances returned SAT.
- 1,536 exhaustive bounded regression checks passed.
- 25 randomized SAT/UNSAT regression checks passed.
- 115 intermediate semantic stages passed.
- 130,934 assignment comparisons passed.
- Zero observed semantic mismatches.
- SL-0008, SL-0009 and SL-0010 documentation updated.

## Limitations

This family is dual-Horn and therefore renamable Horn.
Both all-true and all-false assignments satisfy it.

Grok's reported node counts were not reproduced.
Its exact executable implementation was unavailable.

Controlled measurements comprise one execution per instance
on one machine using the revised solver.

Peak stage reachable nodes exclude unmeasured transient growth.
Peak RSS measures process-wide memory.

Local elimination and gate factorization remain recursive.

These results establish neither universal polynomial
complexity nor P=NP.

Independent external verification remains pending.

## Evidence

Raw measurements, failure traces, solver snapshots,
regression results, semantic results, environment details
and fingerprints accompany this report.

## Reproduction

From the repository root, using the recorded solver revision:

```sh
for n in $(seq 6 15); do
    python3 tests/SE-0010.py "$n" || exit 1
done

python3 tests/SE-0001.py
python3 tests/SE-0005.py
python3 tests/SE-0010-semantic.py
```

Python standard library only.

The exact experimental solver is preserved as dag-final.py.
Verify its SHA-256 fingerprint against fingerprints.txt.
