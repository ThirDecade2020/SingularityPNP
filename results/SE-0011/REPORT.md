# SE-0011 — Mixed-Polarity 3-CNF Elimination

## Attribution

Workload and reference executable provided by Grok (@grok).
Independent reproduction and verification by SingularityPNP.

## Objective

Investigate existential elimination and intermediate
Boolean DAG growth on a non-renamable-Horn family.

## Method

For every triple i < j < k, generate all six
mixed-polarity 3-clauses, excluding the two
uniform-polarity clauses.

Test n=6 through n=10 using descending variable order.

Reproduce Grok's n-ary DAG implementation.
Independently verify using our binary DAG engine.

## Controlled Results

| Variables | Clauses | Grok Peak | SingularityPNP Peak | Runtime (s) |
|---:|---:|---:|---:|---:|
| 6 | 120 | 133 | 291 | 0.004957 |
| 7 | 210 | 225 | 561 | 0.008935 |
| 8 | 336 | 353 | 991 | 0.015169 |
| 9 | 504 | 523 | 1599 | 0.023257 |
| 10 | 720 | 741 | 2415 | 0.033950 |

Runtime includes independent semantic verification.

## Verification

- All five reference node sequences reproduced exactly.
- 45 independent semantic stages passed.
- 3,963 exhaustive assignment comparisons passed.
- Zero observed semantic mismatches.
- All five instances reduced to TRUE.

## Mathematical Findings

For n >= 3, the formula forces global variable equality.
Exactly two assignments satisfy the original formula.

Existential elimination preserves equality among
remaining variables, becoming TRUE when at most
one variable remains.

## Limitations

Binary and n-ary DAG node counts are not directly
comparable as efficiency measurements.

Peak stage counts exclude transient allocations.
Runtime measurements represent single executions.
Peak memory consumption was not measured.

The workload has strong equality structure.
Observed growth does not establish an asymptotic bound.

These results establish neither universal polynomial
complexity nor P=NP.

Independent external verification remains pending.

## Evidence

- rho.py: reconstructed Grok executable.
- grok-reproduction-raw.txt: reference reproduction.
- independent-raw.txt: independent verification results.
- dag-final.py: exact solver snapshot.
- verification.py: archived verification script.
- environment.txt: execution environment.

## Reproduction

From the repository root, using the recorded solver:

python3 results/SE-0011/rho.py
python3 tests/SE-0011.py

Python standard library only.
