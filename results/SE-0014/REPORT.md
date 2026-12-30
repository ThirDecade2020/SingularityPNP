# SE-0014 — Progressive Elimination Optimization

## Results

| Benchmark | Previous peak | Improved peak |
|---|---:|---:|
| Independent pairs (m=12) | 4121 | 73 |
| Connected pairs (m=12) | 402 | 84 |
| Strict 3-CNF selector (m=12) | 4123 | 78 |
| Planted constraints (m=12, seed=43) | 267 | 123 |

For the final benchmark, literal substitution reduced
the projected representation from 240 to 46 nodes,
matching the explicitly constructed target.

## Verification

- 1,984 semantic comparisons passed.
- 219 exact structural comparisons passed.
- Positive and negative equivalence substitutions passed.
- The independent-pair baseline peak is calculated
  from SL-0012; other comparison peaks were measured.

## Reproduce

    python3 results/SE-0014/verification.py

The reference rho.py snapshot is unchanged from SE-0013.

## Mathematical Foundation

- [SL-0012](../../proofs/SL-0012.md)
- [SL-0013](../../proofs/SL-0013.md)

## Limitations

These are bounded experiments on selected families.
Peak reachable node counts do not measure total runtime,
memory consumption or all intermediate allocations.

The production solver remains unchanged.
Universal polynomial bounds and independent verification
remain outstanding. No algorithmic novelty is claimed.
