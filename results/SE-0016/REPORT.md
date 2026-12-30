# SE-0016 — Interconnected Parity Expansion

## Results

| Vertices | Intermediate nodes | Final nodes | Compact target |
|---:|---:|---:|---:|
| 4 | 47 | 33 | 25 |
| 8 | 467 | 437 | 141 |
| 12 | 6319 | 6273 | 353 |
| 14 | 24809 | 24755 | 495 |

- 3,616 semantic comparisons passed.
- 78 exact structural and size comparisons passed.
- Peak edge count at 14 vertices: 237,668.
- Cycle, ladder and complete-graph networks tested.
- Larger semantic checks use deterministic sampling.

## Reproduce

    python3 results/SE-0016/verification.py

The reference rho.py snapshot remains unchanged.

## Mathematical Foundation

See SL-0015 for the exact intermediate-size formula
and compact projection equivalence.

The exponential bound concerns the specified
reference algorithm and hidden-first projection order,
not all SAT algorithms.

Independent reproduction, novelty assessment and
universal complexity bounds remain outstanding.
