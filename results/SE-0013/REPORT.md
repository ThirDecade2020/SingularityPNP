# SE-0013 — Adversarial Elimination Order

## Results

- Nine equality-pair sizes, m=2 through 10.
- 108 exact intermediate DAG structural comparisons passed.
- Nine strict 3-CNF reductions passed.
- Nine interleaved elimination comparisons passed.
- At m=10: block-order peak 1,045 nodes;
  interleaved peak 61 nodes.

## Reproduce

Run `python3 results/SE-0013/verification.py`
from the repository root.

The experiment uses an unchanged snapshot of the
SE-0012 reference rewriting implementation.

See SL-0012 for the general proof and its limitations.

Independent reproduction remains pending.
