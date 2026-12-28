# SL-0004 — Recursive Boolean Rewriting Termination

## Status
Lean-verified under the abstract size-based evaluation model.
Independent verification pending.

## Formal Results
- 14 theorems verified.
- Positive unfolded expression measure established.
- Nonrecursive output size bounds established.
- Both factorization calls strictly decrease the measure.
- Every abstract input admits a finite evaluation.
- Every completed evaluation preserves the size bound.
- Zero compiler errors.
- No sorryAx dependencies.

## Established Bounds
M = 3 + 2W(C) + W(U) + W(V)
M1 < M
M2 < M
W(output) <= M

## Verification Environment
Lean 4.37.1.
No Mathlib or external proof libraries.
Standard axioms: propext, Classical.choice, Quot.sound.

## Limitations
The evaluation relation operates on natural-number sizes,
not concrete Boolean expressions or DAG nodes.
Expression-level and Python implementation correspondence
remain unverified.
Termination does not establish polynomial runtime or storage.
Python recursion and memory limits remain separate constraints.
P versus NP remains unresolved.

## Reproduction
lean formal/SL0004.lean
