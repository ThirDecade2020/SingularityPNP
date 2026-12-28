# SL-0006 — DAG-Unfolding Separation

## Status

Lean-verified. Independent review pending.

## Result

For every natural number k, the explicit construction
separationDAG k satisfies:

- Valid acyclic DAG structure.
- Exact registry size: 2k + 4.
- Exact unfolded size of both roots: 2^(k+1) - 1.
- Existence and uniqueness of both unfolded sizes.

## Verification

- Formal source: formal/SL0006.lean
- Supporting model: formal/DAG.lean
- Original proof: proofs/SL-0006.md
- Verified theorems: 16/16
- Unresolved goals: 0
- sorryAx dependencies: 0
- Axioms: standard Lean axioms only.

## Scope and limitations

The construction bypasses Boolean simplification.
Registry size includes two constant nodes.
Unfolded size counts repeated subexpressions separately.

This establishes linear registry growth alongside
exponential unfolded expression growth.

It does not establish an exponential runtime lower bound,
correspondence with the simplified Python engine,
or a universal polynomial representation bound.

Independent mathematical review remains pending.
