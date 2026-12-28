# SL-0007 — Boolean Rewriting Semantic Correctness

## Status

Lean-verified under an abstract expression and registry model.
Independent review pending.

## Results

- 32/32 theorem declarations verified.
- Fundamental Boolean identities established.
- Assignment-based expression semantics established.
- Abstract structural interning correctness established.
- Nonrecursive and recursive rewriting correctness established.
- Cache initialization, insertion, lookup, preservation and reset invariants established.
- Integrated registered gate semantic correctness established.
- Final theorem SL0007.SL0007 is axiom-free.
- No sorryAx dependencies.

## Scope and limitations

The integrated theorem establishes semantic correctness
for completed registered gate evaluations under valid
abstract registry and cache invariants.

The registry stores Boolean expressions rather than
concrete DAG nodes. Cache validity is an explicit
assumption supported by abstract invariant-preservation
theorems.

Expression-level termination, concrete DAG correspondence,
and correspondence with the executable Python implementation
remain unverified.

Polynomial representation size, polynomial runtime,
and P=NP remain unproven.

## Reproduction

    lean -o formal/SL0004.olean formal/SL0004.lean
    LEAN_PATH=formal lean formal/SL0007.lean

See lean-verification.txt and SHA256SUMS.txt.
