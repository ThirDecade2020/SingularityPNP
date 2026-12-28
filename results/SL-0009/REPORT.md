# SL-0009 — Local Existential Elimination Correctness

## Status

Lean-verified under an abstract Boolean expression model.
Independent review pending.

## Results

- 16/16 theorem declarations verified.
- Syntactic independence and substitution invariance established.
- Boolean existential quantification semantics established.
- Independent conjunction factorization established.
- Baseline elimination correctness established.
- All four local elimination cases verified.
- Abstract executable termination established.
- Executable correspondence with the relational model established.
- Final relational theorem SL0009 depends only on propext.
- Final executable theorem depends on standard Lean axioms.
- No sorryAx dependencies.

## Scope and limitations

The abstract executable localEliminate preserves existential
quantification for every Boolean expression and assignment.

The relational model integrates SL-0007 and SL-0008.
The identities underlying SL-0001 and SL-0002 are
formalized directly in Boolean semantics.

The executable uses expression-level restriction and
unoptimized gate construction.

Concrete DAG dependency traversal, optimized Python
implementation correspondence, and cache behavior
remain unverified.

Polynomial runtime, polynomial storage and P=NP
remain unproven.

## Reproduction

    LEAN_PATH=formal lean -o formal/SL0004.olean formal/SL0004.lean
    LEAN_PATH=formal lean -o formal/SL0007.olean formal/SL0007.lean
    LEAN_PATH=formal lean -o formal/SL0008.olean formal/SL0008.lean
    LEAN_PATH=formal lean formal/SL0009.lean

See lean-verification.txt and SHA256SUMS.txt.
