# SL-0010 — Compaction Semantic Correctness

## Status

Lean-verified under an abstract Boolean expression
and registry model. Independent review pending.

## Results

- 22/22 theorem declarations verified.
- Abstract compaction semantics established.
- Registry initialization established.
- Boolean constant identifiers preserved.
- Empty-cache validity established.
- Old-to-new identifier semantic correspondence established.
- Memoization and cache invariants established.
- Abstract executable reconstruction accepted.
- Expression reconstruction totality established.
- Computed and memoized compaction correctness established.
- Final theorem SL0010 is axiom-free.
- No sorryAx dependencies.

## Scope and limitations

The final theorem establishes semantic preservation
for valid registered compaction evaluations.

The executable rebuildExpr establishes terminating
expression reconstruction using unoptimized gates.

Concrete DAG postorder traversal, mapping completeness,
actual cache invalidation and Python implementation
correspondence remain unverified.

The executable does not establish actual DAG compaction
or storage reduction.

Polynomial runtime, polynomial storage and P=NP
remain unproven.

## Reproduction

    LEAN_PATH=formal lean -o formal/SL0004.olean formal/SL0004.lean
    LEAN_PATH=formal lean -o formal/SL0007.olean formal/SL0007.lean
    LEAN_PATH=formal lean formal/SL0010.lean

See lean-verification.txt and SHA256SUMS.txt.
