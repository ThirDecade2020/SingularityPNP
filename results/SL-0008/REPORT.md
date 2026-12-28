# SL-0008 — Restriction Semantic Correctness

## Status

Lean-verified under an abstract expression and registry model.
Independent review pending.

## Results

- 18/18 theorem declarations verified.
- Assignment substitution semantics established.
- Structural expression restriction correctness established.
- Integration with SL-0007 gate rewriting established.
- Abstract restriction map invariants established.
- Computed and cached restriction correctness established.
- Final theorem SL0008.SL0008 depends only on propext.
- No sorryAx dependencies.

## Scope and limitations

For completed registered restriction evaluations under
valid abstract registry and restriction map invariants,
the result evaluates identically to the source expression
under the corresponding substituted assignment.

The formalization uses Boolean expressions rather than
concrete DAG nodes.

Concrete postorder traversal, executable Python correspondence,
and implementation-level termination remain unverified.

Polynomial runtime, polynomial storage and P=NP remain unproven.

## Reproduction

    lean -o formal/SL0004.olean formal/SL0004.lean
    LEAN_PATH=formal lean -o formal/SL0007.olean formal/SL0007.lean
    LEAN_PATH=formal lean formal/SL0008.lean

See lean-verification.txt and SHA256SUMS.txt.
