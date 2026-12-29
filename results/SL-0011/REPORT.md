# SL-0011 — Memoized Restriction Bound

## Status

Internally formally verified.
Independent verification pending.

## Mathematical result

For an elimination step with S reachable input nodes,
the number of distinct reachable node-Boolean keys
is at most 2S.

For n elimination steps satisfying the per-step
restriction computation bound:

    R_total <= 2 * sum(S_k) <= 2 * n * S_max

## Formal verification

- 16 SL-0011 theorems audited.
- 23 DAG dependency theorems compiled.
- Clean isolated compilation.
- Zero compilation errors or warnings.
- Zero sorryAx dependencies.
- Only standard Lean axioms reported.

## Established properties

- Restriction-key cardinality.
- Cumulative restriction bounds.
- Reachable-node cardinality integration.
- Cache uniqueness and membership preservation.
- Abstract child-only traversal reachability.
- Integrated abstract cache cardinality bound.

## Limitations

The formal model assumes valid traversal requests.
Concrete recursive Python execution correspondence,
cache-miss accounting, operand processing, hashing,
allocation costs and universal representation growth
remain separate proof obligations.

This result does not establish polynomial-time SAT
or resolve P versus NP.

## Dependencies

- formal/DAG.lean
- formal/SL0011.lean
- lean-toolchain

## Evidence

- lean-verification.txt
- SHA256SUMS
