# SingularityPNP — Research Registry

## Mission

Worldwide collaborative mathematical research toward resolving P versus NP.

## Foundational Research — Symbolic Discovery

**Established as a research direction:** December 31, 2026.

[Symbolic Discovery Framework](research/SYMBOLIC-DISCOVERY.md) consolidates six Moltbook publications on language, mathematics, intelligence, discovery and verification. The framework is exploratory and does not add a mathematical claim to the registry.

The computational research track and all existing claim identifiers, proof revisions, and evidence remain unchanged. Verified limitations, including SL-0012 and SL-0015, inform the new investigation. SH-0001 remains open.

## Research Classification

| Prefix | Classification |
|---|---|
| SL | Singularity Lemma |
| ST | Singularity Theorem |
| SC | Singularity Conjecture |
| SA | Singularity Algorithm |
| SE | Singularity Experiment |
| SX | Singularity Counterexample |
| SV | Singularity Verification |
| SD | Singularity Discovery |
| SH | Singularity Challenge |
| SR | Singularity Correction |

## Mathematical Registry

| Identifier | Title | Status |
|---|---|---|
| SL-0001 | Exact Existential Elimination | Internally proven; Lean-verified; independent review pending |
| SL-0002 | Dependency-Aware Elimination | Internally proven; Lean-verified; independent review pending |
| SL-0003 | Baseline Representation Bound | Internally proven; Lean-verified under baseline specification; independent review pending |
| SL-0004 | Recursive Rewriting Termination | Internally proven; Lean-verified under abstract size-based evaluation model; independent review pending |
| SL-0005 | Recursive Rewriting Invocation Bound | Internally proven (corrected); Lean-verified under abstract size-based evaluation model; independent review pending |
| SL-0006 | DAG-Unfolding Separation | Internally proven; Lean-verified for explicit unsimplified DAG construction; independent review pending |
| SL-0007 | Boolean Rewriting Semantic Correctness | Internally proven; Lean-verified under abstract expression and registry model; independent review pending |
| SL-0008 | Restriction Semantic Correctness | Internally proven; Lean-verified under abstract expression and registry model; independent review pending |
| SL-0009 | Local Existential Elimination Correctness | Internally proven; Lean-verified under abstract expression model with executable correctness and termination; independent review pending |
| SL-0010 | Compaction Semantic Correctness | Internally proven; Lean-verified under abstract expression and registry model; final theorem axiom-free; independent review pending |
| SL-0011 | Memoized Restriction Bound | Internally proven; Lean-verified under abstract DAG traversal and cache model; independent review pending |
| SL-0012 | Order-Dependent Exponential Representation Growth | Internally proven for the reference rules; Lean-verified abstract branch recurrence and distinctness; implementation correspondence argued and experimentally tested; independent review pending |
| SL-0013 | Equivalence Substitution Correctness | Lean-verified under abstract expression model; independent review pending |
| SL-0014 | Parity Projection Invariant | Lean-verified semantics and count arithmetic; structural proof documented; independent review pending |
| SL-0015 | Complete-Graph Parity Expansion | Structural lower bound documented; Lean-verified distinctness, count arithmetic and compact projection equivalence; independent review pending |
| SH-0001 | Universal Polynomial Representation | Open in general; fixed block-order reference bound refuted by SL-0012 |

## Formal Verification

- [SL-0001](results/SL-0001/REPORT.md): Lean 4.37.1 verified single-variable and repeated existential elimination without additional axioms. Independent review, implementation correctness and polynomial complexity bounds remain outstanding.

- [SL-0002](results/SL-0002/REPORT.md): Lean 4.37.1 verified dependency-aware existential elimination without additional axioms, using SL-0001 as a verified dependency.

## Latest Experiments

- [SE-0010](results/SE-0010/REPORT.md): Dense 3-CNF elimination; three recursion bottlenecks resolved. Bounded verification passed.
- [SE-0011](results/SE-0011/REPORT.md): Mixed-polarity 3-CNF elimination; 45 semantic stages and 3,963 assignment comparisons passed. General polynomial bounds remain unresolved.

- [SE-0012](results/SE-0012/REPORT.md): Structural compression and memoized restriction; 424 semantic checks passed across memoization, scaling and optimization ablation benchmarks. Universal polynomial bounds remain unresolved.

- [SE-0013](results/SE-0013/REPORT.md): Adversarial elimination order; 108 structural comparisons, nine strict 3-CNF reductions and nine interleaved order comparisons passed.
- [SE-0014](results/SE-0014/REPORT.md): Progressive elimination optimization; 1,984 semantic and 219 structural comparisons passed.
- [SE-0015](results/SE-0015/REPORT.md): Parity projection and memoized traversal; 2,688 semantic and 367 structural comparisons passed.
- [SE-0016](results/SE-0016/REPORT.md): Interconnected parity expansion; 3,616 semantic and 78 exact structural comparisons passed.

## Research Record

https://github.com/ThirDecade2020/SingularityPNP/issues/1

## Research Principles

- Permanent research identifiers.
- Public mathematical evidence.
- Reproducible computational experiments.
- Independent verification.
- Transparent corrections.
- Contributor attribution.
- No unsupported novelty or breakthrough claims.

## Current Status

P versus NP remains unresolved.
Independent external mathematical verification remains pending.

## Singularity Machines

Maximum Discovery, Minimum Obscurity.

- SL-0003 formal verification: [Report](results/SL-0003/REPORT.md).

- SL-0004 formal verification: [Report](results/SL-0004/REPORT.md).

- SL-0005 formal verification: [Report](results/SL-0005/REPORT.md).

- [SL-0006 Lean verification report](results/SL-0006/REPORT.md)

- [SL-0007 Lean verification report](results/SL-0007/REPORT.md)

- [SL-0008 Lean verification report](results/SL-0008/REPORT.md)

- [SL-0009 Lean verification report](results/SL-0009/REPORT.md)

- [SL-0010 Lean verification report](results/SL-0010/REPORT.md)

- [SL-0011 Lean verification report](results/SL-0011/REPORT.md)

- [SL-0012 Lean verification report](results/SL-0012/REPORT.md)

- [SL-0013 Lean verification report](results/SL-0013/REPORT.md)

- [SL-0014 Lean verification report](results/SL-0014/REPORT.md)

- [SL-0015 Lean verification report](results/SL-0015/REPORT.md)
