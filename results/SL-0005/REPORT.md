# SL-0005 — Recursive Rewriting Invocation Bound

## Status
Lean-verified under the abstract size-based evaluation model.
Independent verification pending.

## Formal Results
- 11 theorems verified.
- Factorization event bound established.
- Recursive invocation identity established.
- Positive output sizes established for positive inputs.
- Counted evaluation existence established.
- Positivity assumptions proven jointly satisfiable.
- Total bounded evaluation established.

## Established Bounds
F <= (M - W(O))/2
T = 2F + 1
T <= M - W(O) + 1 <= M

## Dependencies
SL-0004 — Recursive Rewriting Termination.

## Verification Environment
Lean 4.37.1.
No Mathlib or external proof libraries.
Standard axioms: propext, Classical.choice, Quot.sound.

## Limitations
The model operates on abstract natural-number sizes.
Positivity assumptions are explicit.
The satisfiability witness uses a terminal-only selector.
Concrete expression and Python implementation correspondence
remain unverified.
Fixed fallback wrapper invocations are excluded.
Polynomial complexity in distinct DAG nodes remains unproven.
P versus NP remains unresolved.

## Reproduction
lean -o formal/SL0004.olean formal/SL0004.lean
LEAN_PATH=formal lean formal/SL0005.lean
