# SL-0001 — Formal Verification Report

## Result

Single-variable and repeated existential elimination
have been formally verified using Lean 4.37.1.

## Evidence

- SL0001: accepted, no axiomatic dependencies.
- SL0001_repeated: accepted, no axiomatic dependencies.
- Smoke test: accepted, no axiomatic dependencies.
- SHA-256 integrity checks: 3/3 passed.
- External mathematical libraries: none.

## Reproduction

From the repository root:

    lean formal/SmokeTest.lean
    lean formal/SL0001.lean
    shasum -a 256 -c results/SL-0001/SHA256SUMS.txt

## Remaining Obligations

- Independent external review.
- Correspondence with the Python implementation.
- Polynomial representation bounds.
- Polynomial computational bounds.

The formalized identity establishes existential
elimination correctness for arbitrary finite Boolean
assignments. It does not establish P = NP.

## Artifacts

- lean-toolchain
- formal/SmokeTest.lean
- formal/SL0001.lean
- results/SL-0001/SHA256SUMS.txt
- results/SL-0001/lean-verification.txt
