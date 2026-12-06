# Erdős Problem #688 — Lean 4 covering certificates

[![Verify](https://github.com/ZeroxLeVrai/erdos-688-lean-proof/actions/workflows/verify.yml/badge.svg)](https://github.com/ZeroxLeVrai/erdos-688-lean-proof/actions/workflows/verify.yml)

Problem statement: [erdosproblems.com](https://www.erdosproblems.com/688).

## What is verified

`Proof.lean` contains 98 theorems, compiled by CI against Mathlib `v4.28.0` (Lean `leanprover/lean4:v4.28.0`):
3 `unsat_*` theorems (n ∈ {4, 6, 10}) and 95 `cover_*` theorems.
The Lean statements are covering statements only; reading them as `ε_n ≥ ln(p_min−1)/ln n` is interpretation, not formalised.

| p_min | count | n |
|---|---|---|
| 2 | 53 | 3, 5, 7–9, 11–42, 45–46, 50–60, 64–66 |
| 3 | 42 | 43–44, 47–49, 61–63, 67–100 |

## Empirical CP-SAT note (not a proof)

- For the 16 values with `p_min=2` and n ≥ 43 (45–46, 50–60, 64–66), CP-SAT found **no `p_min=3` solution within 15 s**.
  Earlier runs did not record INFEASIBLE vs UNKNOWN; `solve.py` now logs it (INFEASIBLE = proved by CP-SAT, UNKNOWN = inconclusive).
  This is **not a formal upper-bound proof**.
- For the 37 values with `p_min=2` and n ≤ 42, no `p_min=3` search was attempted.
- The cases n ∈ {4, 6, 10} are excluded: they are the `unsat_*` cases, settled by `decide`.

## Trust note

`cover_*` proofs use `native_decide` (adds `Lean.ofReduceBool`, `Lean.trustCompiler`). CI audits every theorem with `#print axioms`:
`unsat_*` may use only `propext`, `Classical.choice`, `Quot.sound`; `cover_*` may additionally use the two above.

## Repository Structure

```
Proof.lean          # 98 Lean 4 theorems (unsat_* via decide, cover_* via native_decide)
solve.py            # CP-SAT search + Lean generator (LEAN_HEADER / generate_lean)
lakefile.toml       # Lake project, Mathlib pinned to v4.28.0
.github/workflows/verify.yml   # compile + axiom audit
LICENSE             # MIT
```

## Local check

```
lake exe cache get && lake env lean Proof.lean
```

Run `solve.py` in a scratch directory: it regenerates `Proof.lean`.
