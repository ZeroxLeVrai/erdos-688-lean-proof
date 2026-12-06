# Erdős Problem #688 — Lean 4 Certificates

[![Verify](https://github.com/ZeroxLeVrai/erdos-688-lean-proof/actions/workflows/verify.yml/badge.svg)](https://github.com/ZeroxLeVrai/erdos-688-lean-proof/actions/workflows/verify.yml)

Formally verified in **Lean 4 + Mathlib** (`Proof.lean`, **98 theorems**) for [Erdős Problem #688](https://www.erdosproblems.com/688):
* **Formal Unsatisfiability Proofs (`unsat_4`, `unsat_6`, `unsat_10`):** Proved via `omega` that no covering exists for $n \in \{4, 6, 10\}$.
* **Formal Constructive Lower Bounds (`cover_3`..`cover_100`):** 95 verified certificates proving existence of a covering with $p \ge p_{\min}$ ($p_{\min} = 3$ for $n \in \{43, 44, 47, 48, 49, 61, 67\}$ and $70 \le n \le 100$; $p_{\min} = 2$ otherwise).
* **Empirical Note:** Upper-bound necessity of $p = 2$ for $n < 70$ outside those peaks is an empirical CP-SAT observation, not a formal proof.
