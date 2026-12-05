# Erdős Problem #688 — Formalized Certificates in Lean 4

[![Verify](https://github.com/ZeroxLeVrai/erdos-688-lean-proof/actions/workflows/verify.yml/badge.svg)](https://github.com/ZeroxLeVrai/erdos-688-lean-proof/actions/workflows/verify.yml)

Formal verification in **Lean 4 + Mathlib** of explicit prime residue covering certificates for **Erdős Problem #688** across $3 \le n \le 100$.

## Summary of Certified Results ($n \le 100$)

* **Unsatisfiable ($p_{\min} = 2$):** $n \in \{4, 6, 10\}$
* **Requires $p = 2$ ($p_{\min} = 2$):** $n \in \{3, 5, 7..42, 45..46, 50..60, 62..66, 68..69\}$
* **First threshold breakthroughs ($p_{\min} = 3$, $\varepsilon_n \ge \frac{\ln 2}{\ln n}$):** $n \in \{43, 44, 47, 48, 49, 61, 67\}$
* **Continuous regime ($p_{\min} = 3$ for all $n$):** $70 \le n \le 100$

All **95 covering theorems** (`cover_3` through `cover_100`) are formally verified in [`Proof.lean`](Proof.lean) using `native_decide`.
