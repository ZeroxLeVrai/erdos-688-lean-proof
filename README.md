# Erdős Problem #688 — Lean 4 + Mathlib Certificates

[![Verify](https://github.com/ZeroxLeVrai/erdos-688-lean-proof/actions/workflows/verify.yml/badge.svg)](https://github.com/ZeroxLeVrai/erdos-688-lean-proof/actions/workflows/verify.yml)

Formal verification in **Lean 4 + Mathlib** of **95 prime residue covering certificates** ($3 \le n \le 100$) for [Erdős Problem #688](https://www.erdosproblems.com/688).

## Problem Statement

For a given integer $n$, let $\varepsilon_n$ be the largest exponent such that one can choose a congruence class $a_p \pmod p$ for every prime $p \in (n^{\varepsilon_n}, n]$ covering every integer $m \in [1, n]$. While the asymptotic behavior as $n \to \infty$ remains open, this repository provides a **formally verified finite map** of lower bounds for $3 \le n \le 100$.

## Certified Results ($3 \le n \le 100$)

| Regime | Values of $n$ | Minimum Prime $p_{\min}$ | Lower Bound |
| :--- | :--- | :---: | :--- |
| **Unsatisfiable** | $\{4, 6, 10\}$ | None | No covering exists even with $p \ge 2$ |
| **Requires $p = 2$** | $3, 5, 7..42, 45..46, 50..60, 62..66, 68..69$ | $2$ | $\varepsilon_n < \frac{\ln 2}{\ln n}$ |
| **Sporadic breakthroughs** | $\{43, 44, 47, 48, 49, 61, 67\}$ | $3$ | $\varepsilon_n \ge \frac{\ln 2}{\ln n}$ |
| **Continuous regime** | $70 \le n \le 100$ | $3$ | $\varepsilon_n \ge \frac{\ln 2}{\ln n}$ |

All 95 theorems (`cover_3` through `cover_100`) are verified without additional axioms in [`Proof.lean`](Proof.lean) using `native_decide`.

## Reproducibility & Scaling

The certificates were discovered using **Google OR-Tools (CP-SAT)** via [`solve.py`](solve.py) (originally executed on **Google Colab**, compatible with any local Python 3 environment):

```bash
pip install ortools
python solve.py
```

To extend the search beyond $n = 100$ or test higher prime thresholds ($p_{\min} \ge 5$), adjust `N_MAX` and `p_min` in `solve.py`.
