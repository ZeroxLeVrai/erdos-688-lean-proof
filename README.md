[![Verify](https://github.com/ZeroxLeVrai/erdos-688-lean-proof/actions/workflows/verify.yml/badge.svg)](https://github.com/ZeroxLeVrai/erdos-688-lean-proof/actions/workflows/verify.yml)

# Erdős 688: Lean 4 Formalisation

Problem reference: [erdosproblems.com/688](https://www.erdosproblems.com/688)

## Formal results

`Proof.lean` contains 98 Lean 4 theorems:

- Three unsatisfiability theorems, `unsat_4`, `unsat_6` and `unsat_10`, each stating that no function $a : \mathbb{N} \to \mathbb{N}$ covers $\{1, \dots, n\}$ by primes $p \in [2, n]$ for $n \in \{4, 6, 10\}$.
- Ninety-five constructive lower-bound theorems, `cover_3` through `cover_100` (excluding $n \in \{4, 6, 10\}$), each giving a valid covering certificate for $\varepsilon_n \ge \frac{\ln(p_{\min}-1)}{\ln n}$.

The minimal prime $p_{\min}$ is $3$ for $n \in \{43, 44, 47, 48, 49, 61, 67\}$ and $70 \le n \le 100$, and $2$ otherwise.

## Regimes

| Regime | Statement | Status |
|---|---|---|
| `unsat_4`, `unsat_6`, `unsat_10` | No covering exists for $n = 4, 6, 10$ | Formal Lean 4 proof |
| `cover_3` to `cover_100`, $p_{\min} = 2$ | Lower bound $\varepsilon_n \ge 0$ via $p = 2$ | Formal Lean 4 proof |
| `cover_3` to `cover_100`, $p_{\min} = 3$ | Lower bound $\varepsilon_n \ge \frac{\ln 2}{\ln n}$ | Formal Lean 4 proof |
| $n < 70$ outside the peaks | Necessity of $p = 2$ | Empirical CP-SAT observation, not a formal proof |

The CP-SAT solver outcomes for higher thresholds are empirical observations. They are not formal upper-bound proofs.

## Reproducibility

`solve.py` uses OR-Tools CP-SAT and can be run on Google Colab. Its `generate_lean` function writes the Lean header and the certificates into `Proof.lean`.
