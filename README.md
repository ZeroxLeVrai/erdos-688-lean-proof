[![Verify](https://github.com/ZeroxLeVrai/erdos-688-lean-proof/actions/workflows/verify.yml/badge.svg)](https://github.com/ZeroxLeVrai/erdos-688-lean-proof/actions/workflows/verify.yml)
# Erdos‑688 Lean Proof

This repository contains a Lean 4 formalisation of the Erdos problem 688.

https://www.erdosproblems.com/688

**Formal result:** Proof.lean proves 98 theorems:
- Unsatisfiability theorems `unsat_4`, `unsat_6`, `unsat_10`.
- Constructive lower‑bound theorems `cover_3 … cover_100`.

*Note:* The necessity of `p = 2` for `n < 70` outside the listed peaks is an empirical CP‑SAT observation, not a formal proof.

## Regimes

| Regime | Description |
|--------|-------------|
| `unsat_4`  | Unsatisfiability for `n = 4` |
| `unsat_6`  | Unsatisfiability for `n = 6` |
| `unsat_10` | Unsatisfiability for `n = 10` |
| `cover_3 … cover_100` | Constructive lower bounds $\varepsilon_n \ge \frac{\ln(p_{\min}-1)}{\ln n}$ |


## Reproducibility

The accompanying `solve.py` uses OR‑Tools CP‑SAT and can be run on Google Colab.
