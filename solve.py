"""
SAT solver & Lean 4 theorem generator for Erdos Problem #688.
Originally executed on Google Colab using Google OR-Tools (CP-SAT).
"""
import math
from ortools.sat.python import cp_model

N_MIN = 3
N_MAX = 100
UNSAT_CASES = {4, 6, 10}

def sieve_primes(n: int) -> list[int]:
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, int(p**0.5) + 1))]

def solve_covering(n: int, p_min: int, time_limit: float = 3.0) -> dict[int, int] | None:
    primes = [p for p in sieve_primes(n) if p >= p_min]
    if not primes:
        return None
    model = cp_model.CpModel()
    x = {(p, a): model.NewBoolVar("") for p in primes for a in range(p)}
    for p in primes:
        model.Add(sum(x[(p, a)] for a in range(p)) == 1)
    if p_min >= 3:
        model.Add(x[(primes[0], 0)] == 1)  # Symmetry breaking
    for k in range(1, n + 1):
        model.Add(sum(x[(p, k % p)] for p in primes) >= 1)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 0
    if solver.Solve(model) in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return {p: next(a for a in range(p) if solver.Value(x[(p, a)])) for p in primes}
    return None

def generate_lean(results: dict[int, tuple[int, dict[int, int]]]) -> str:
    blocks = ["import Mathlib\nopen Nat\n"]
    for n, (p_min, cfg) in results.items():
        expr = "0"
        for p, a in sorted(cfg.items(), reverse=True):
            expr = f"if p = {p} then {a} else {expr}"
        blocks.append(
            f"def a_{n} : ℕ → ℕ | p => {expr}\n"
            f"theorem cover_{n} : ∀ m ∈ Finset.Icc 1 {n}, ∃ p ∈ Finset.Icc {p_min} {n}, "
            f"p.Prime ∧ a_{n} p % p = m % p := by\n  native_decide\n"
        )
    return "\n".join(blocks)

if __name__ == "__main__":
    results = {}
    for n in range(N_MIN, N_MAX + 1):
        if n in UNSAT_CASES:
            continue
        cfg3 = solve_covering(n, 3, time_limit=2.5) if n >= 43 else None
        if cfg3:
            results[n] = (3, cfg3)
        else:
            cfg2 = solve_covering(n, 2, time_limit=2.5)
            assert cfg2 is not None, f"Unexpected UNSAT at n={n}"
            results[n] = (2, cfg2)
        p_min = results[n][0]
        eps = math.log(p_min - 1) / math.log(n) if p_min > 2 else 0.0
        print(f"n={n:3d} | p_min={p_min} | eps_n >= {eps:.4f}")

    with open("Proof.lean", "w", encoding="utf-8") as f:
        f.write(generate_lean(results))
    print(f"Generated {len(results)} Lean 4 theorems in Proof.lean.")
