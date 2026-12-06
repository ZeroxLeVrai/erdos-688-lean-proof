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

def _solve_raw(n: int, p_min: int, time_limit: float = 3.0) -> dict[int, int] | None:
    primes = [p for p in sieve_primes(n) if p >= p_min]
    if not primes:
        return None
    model = cp_model.CpModel()
    x = {(p, a): model.NewBoolVar("") for p in primes for a in range(p)}
    for p in primes:
        model.Add(sum(x[(p, a)] for a in range(p)) == 1)
    for k in range(1, n + 1):
        model.Add(sum(x[(p, k % p)] for p in primes) >= 1)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 0
    if _record(solver.Solve(model)) in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return {p: next(a for a in range(p) if solver.Value(x[(p, a)])) for p in primes}
    return None

LEAN_HEADER = """import Mathlib
open Nat
open Finset

-- Concrete Bool checkers over residues
def check4 (r2 r3 : ℕ) : Bool :=
  (List.range' 1 4).all fun m => (m % 2 == r2) || (m % 3 == r3)

lemma not_check4 : ∀ r2 < 2, ∀ r3 < 3, check4 r2 r3 = false := by decide

def check6 (r2 r3 r5 : ℕ) : Bool :=
  (List.range' 1 6).all fun m => (m % 2 == r2) || (m % 3 == r3) || (m % 5 == r5)

lemma not_check6 : ∀ r2 < 2, ∀ r3 < 3, ∀ r5 < 5, check6 r2 r3 r5 = false := by decide

def check10 (r2 r3 r5 r7 : ℕ) : Bool :=
  (List.range' 1 10).all fun m =>
    (m % 2 == r2) || (m % 3 == r3) || (m % 5 == r5) || (m % 7 == r7)

lemma not_check10 : ∀ r2 < 2, ∀ r3 < 3, ∀ r5 < 5, ∀ r7 < 7,
    check10 r2 r3 r5 r7 = false := by decide

-- Unsatisfiability theorems
theorem unsat_4 : ¬ ∃ a : ℕ → ℕ,
    ∀ m ∈ Icc 1 4, ∃ p ∈ Icc 2 4, p.Prime ∧ a p % p = m % p := by
  rintro ⟨a, ha⟩
  have h2 : a 2 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h3 : a 3 % 3 < 3 := Nat.mod_lt _ (by decide)
  have hcheck : check4 (a 2 % 2) (a 3 % 3) = true := by
    simp only [check4, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    intro m hm
    have hb : 1 ≤ m ∧ m ≤ 4 := by simp at hm; omega
    obtain ⟨p, hp, hpp, hmod⟩ := ha m (Finset.mem_Icc.mpr hb)
    obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
    interval_cases p <;> first | omega | (norm_num at hpp)
  have hf := not_check4 (a 2 % 2) h2 (a 3 % 3) h3
  rw [hcheck] at hf
  simp at hf

theorem unsat_6 : ¬ ∃ a : ℕ → ℕ,
    ∀ m ∈ Icc 1 6, ∃ p ∈ Icc 2 6, p.Prime ∧ a p % p = m % p := by
  rintro ⟨a, ha⟩
  have h2 : a 2 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h3 : a 3 % 3 < 3 := Nat.mod_lt _ (by decide)
  have h5 : a 5 % 5 < 5 := Nat.mod_lt _ (by decide)
  have hcheck : check6 (a 2 % 2) (a 3 % 3) (a 5 % 5) = true := by
    simp only [check6, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    intro m hm
    have hb : 1 ≤ m ∧ m ≤ 6 := by simp at hm; omega
    obtain ⟨p, hp, hpp, hmod⟩ := ha m (Finset.mem_Icc.mpr hb)
    obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
    interval_cases p <;> first | omega | (norm_num at hpp)
  have hf := not_check6 (a 2 % 2) h2 (a 3 % 3) h3 (a 5 % 5) h5
  rw [hcheck] at hf
  simp at hf

theorem unsat_10 : ¬ ∃ a : ℕ → ℕ,
    ∀ m ∈ Icc 1 10, ∃ p ∈ Icc 2 10, p.Prime ∧ a p % p = m % p := by
  rintro ⟨a, ha⟩
  have h2 : a 2 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h3 : a 3 % 3 < 3 := Nat.mod_lt _ (by decide)
  have h5 : a 5 % 5 < 5 := Nat.mod_lt _ (by decide)
  have h7 : a 7 % 7 < 7 := Nat.mod_lt _ (by decide)
  have hcheck : check10 (a 2 % 2) (a 3 % 3) (a 5 % 5) (a 7 % 7) = true := by
    simp only [check10, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    intro m hm
    have hb : 1 ≤ m ∧ m ≤ 10 := by simp at hm; omega
    obtain ⟨p, hp, hpp, hmod⟩ := ha m (Finset.mem_Icc.mpr hb)
    obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
    interval_cases p <;> first | omega | (norm_num at hpp)
  have hf := not_check10 (a 2 % 2) h2 (a 3 % 3) h3 (a 5 % 5) h5 (a 7 % 7) h7
  rw [hcheck] at hf
  simp at hf

"""


def generate_lean(results: dict[int, tuple[int, dict[int, int]]]) -> str:
    blocks = [LEAN_HEADER]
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

_STATUS = {"v": None}
def _record(code):
    from ortools.sat.python import cp_model
    name = cp_model.CpSolver().StatusName(code)
    if name not in ("OPTIMAL", "FEASIBLE", "INFEASIBLE", "UNKNOWN"):
        raise RuntimeError(f"unexpected CP-SAT status {name}")
    _STATUS["v"] = name
    return code

def solve_covering(n, p_min, time_limit=15.0):
    """Return (status_name, assignment); status in OPTIMAL/FEASIBLE/INFEASIBLE/UNKNOWN."""
    _STATUS["v"] = None
    res = _solve_raw(n, p_min, time_limit=time_limit)
    name = _STATUS["v"] or "INFEASIBLE"
    assert (res is not None) == (name in ("OPTIMAL", "FEASIBLE")), (n, p_min, name)
    return name, res

if __name__ == "__main__":
    results = {}
    for n in range(N_MIN, N_MAX + 1):
        if n in UNSAT_CASES:
            continue
        st3, cfg3 = solve_covering(n, 3, time_limit=15.0) if n >= 43 else ('NOT_ATTEMPTED', None)
        if n >= 43 and not cfg3:
            print(f'n={n}: p_min=3 {st3} (INFEASIBLE = proved by CP-SAT; UNKNOWN = inconclusive, e.g. time limit); falling back to p_min=2')
        if cfg3:
            results[n] = (3, cfg3)
        else:
            cfg2 = _solve_raw(n, 2, time_limit=15.0)
            assert cfg2 is not None, f"Unexpected UNSAT at n={n}"
            results[n] = (2, cfg2)
        p_min = results[n][0]
        eps = math.log(p_min - 1) / math.log(n) if p_min > 2 else 0.0
        print(f"n={n:3d} | p_min={p_min} | eps_n >= {eps:.4f}")

    with open("Proof.lean", "w", encoding="utf-8") as f:
        f.write(generate_lean(results))
    print(f"Generated {len(results)} Lean 4 theorems in Proof.lean.")
