import Mathlib
open Nat
def a : ℕ → ℕ | p => if p = 3 then 0 else if p = 5 then 0 else if p = 7 then 1 else if p = 11 then 4 else if p = 13 then 2 else if p = 17 then 14 else if p = 19 then 13 else if p = 23 then 11 else if p = 29 then 23 else if p = 31 then 7 else if p = 37 then 19 else if p = 41 then 16 else if p = 43 then 17 else 0
example : ∀ m ∈ Finset.Icc 1 43, ∃ p ∈ Finset.Icc 3 43, p.Prime ∧ a p % p = m % p := by
  native_decide
