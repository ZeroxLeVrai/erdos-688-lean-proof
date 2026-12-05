import Mathlib
open Nat

def a_3 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else 0
theorem cover_3 : ∀ m ∈ Finset.Icc 1 3, ∃ p ∈ Finset.Icc 2 3, p.Prime ∧ a_3 p % p = m % p := by
  native_decide

def a_5 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 2 else 0
theorem cover_5 : ∀ m ∈ Finset.Icc 1 5, ∃ p ∈ Finset.Icc 2 5, p.Prime ∧ a_5 p % p = m % p := by
  native_decide

def a_7 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 2 else 0
theorem cover_7 : ∀ m ∈ Finset.Icc 1 7, ∃ p ∈ Finset.Icc 2 7, p.Prime ∧ a_7 p % p = m % p := by
  native_decide

def a_8 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 1 else if p = 7 then 4 else 0
theorem cover_8 : ∀ m ∈ Finset.Icc 1 8, ∃ p ∈ Finset.Icc 2 8, p.Prime ∧ a_8 p % p = m % p := by
  native_decide

def a_9 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 1 else if p = 7 then 4 else 0
theorem cover_9 : ∀ m ∈ Finset.Icc 1 9, ∃ p ∈ Finset.Icc 2 9, p.Prime ∧ a_9 p % p = m % p := by
  native_decide

def a_11 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 0 else if p = 7 then 4 else if p = 11 then 6 else 0
theorem cover_11 : ∀ m ∈ Finset.Icc 1 11, ∃ p ∈ Finset.Icc 2 11, p.Prime ∧ a_11 p % p = m % p := by
  native_decide

def a_12 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 2 else if p = 7 then 1 else if p = 11 then 6 else 0
theorem cover_12 : ∀ m ∈ Finset.Icc 1 12, ∃ p ∈ Finset.Icc 2 12, p.Prime ∧ a_12 p % p = m % p := by
  native_decide

def a_13 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 2 else if p = 7 then 6 else if p = 11 then 8 else if p = 13 then 5 else 0
theorem cover_13 : ∀ m ∈ Finset.Icc 1 13, ∃ p ∈ Finset.Icc 2 13, p.Prime ∧ a_13 p % p = m % p := by
  native_decide

def a_14 : ℕ → ℕ | p => if p = 2 then 0 else if p = 3 then 1 else if p = 5 then 0 else if p = 7 then 4 else if p = 11 then 9 else if p = 13 then 3 else 0
theorem cover_14 : ∀ m ∈ Finset.Icc 1 14, ∃ p ∈ Finset.Icc 2 14, p.Prime ∧ a_14 p % p = m % p := by
  native_decide

def a_15 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 2 else if p = 7 then 4 else if p = 11 then 10 else if p = 13 then 6 else 0
theorem cover_15 : ∀ m ∈ Finset.Icc 1 15, ∃ p ∈ Finset.Icc 2 15, p.Prime ∧ a_15 p % p = m % p := by
  native_decide

def a_16 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 2 else if p = 7 then 6 else if p = 11 then 8 else if p = 13 then 1 else 0
theorem cover_16 : ∀ m ∈ Finset.Icc 1 16, ∃ p ∈ Finset.Icc 2 16, p.Prime ∧ a_16 p % p = m % p := by
  native_decide

def a_17 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 2 else if p = 7 then 1 else if p = 11 then 6 else if p = 13 then 1 else if p = 17 then 0 else 0
theorem cover_17 : ∀ m ∈ Finset.Icc 1 17, ∃ p ∈ Finset.Icc 2 17, p.Prime ∧ a_17 p % p = m % p := by
  native_decide

def a_18 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 1 else if p = 7 then 4 else if p = 11 then 1 else if p = 13 then 2 else if p = 17 then 10 else 0
theorem cover_18 : ∀ m ∈ Finset.Icc 1 18, ∃ p ∈ Finset.Icc 2 18, p.Prime ∧ a_18 p % p = m % p := by
  native_decide

def a_19 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 4 else if p = 7 then 5 else if p = 11 then 2 else if p = 13 then 3 else if p = 17 then 8 else if p = 19 then 10 else 0
theorem cover_19 : ∀ m ∈ Finset.Icc 1 19, ∃ p ∈ Finset.Icc 2 19, p.Prime ∧ a_19 p % p = m % p := by
  native_decide

def a_20 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 0 else if p = 7 then 1 else if p = 11 then 5 else if p = 13 then 2 else if p = 17 then 14 else if p = 19 then 4 else 0
theorem cover_20 : ∀ m ∈ Finset.Icc 1 20, ∃ p ∈ Finset.Icc 2 20, p.Prime ∧ a_20 p % p = m % p := by
  native_decide

def a_21 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 3 else if p = 7 then 3 else if p = 11 then 1 else if p = 13 then 6 else if p = 17 then 16 else if p = 19 then 4 else 0
theorem cover_21 : ∀ m ∈ Finset.Icc 1 21, ∃ p ∈ Finset.Icc 2 21, p.Prime ∧ a_21 p % p = m % p := by
  native_decide

def a_22 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 0 else if p = 7 then 2 else if p = 11 then 8 else if p = 13 then 1 else if p = 17 then 5 else if p = 19 then 4 else 0
theorem cover_22 : ∀ m ∈ Finset.Icc 1 22, ∃ p ∈ Finset.Icc 2 22, p.Prime ∧ a_22 p % p = m % p := by
  native_decide

def a_23 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 4 else if p = 7 then 1 else if p = 11 then 10 else if p = 13 then 3 else if p = 17 then 2 else if p = 19 then 1 else if p = 23 then 11 else 0
theorem cover_23 : ∀ m ∈ Finset.Icc 1 23, ∃ p ∈ Finset.Icc 2 23, p.Prime ∧ a_23 p % p = m % p := by
  native_decide

def a_24 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 3 else if p = 7 then 2 else if p = 11 then 2 else if p = 13 then 12 else if p = 17 then 6 else if p = 19 then 14 else if p = 23 then 20 else 0
theorem cover_24 : ∀ m ∈ Finset.Icc 1 24, ∃ p ∈ Finset.Icc 2 24, p.Prime ∧ a_24 p % p = m % p := by
  native_decide

def a_25 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 2 else if p = 7 then 2 else if p = 11 then 10 else if p = 13 then 7 else if p = 17 then 4 else if p = 19 then 14 else if p = 23 then 8 else 0
theorem cover_25 : ∀ m ∈ Finset.Icc 1 25, ∃ p ∈ Finset.Icc 2 25, p.Prime ∧ a_25 p % p = m % p := by
  native_decide

def a_26 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 3 else if p = 7 then 6 else if p = 11 then 2 else if p = 13 then 0 else if p = 17 then 12 else if p = 19 then 14 else if p = 23 then 10 else 0
theorem cover_26 : ∀ m ∈ Finset.Icc 1 26, ∃ p ∈ Finset.Icc 2 26, p.Prime ∧ a_26 p % p = m % p := by
  native_decide

def a_27 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 4 else if p = 7 then 1 else if p = 11 then 10 else if p = 13 then 3 else if p = 17 then 9 else if p = 19 then 1 else if p = 23 then 2 else 0
theorem cover_27 : ∀ m ∈ Finset.Icc 1 27, ∃ p ∈ Finset.Icc 2 27, p.Prime ∧ a_27 p % p = m % p := by
  native_decide

def a_28 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 3 else if p = 7 then 6 else if p = 11 then 2 else if p = 13 then 0 else if p = 17 then 12 else if p = 19 then 14 else if p = 23 then 10 else 0
theorem cover_28 : ∀ m ∈ Finset.Icc 1 28, ∃ p ∈ Finset.Icc 2 28, p.Prime ∧ a_28 p % p = m % p := by
  native_decide

def a_29 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 3 else if p = 7 then 3 else if p = 11 then 4 else if p = 13 then 2 else if p = 17 then 6 else if p = 19 then 1 else if p = 23 then 14 else if p = 29 then 12 else 0
theorem cover_29 : ∀ m ∈ Finset.Icc 1 29, ∃ p ∈ Finset.Icc 2 29, p.Prime ∧ a_29 p % p = m % p := by
  native_decide

def a_30 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 2 else if p = 7 then 4 else if p = 11 then 6 else if p = 13 then 4 else if p = 17 then 7 else if p = 19 then 16 else if p = 23 then 10 else if p = 29 then 22 else 0
theorem cover_30 : ∀ m ∈ Finset.Icc 1 30, ∃ p ∈ Finset.Icc 2 30, p.Prime ∧ a_30 p % p = m % p := by
  native_decide

def a_31 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 0 else if p = 7 then 2 else if p = 11 then 6 else if p = 13 then 4 else if p = 17 then 8 else if p = 19 then 12 else if p = 23 then 3 else if p = 29 then 22 else if p = 31 then 14 else 0
theorem cover_31 : ∀ m ∈ Finset.Icc 1 31, ∃ p ∈ Finset.Icc 2 31, p.Prime ∧ a_31 p % p = m % p := by
  native_decide

def a_32 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 2 else if p = 7 then 5 else if p = 11 then 8 else if p = 13 then 1 else if p = 17 then 16 else if p = 19 then 9 else if p = 23 then 4 else if p = 29 then 10 else if p = 31 then 20 else 0
theorem cover_32 : ∀ m ∈ Finset.Icc 1 32, ∃ p ∈ Finset.Icc 2 32, p.Prime ∧ a_32 p % p = m % p := by
  native_decide

def a_33 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 4 else if p = 7 then 1 else if p = 11 then 4 else if p = 13 then 7 else if p = 17 then 16 else if p = 19 then 9 else if p = 23 then 2 else if p = 29 then 3 else if p = 31 then 10 else 0
theorem cover_33 : ∀ m ∈ Finset.Icc 1 33, ∃ p ∈ Finset.Icc 2 33, p.Prime ∧ a_33 p % p = m % p := by
  native_decide

def a_34 : ℕ → ℕ | p => if p = 2 then 0 else if p = 3 then 1 else if p = 5 then 4 else if p = 7 then 5 else if p = 11 then 0 else if p = 13 then 1 else if p = 17 then 0 else if p = 19 then 15 else if p = 23 then 21 else if p = 29 then 23 else if p = 31 then 3 else 0
theorem cover_34 : ∀ m ∈ Finset.Icc 1 34, ∃ p ∈ Finset.Icc 2 34, p.Prime ∧ a_34 p % p = m % p := by
  native_decide

def a_35 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 3 else if p = 7 then 2 else if p = 11 then 6 else if p = 13 then 11 else if p = 17 then 12 else if p = 19 then 13 else if p = 23 then 3 else if p = 29 then 20 else if p = 31 then 14 else 0
theorem cover_35 : ∀ m ∈ Finset.Icc 1 35, ∃ p ∈ Finset.Icc 2 35, p.Prime ∧ a_35 p % p = m % p := by
  native_decide

def a_36 : ℕ → ℕ | p => if p = 2 then 0 else if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 5 else if p = 11 then 1 else if p = 13 then 3 else if p = 17 then 10 else if p = 19 then 17 else if p = 23 then 12 else if p = 29 then 15 else if p = 31 then 9 else 0
theorem cover_36 : ∀ m ∈ Finset.Icc 1 36, ∃ p ∈ Finset.Icc 2 36, p.Prime ∧ a_36 p % p = m % p := by
  native_decide

def a_37 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 0 else if p = 7 then 5 else if p = 11 then 0 else if p = 13 then 2 else if p = 17 then 16 else if p = 19 then 14 else if p = 23 then 9 else if p = 29 then 8 else if p = 31 then 3 else if p = 37 then 4 else 0
theorem cover_37 : ∀ m ∈ Finset.Icc 1 37, ∃ p ∈ Finset.Icc 2 37, p.Prime ∧ a_37 p % p = m % p := by
  native_decide

def a_38 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 4 else if p = 7 then 6 else if p = 11 then 0 else if p = 13 then 2 else if p = 17 then 10 else if p = 19 then 16 else if p = 23 then 18 else if p = 29 then 12 else if p = 31 then 30 else if p = 37 then 36 else 0
theorem cover_38 : ∀ m ∈ Finset.Icc 1 38, ∃ p ∈ Finset.Icc 2 38, p.Prime ∧ a_38 p % p = m % p := by
  native_decide

def a_39 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 2 else if p = 7 then 0 else if p = 11 then 1 else if p = 13 then 10 else if p = 17 then 16 else if p = 19 then 11 else if p = 23 then 1 else if p = 29 then 4 else if p = 31 then 18 else if p = 37 then 6 else 0
theorem cover_39 : ∀ m ∈ Finset.Icc 1 39, ∃ p ∈ Finset.Icc 2 39, p.Prime ∧ a_39 p % p = m % p := by
  native_decide

def a_40 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 3 else if p = 7 then 2 else if p = 11 then 3 else if p = 13 then 6 else if p = 17 then 7 else if p = 19 then 12 else if p = 23 then 9 else if p = 29 then 26 else if p = 31 then 7 else if p = 37 then 20 else 0
theorem cover_40 : ∀ m ∈ Finset.Icc 1 40, ∃ p ∈ Finset.Icc 2 40, p.Prime ∧ a_40 p % p = m % p := by
  native_decide

def a_41 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 4 else if p = 7 then 0 else if p = 11 then 7 else if p = 13 then 4 else if p = 17 then 16 else if p = 19 then 3 else if p = 23 then 6 else if p = 29 then 12 else if p = 31 then 10 else if p = 37 then 36 else if p = 41 then 10 else 0
theorem cover_41 : ∀ m ∈ Finset.Icc 1 41, ∃ p ∈ Finset.Icc 2 41, p.Prime ∧ a_41 p % p = m % p := by
  native_decide

def a_42 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 4 else if p = 7 then 2 else if p = 11 then 0 else if p = 13 then 2 else if p = 17 then 6 else if p = 19 then 10 else if p = 23 then 20 else if p = 29 then 8 else if p = 31 then 26 else if p = 37 then 1 else if p = 41 then 32 else 0
theorem cover_42 : ∀ m ∈ Finset.Icc 1 42, ∃ p ∈ Finset.Icc 2 42, p.Prime ∧ a_42 p % p = m % p := by
  native_decide

def a_43 : ℕ → ℕ | p => if p = 3 then 0 else if p = 5 then 0 else if p = 7 then 1 else if p = 11 then 4 else if p = 13 then 2 else if p = 17 then 14 else if p = 19 then 13 else if p = 23 then 11 else if p = 29 then 23 else if p = 31 then 7 else if p = 37 then 19 else if p = 41 then 16 else if p = 43 then 17 else 0
theorem cover_43 : ∀ m ∈ Finset.Icc 1 43, ∃ p ∈ Finset.Icc 3 43, p.Prime ∧ a_43 p % p = m % p := by
  native_decide

def a_44 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 2 else if p = 11 then 5 else if p = 13 then 3 else if p = 17 then 15 else if p = 19 then 14 else if p = 23 then 12 else if p = 29 then 24 else if p = 31 then 8 else if p = 37 then 17 else if p = 41 then 20 else if p = 43 then 18 else 0
theorem cover_44 : ∀ m ∈ Finset.Icc 1 44, ∃ p ∈ Finset.Icc 3 44, p.Prime ∧ a_44 p % p = m % p := by
  native_decide

def a_45 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 2 else if p = 7 then 6 else if p = 11 then 8 else if p = 13 then 2 else if p = 17 then 4 else if p = 19 then 2 else if p = 23 then 3 else if p = 29 then 16 else if p = 31 then 13 else if p = 37 then 10 else if p = 41 then 4 else if p = 43 then 14 else 0
theorem cover_45 : ∀ m ∈ Finset.Icc 1 45, ∃ p ∈ Finset.Icc 2 45, p.Prime ∧ a_45 p % p = m % p := by
  native_decide

def a_46 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 4 else if p = 7 then 5 else if p = 11 then 10 else if p = 13 then 1 else if p = 17 then 3 else if p = 19 then 8 else if p = 23 then 15 else if p = 29 then 2 else if p = 31 then 22 else if p = 37 then 28 else if p = 41 then 16 else if p = 43 then 32 else 0
theorem cover_46 : ∀ m ∈ Finset.Icc 1 46, ∃ p ∈ Finset.Icc 2 46, p.Prime ∧ a_46 p % p = m % p := by
  native_decide

def a_47 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 2 else if p = 7 then 4 else if p = 11 then 10 else if p = 13 then 6 else if p = 17 then 16 else if p = 19 then 15 else if p = 23 then 13 else if p = 29 then 1 else if p = 31 then 9 else if p = 37 then 31 else if p = 41 then 3 else if p = 43 then 28 else if p = 47 then 24 else 0
theorem cover_47 : ∀ m ∈ Finset.Icc 1 47, ∃ p ∈ Finset.Icc 3 47, p.Prime ∧ a_47 p % p = m % p := by
  native_decide

def a_48 : ℕ → ℕ | p => if p = 3 then 0 else if p = 5 then 3 else if p = 7 then 5 else if p = 11 then 0 else if p = 13 then 7 else if p = 17 then 0 else if p = 19 then 10 else if p = 23 then 14 else if p = 29 then 2 else if p = 31 then 1 else if p = 37 then 4 else if p = 41 then 25 else if p = 43 then 35 else if p = 47 then 16 else 0
theorem cover_48 : ∀ m ∈ Finset.Icc 1 48, ∃ p ∈ Finset.Icc 3 48, p.Prime ∧ a_48 p % p = m % p := by
  native_decide

def a_49 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 2 else if p = 11 then 5 else if p = 13 then 3 else if p = 17 then 15 else if p = 19 then 14 else if p = 23 then 12 else if p = 29 then 18 else if p = 31 then 17 else if p = 37 then 8 else if p = 41 then 39 else if p = 43 then 20 else if p = 47 then 24 else 0
theorem cover_49 : ∀ m ∈ Finset.Icc 1 49, ∃ p ∈ Finset.Icc 3 49, p.Prime ∧ a_49 p % p = m % p := by
  native_decide

def a_50 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 0 else if p = 7 then 1 else if p = 11 then 1 else if p = 13 then 3 else if p = 17 then 4 else if p = 19 then 2 else if p = 23 then 14 else if p = 29 then 3 else if p = 31 then 26 else if p = 37 then 7 else if p = 41 then 33 else if p = 43 then 28 else if p = 47 then 46 else 0
theorem cover_50 : ∀ m ∈ Finset.Icc 1 50, ∃ p ∈ Finset.Icc 2 50, p.Prime ∧ a_50 p % p = m % p := by
  native_decide

def a_51 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 4 else if p = 7 then 1 else if p = 11 then 6 else if p = 13 then 12 else if p = 17 then 1 else if p = 19 then 2 else if p = 23 then 16 else if p = 29 then 1 else if p = 31 then 11 else if p = 37 then 9 else if p = 41 then 7 else if p = 43 then 10 else if p = 47 then 7 else 0
theorem cover_51 : ∀ m ∈ Finset.Icc 1 51, ∃ p ∈ Finset.Icc 2 51, p.Prime ∧ a_51 p % p = m % p := by
  native_decide

def a_52 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 4 else if p = 7 then 1 else if p = 11 then 5 else if p = 13 then 10 else if p = 17 then 4 else if p = 19 then 2 else if p = 23 then 14 else if p = 29 then 28 else if p = 31 then 1 else if p = 37 then 26 else if p = 41 then 5 else if p = 43 then 20 else if p = 47 then 5 else 0
theorem cover_52 : ∀ m ∈ Finset.Icc 1 52, ∃ p ∈ Finset.Icc 2 52, p.Prime ∧ a_52 p % p = m % p := by
  native_decide

def a_53 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 0 else if p = 7 then 5 else if p = 11 then 4 else if p = 13 then 10 else if p = 17 then 5 else if p = 19 then 6 else if p = 23 then 19 else if p = 29 then 23 else if p = 31 then 28 else if p = 37 then 9 else if p = 41 then 34 else if p = 43 then 18 else if p = 47 then 24 else if p = 53 then 16 else 0
theorem cover_53 : ∀ m ∈ Finset.Icc 1 53, ∃ p ∈ Finset.Icc 2 53, p.Prime ∧ a_53 p % p = m % p := by
  native_decide

def a_54 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 1 else if p = 7 then 1 else if p = 11 then 6 else if p = 13 then 1 else if p = 17 then 15 else if p = 19 then 15 else if p = 23 then 2 else if p = 29 then 4 else if p = 31 then 20 else if p = 37 then 4 else if p = 41 then 38 else if p = 43 then 9 else if p = 47 then 10 else if p = 53 then 44 else 0
theorem cover_54 : ∀ m ∈ Finset.Icc 1 54, ∃ p ∈ Finset.Icc 2 54, p.Prime ∧ a_54 p % p = m % p := by
  native_decide

def a_55 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 0 else if p = 7 then 2 else if p = 11 then 10 else if p = 13 then 12 else if p = 17 then 14 else if p = 19 then 17 else if p = 23 then 19 else if p = 29 then 8 else if p = 31 then 6 else if p = 37 then 18 else if p = 41 then 23 else if p = 43 then 24 else if p = 47 then 32 else if p = 53 then 26 else 0
theorem cover_55 : ∀ m ∈ Finset.Icc 1 55, ∃ p ∈ Finset.Icc 2 55, p.Prime ∧ a_55 p % p = m % p := by
  native_decide
