import Mathlib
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
  (List.range' 1 10).all fun m => (m % 2 == r2) || (m % 3 == r3) || (m % 5 == r5) || (m % 7 == r7)

lemma not_check10 : ∀ r2 < 2, ∀ r3 < 3, ∀ r5 < 5, ∀ r7 < 7,
    check10 r2 r3 r5 r7 = false := by decide

-- Unsatisfiability theorems (hard‑coded n = 4, 6, 10)
theorem unsat_4 : ¬ ∃ a : ℕ → ℕ,
    ∀ m ∈ Icc 1 4, ∃ p ∈ Icc 2 4, p.Prime ∧ a p % p = m % p := by
  rintro ⟨a, ha⟩
  -- collect residues
  have h2 : a 2 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h3 : a 3 % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize h2r : a 2 % 2 = r2 at h2
  generalize h3r : a 3 % 3 = r3 at h3
  -- build the concrete checker predicate
  have hcheck : check4 r2 r3 = true := by
    -- apply the definition of `check4` using the hypothesis `ha`
    apply List.all_eq_true_iff.mpr
    intro m hm
    have hm' := ha m (by decide : m ∈ Icc 1 4)
    rcases hm' with ⟨p, hp, hpp, hmod⟩
    have hp' : p = 2 ∨ p = 3 ∨ p = 4 := by
      interval_cases p <;> try tauto
    rcases hp' with rfl | rfl | rfl
    · left; exact by
        have : a 2 % 2 = r2 := by simpa [h2r] using rfl
        simpa [this] using rfl
    · right; left; exact by
        have : a 3 % 3 = r3 := by simpa [h3r] using rfl
        simpa [this] using rfl
    · exfalso
      have : p.Prime := by simpa using hpp
      have : False := Nat.not_prime_one (by decide) this
      exact this
  -- contradiction with the pre‑proved `not_check4`
  have : check4 r2 r3 = false := not_check4 _ _ _ _
  exact (by simpa [hcheck] using this).elim

theorem unsat_6 : ¬ ∃ a : ℕ → ℕ,
    ∀ m ∈ Icc 1 6, ∃ p ∈ Icc 2 6, p.Prime ∧ a p % p = m % p := by
  rintro ⟨a, ha⟩
  have h2 : a 2 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h3 : a 3 % 3 < 3 := Nat.mod_lt _ (by decide)
  have h5 : a 5 % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize h2r : a 2 % 2 = r2 at h2
  generalize h3r : a 3 % 3 = r3 at h3
  generalize h5r : a 5 % 5 = r5 at h5
  have hcheck : check6 r2 r3 r5 = true := by
    apply List.all_eq_true_iff.mpr
    intro m hm
    have hm' := ha m (by decide : m ∈ Icc 1 6)
    rcases hm' with ⟨p, hp, hpp, hmod⟩
    have hp' : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 6 := by
      interval_cases p <;> try tauto
    rcases hp' with rfl | rfl | rfl | rfl
    · left; exact by
        have : a 2 % 2 = r2 := by simpa [h2r] using rfl
        simpa [this] using rfl
    · right; left; exact by
        have : a 3 % 3 = r3 := by simpa [h3r] using rfl
        simpa [this] using rfl
    · right; right; left; exact by
        have : a 5 % 5 = r5 := by simpa [h5r] using rfl
        simpa [this] using rfl
    · exfalso
      have : p.Prime := by simpa using hpp
      have : False := Nat.not_prime_one (by decide) this
      exact this
  have : check6 r2 r3 r5 = false := not_check6 _ _ _ _ _ _
  exact (by simpa [hcheck] using this).elim

theorem unsat_10 : ¬ ∃ a : ℕ → ℕ,
    ∀ m ∈ Icc 1 10, ∃ p ∈ Icc 2 10, p.Prime ∧ a p % p = m % p := by
  rintro ⟨a, ha⟩
  have h2 : a 2 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h3 : a 3 % 3 < 3 := Nat.mod_lt _ (by decide)
  have h5 : a 5 % 5 < 5 := Nat.mod_lt _ (by decide)
  have h7 : a 7 % 7 < 7 := Nat.mod_lt _ (by decide)
  generalize h2r : a 2 % 2 = r2 at h2
  generalize h3r : a 3 % 3 = r3 at h3
  generalize h5r : a 5 % 5 = r5 at h5
  generalize h7r : a 7 % 7 = r7 at h7
  have hcheck : check10 r2 r3 r5 r7 = true := by
    apply List.all_eq_true_iff.mpr
    intro m hm
    have hm' := ha m (by decide : m ∈ Icc 1 10)
    rcases hm' with ⟨p, hp, hpp, hmod⟩
    have hp' : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 10 := by
      interval_cases p <;> try tauto
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · left; exact by
        have : a 2 % 2 = r2 := by simpa [h2r] using rfl
        simpa [this] using rfl
    · right; left; exact by
        have : a 3 % 3 = r3 := by simpa [h3r] using rfl
        simpa [this] using rfl
    · right; right; left; exact by
        have : a 5 % 5 = r5 := by simpa [h5r] using rfl
        simpa [this] using rfl
    · right; right; right; left; exact by
        have : a 7 % 7 = r7 := by simpa [h7r] using rfl
        simpa [this] using rfl
    · exfalso
      have : p.Prime := by simpa using hpp
      have : False := Nat.not_prime_one (by decide) this
      exact this
  have : check10 r2 r3 r5 r7 = false := not_check10 _ _ _ _ _ _ _ _
  exact (by simpa [hcheck] using this).elim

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

def a_17 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 4 else if p = 7 then 3 else if p = 11 then 5 else if p = 13 then 12 else if p = 17 then 6 else 0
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

def a_56 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 1 else if p = 7 then 4 else if p = 11 then 6 else if p = 13 then 8 else if p = 17 then 10 else if p = 19 then 2 else if p = 23 then 2 else if p = 29 then 14 else if p = 31 then 7 else if p = 37 then 4 else if p = 41 then 20 else if p = 43 then 22 else if p = 47 then 12 else if p = 53 then 52 else 0
theorem cover_56 : ∀ m ∈ Finset.Icc 1 56, ∃ p ∈ Finset.Icc 2 56, p.Prime ∧ a_56 p % p = m % p := by
  native_decide

def a_57 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 3 else if p = 7 then 5 else if p = 11 then 9 else if p = 13 then 4 else if p = 17 then 2 else if p = 19 then 6 else if p = 23 then 4 else if p = 29 then 3 else if p = 31 then 24 else if p = 37 then 11 else if p = 41 then 34 else if p = 43 then 14 else if p = 47 then 12 else if p = 53 then 28 else 0
theorem cover_57 : ∀ m ∈ Finset.Icc 1 57, ∃ p ∈ Finset.Icc 2 57, p.Prime ∧ a_57 p % p = m % p := by
  native_decide

def a_58 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 4 else if p = 11 then 8 else if p = 13 then 11 else if p = 17 then 7 else if p = 19 then 4 else if p = 23 then 2 else if p = 29 then 20 else if p = 31 then 7 else if p = 37 then 14 else if p = 41 then 3 else if p = 43 then 9 else if p = 47 then 12 else if p = 53 then 1 else 0
theorem cover_58 : ∀ m ∈ Finset.Icc 1 58, ∃ p ∈ Finset.Icc 2 58, p.Prime ∧ a_58 p % p = m % p := by
  native_decide

def a_59 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 4 else if p = 7 then 2 else if p = 11 then 6 else if p = 13 then 12 else if p = 17 then 14 else if p = 19 then 4 else if p = 23 then 22 else if p = 29 then 11 else if p = 31 then 21 else if p = 37 then 4 else if p = 41 then 18 else if p = 43 then 14 else if p = 47 then 46 else if p = 53 then 36 else if p = 59 then 10 else 0
theorem cover_59 : ∀ m ∈ Finset.Icc 1 59, ∃ p ∈ Finset.Icc 2 59, p.Prime ∧ a_59 p % p = m % p := by
  native_decide

def a_60 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 1 else if p = 7 then 2 else if p = 11 then 5 else if p = 13 then 7 else if p = 17 then 14 else if p = 19 then 3 else if p = 23 then 5 else if p = 29 then 4 else if p = 31 then 1 else if p = 37 then 15 else if p = 41 then 34 else if p = 43 then 40 else if p = 47 then 10 else if p = 53 then 50 else if p = 59 then 8 else 0
theorem cover_60 : ∀ m ∈ Finset.Icc 1 60, ∃ p ∈ Finset.Icc 2 60, p.Prime ∧ a_60 p % p = m % p := by
  native_decide

def a_61 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 4 else if p = 7 then 1 else if p = 11 then 7 else if p = 13 then 3 else if p = 17 then 10 else if p = 19 then 12 else if p = 23 then 2 else if p = 29 then 1 else if p = 31 then 6 else if p = 37 then 21 else if p = 41 then 11 else if p = 43 then 33 else if p = 47 then 13 else if p = 53 then 46 else if p = 59 then 45 else if p = 61 then 28 else 0
theorem cover_61 : ∀ m ∈ Finset.Icc 1 61, ∃ p ∈ Finset.Icc 3 61, p.Prime ∧ a_61 p % p = m % p := by
  native_decide

def a_62 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 4 else if p = 7 then 6 else if p = 11 then 1 else if p = 13 then 8 else if p = 17 then 2 else if p = 19 then 11 else if p = 23 then 15 else if p = 29 then 3 else if p = 31 then 26 else if p = 37 then 5 else if p = 41 then 10 else if p = 43 then 18 else if p = 47 then 33 else if p = 53 then 50 else if p = 59 then 35 else if p = 61 then 17 else 0
theorem cover_62 : ∀ m ∈ Finset.Icc 1 62, ∃ p ∈ Finset.Icc 3 62, p.Prime ∧ a_62 p % p = m % p := by
  native_decide

def a_63 : ℕ → ℕ | p => if p = 3 then 0 else if p = 5 then 1 else if p = 7 then 6 else if p = 11 then 6 else if p = 13 then 10 else if p = 17 then 8 else if p = 19 then 0 else if p = 23 then 14 else if p = 29 then 0 else if p = 31 then 22 else if p = 37 then 7 else if p = 41 then 2 else if p = 43 then 4 else if p = 47 then 5 else if p = 53 then 40 else if p = 59 then 35 else if p = 61 then 32 else 0
theorem cover_63 : ∀ m ∈ Finset.Icc 1 63, ∃ p ∈ Finset.Icc 3 63, p.Prime ∧ a_63 p % p = m % p := by
  native_decide

def a_64 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 2 else if p = 11 then 7 else if p = 13 then 12 else if p = 17 then 3 else if p = 19 then 10 else if p = 23 then 6 else if p = 29 then 26 else if p = 31 then 1 else if p = 37 then 14 else if p = 41 then 26 else if p = 43 then 8 else if p = 47 then 42 else if p = 53 then 50 else if p = 59 then 24 else if p = 61 then 60 else 0
theorem cover_64 : ∀ m ∈ Finset.Icc 1 64, ∃ p ∈ Finset.Icc 2 64, p.Prime ∧ a_64 p % p = m % p := by
  native_decide

def a_65 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 1 else if p = 7 then 3 else if p = 11 then 1 else if p = 13 then 9 else if p = 17 then 1 else if p = 19 then 4 else if p = 23 then 14 else if p = 29 then 16 else if p = 31 then 27 else if p = 37 then 6 else if p = 41 then 30 else if p = 43 then 21 else if p = 47 then 40 else if p = 53 then 1 else if p = 59 then 28 else if p = 61 then 25 else 0
theorem cover_65 : ∀ m ∈ Finset.Icc 1 65, ∃ p ∈ Finset.Icc 2 65, p.Prime ∧ a_65 p % p = m % p := by
  native_decide

def a_66 : ℕ → ℕ | p => if p = 2 then 1 else if p = 3 then 0 else if p = 5 then 4 else if p = 7 then 2 else if p = 11 then 6 else if p = 13 then 0 else if p = 17 then 3 else if p = 19 then 12 else if p = 23 then 10 else if p = 29 then 8 else if p = 31 then 2 else if p = 37 then 32 else if p = 41 then 5 else if p = 43 then 22 else if p = 47 then 38 else if p = 53 then 9 else if p = 59 then 24 else if p = 61 then 40 else 0
theorem cover_66 : ∀ m ∈ Finset.Icc 1 66, ∃ p ∈ Finset.Icc 2 66, p.Prime ∧ a_66 p % p = m % p := by
  native_decide

def a_67 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 3 else if p = 7 then 0 else if p = 11 then 6 else if p = 13 then 2 else if p = 17 then 11 else if p = 19 then 9 else if p = 23 then 5 else if p = 29 then 7 else if p = 31 then 29 else if p = 37 then 20 else if p = 41 then 3 else if p = 43 then 24 else if p = 47 then 12 else if p = 53 then 27 else if p = 59 then 32 else if p = 61 then 26 else if p = 67 then 30 else 0
theorem cover_67 : ∀ m ∈ Finset.Icc 1 67, ∃ p ∈ Finset.Icc 3 67, p.Prime ∧ a_67 p % p = m % p := by
  native_decide

def a_68 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 5 else if p = 11 then 2 else if p = 13 then 3 else if p = 17 then 14 else if p = 19 then 1 else if p = 23 then 4 else if p = 29 then 15 else if p = 31 then 1 else if p = 37 then 8 else if p = 41 then 18 else if p = 43 then 17 else if p = 47 then 23 else if p = 53 then 9 else if p = 59 then 53 else if p = 61 then 38 else if p = 67 then 30 else 0
theorem cover_68 : ∀ m ∈ Finset.Icc 1 68, ∃ p ∈ Finset.Icc 3 68, p.Prime ∧ a_68 p % p = m % p := by
  native_decide

def a_69 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 3 else if p = 7 then 6 else if p = 11 then 2 else if p = 13 then 8 else if p = 17 then 5 else if p = 19 then 17 else if p = 23 then 19 else if p = 29 then 15 else if p = 31 then 14 else if p = 37 then 29 else if p = 41 then 9 else if p = 43 then 11 else if p = 47 then 12 else if p = 53 then 51 else if p = 59 then 32 else if p = 61 then 26 else if p = 67 then 30 else 0
theorem cover_69 : ∀ m ∈ Finset.Icc 1 69, ∃ p ∈ Finset.Icc 3 69, p.Prime ∧ a_69 p % p = m % p := by
  native_decide

def a_70 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 1 else if p = 7 then 5 else if p = 11 then 4 else if p = 13 then 0 else if p = 17 then 9 else if p = 19 then 7 else if p = 23 then 3 else if p = 29 then 28 else if p = 31 then 27 else if p = 37 then 18 else if p = 41 then 25 else if p = 43 then 24 else if p = 47 then 22 else if p = 53 then 10 else if p = 59 then 42 else if p = 61 then 30 else if p = 67 then 34 else 0
theorem cover_70 : ∀ m ∈ Finset.Icc 1 70, ∃ p ∈ Finset.Icc 3 70, p.Prime ∧ a_70 p % p = m % p := by
  native_decide

def a_71 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 0 else if p = 7 then 6 else if p = 11 then 0 else if p = 13 then 3 else if p = 17 then 4 else if p = 19 then 17 else if p = 23 then 8 else if p = 29 then 24 else if p = 31 then 1 else if p = 37 then 2 else if p = 41 then 18 else if p = 43 then 14 else if p = 47 then 9 else if p = 53 then 47 else if p = 59 then 12 else if p = 61 then 51 else if p = 67 then 26 else if p = 71 then 23 else 0
theorem cover_71 : ∀ m ∈ Finset.Icc 1 71, ∃ p ∈ Finset.Icc 3 71, p.Prime ∧ a_71 p % p = m % p := by
  native_decide

def a_72 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 2 else if p = 11 then 2 else if p = 13 then 8 else if p = 17 then 12 else if p = 19 then 14 else if p = 23 then 4 else if p = 29 then 3 else if p = 31 then 7 else if p = 37 then 17 else if p = 41 then 18 else if p = 43 then 5 else if p = 47 then 15 else if p = 53 then 0 else if p = 59 then 42 else if p = 61 then 45 else if p = 67 then 39 else if p = 71 then 20 else 0
theorem cover_72 : ∀ m ∈ Finset.Icc 1 72, ∃ p ∈ Finset.Icc 3 72, p.Prime ∧ a_72 p % p = m % p := by
  native_decide

def a_73 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 4 else if p = 7 then 0 else if p = 11 then 3 else if p = 13 then 5 else if p = 17 then 16 else if p = 19 then 8 else if p = 23 then 14 else if p = 29 then 22 else if p = 31 then 10 else if p = 37 then 15 else if p = 41 then 20 else if p = 43 then 12 else if p = 47 then 1 else if p = 53 then 13 else if p = 59 then 40 else if p = 61 then 45 else if p = 67 then 6 else if p = 71 then 43 else if p = 73 then 30 else 0
theorem cover_73 : ∀ m ∈ Finset.Icc 1 73, ∃ p ∈ Finset.Icc 3 73, p.Prime ∧ a_73 p % p = m % p := by
  native_decide

def a_74 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 5 else if p = 11 then 6 else if p = 13 then 9 else if p = 17 then 8 else if p = 19 then 0 else if p = 23 then 7 else if p = 29 then 2 else if p = 31 then 14 else if p = 37 then 32 else if p = 41 then 24 else if p = 43 then 20 else if p = 47 then 44 else if p = 53 then 23 else if p = 59 then 3 else if p = 61 then 29 else if p = 67 then 15 else if p = 71 then 18 else if p = 73 then 27 else 0
theorem cover_74 : ∀ m ∈ Finset.Icc 1 74, ∃ p ∈ Finset.Icc 3 74, p.Prime ∧ a_74 p % p = m % p := by
  native_decide

def a_75 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 1 else if p = 7 then 4 else if p = 11 then 8 else if p = 13 then 9 else if p = 17 then 3 else if p = 19 then 7 else if p = 23 then 4 else if p = 29 then 11 else if p = 31 then 24 else if p = 37 then 33 else if p = 41 then 34 else if p = 43 then 15 else if p = 47 then 10 else if p = 53 then 43 else if p = 59 then 13 else if p = 61 then 42 else if p = 67 then 49 else if p = 71 then 12 else if p = 73 then 28 else 0
theorem cover_75 : ∀ m ∈ Finset.Icc 1 75, ∃ p ∈ Finset.Icc 3 75, p.Prime ∧ a_75 p % p = m % p := by
  native_decide

def a_76 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 1 else if p = 7 then 5 else if p = 11 then 4 else if p = 13 then 8 else if p = 17 then 9 else if p = 19 then 7 else if p = 23 then 3 else if p = 29 then 13 else if p = 31 then 27 else if p = 37 then 18 else if p = 41 then 28 else if p = 43 then 24 else if p = 47 then 25 else if p = 53 then 10 else if p = 59 then 57 else if p = 61 then 52 else if p = 67 then 39 else if p = 71 then 30 else if p = 73 then 22 else 0
theorem cover_76 : ∀ m ∈ Finset.Icc 1 76, ∃ p ∈ Finset.Icc 3 76, p.Prime ∧ a_76 p % p = m % p := by
  native_decide

def a_77 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 1 else if p = 7 then 0 else if p = 11 then 1 else if p = 13 then 4 else if p = 17 then 5 else if p = 19 then 18 else if p = 23 then 4 else if p = 29 then 25 else if p = 31 then 2 else if p = 37 then 3 else if p = 41 then 19 else if p = 43 then 9 else if p = 47 then 10 else if p = 53 then 15 else if p = 59 then 13 else if p = 61 then 55 else if p = 67 then 58 else if p = 71 then 48 else if p = 73 then 24 else 0
theorem cover_77 : ∀ m ∈ Finset.Icc 1 77, ∃ p ∈ Finset.Icc 3 77, p.Prime ∧ a_77 p % p = m % p := by
  native_decide

def a_78 : ℕ → ℕ | p => if p = 3 then 0 else if p = 5 then 2 else if p = 7 then 5 else if p = 11 then 5 else if p = 13 then 4 else if p = 17 then 8 else if p = 19 then 12 else if p = 23 then 0 else if p = 29 then 0 else if p = 31 then 13 else if p = 37 then 28 else if p = 41 then 14 else if p = 43 then 10 else if p = 47 then 17 else if p = 53 then 20 else if p = 59 then 11 else if p = 61 then 41 else if p = 67 then 35 else if p = 71 then 34 else if p = 73 then 1 else 0
theorem cover_78 : ∀ m ∈ Finset.Icc 1 78, ∃ p ∈ Finset.Icc 3 78, p.Prime ∧ a_78 p % p = m % p := by
  native_decide

def a_79 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 0 else if p = 7 then 1 else if p = 11 then 6 else if p = 13 then 11 else if p = 17 then 1 else if p = 19 then 16 else if p = 23 then 3 else if p = 29 then 9 else if p = 31 then 27 else if p = 37 then 5 else if p = 41 then 7 else if p = 43 then 33 else if p = 47 then 4 else if p = 53 then 13 else if p = 59 then 12 else if p = 61 then 31 else if p = 67 then 19 else if p = 71 then 34 else if p = 73 then 46 else if p = 79 then 21 else 0
theorem cover_79 : ∀ m ∈ Finset.Icc 1 79, ∃ p ∈ Finset.Icc 3 79, p.Prime ∧ a_79 p % p = m % p := by
  native_decide

def a_80 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 1 else if p = 7 then 0 else if p = 11 then 1 else if p = 13 then 4 else if p = 17 then 5 else if p = 19 then 18 else if p = 23 then 10 else if p = 29 then 25 else if p = 31 then 24 else if p = 37 then 27 else if p = 41 then 3 else if p = 43 then 9 else if p = 47 then 13 else if p = 53 then 19 else if p = 59 then 48 else if p = 61 then 15 else if p = 67 then 57 else if p = 71 then 18 else if p = 73 then 58 else if p = 79 then 40 else 0
theorem cover_80 : ∀ m ∈ Finset.Icc 1 80, ∃ p ∈ Finset.Icc 3 80, p.Prime ∧ a_80 p % p = m % p := by
  native_decide

def a_81 : ℕ → ℕ | p => if p = 3 then 0 else if p = 5 then 4 else if p = 7 then 4 else if p = 11 then 5 else if p = 13 then 11 else if p = 17 then 1 else if p = 19 then 4 else if p = 23 then 20 else if p = 29 then 12 else if p = 31 then 0 else if p = 37 then 28 else if p = 41 then 17 else if p = 43 then 13 else if p = 47 then 8 else if p = 53 then 22 else if p = 59 then 40 else if p = 61 then 7 else if p = 67 then 10 else if p = 71 then 2 else if p = 73 then 47 else if p = 79 then 26 else 0
theorem cover_81 : ∀ m ∈ Finset.Icc 1 81, ∃ p ∈ Finset.Icc 3 81, p.Prime ∧ a_81 p % p = m % p := by
  native_decide

def a_82 : ℕ → ℕ | p => if p = 3 then 0 else if p = 5 then 0 else if p = 7 then 2 else if p = 11 then 8 else if p = 13 then 4 else if p = 17 then 13 else if p = 19 then 2 else if p = 23 then 7 else if p = 29 then 3 else if p = 31 then 15 else if p = 37 then 31 else if p = 41 then 26 else if p = 43 then 28 else if p = 47 then 34 else if p = 53 then 38 else if p = 59 then 14 else if p = 61 then 1 else if p = 67 then 11 else if p = 71 then 22 else if p = 73 then 49 else if p = 79 then 29 else 0
theorem cover_82 : ∀ m ∈ Finset.Icc 1 82, ∃ p ∈ Finset.Icc 3 82, p.Prime ∧ a_82 p % p = m % p := by
  native_decide

def a_83 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 1 else if p = 7 then 3 else if p = 11 then 1 else if p = 13 then 4 else if p = 17 then 7 else if p = 19 then 3 else if p = 23 then 17 else if p = 29 then 28 else if p = 31 then 18 else if p = 37 then 27 else if p = 41 then 13 else if p = 43 then 33 else if p = 47 then 8 else if p = 53 then 19 else if p = 59 then 37 else if p = 61 then 9 else if p = 67 then 15 else if p = 71 then 25 else if p = 73 then 42 else if p = 79 then 48 else if p = 83 then 39 else 0
theorem cover_83 : ∀ m ∈ Finset.Icc 1 83, ∃ p ∈ Finset.Icc 3 83, p.Prime ∧ a_83 p % p = m % p := by
  native_decide

def a_84 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 3 else if p = 7 then 4 else if p = 11 then 5 else if p = 13 then 6 else if p = 17 then 6 else if p = 19 then 15 else if p = 23 then 1 else if p = 29 then 8 else if p = 31 then 30 else if p = 37 then 5 else if p = 41 then 10 else if p = 43 then 21 else if p = 47 then 7 else if p = 53 then 22 else if p = 59 then 55 else if p = 61 then 31 else if p = 67 then 9 else if p = 71 then 69 else if p = 73 then 52 else if p = 79 then 12 else if p = 83 then 36 else 0
theorem cover_84 : ∀ m ∈ Finset.Icc 1 84, ∃ p ∈ Finset.Icc 3 84, p.Prime ∧ a_84 p % p = m % p := by
  native_decide

def a_85 : ℕ → ℕ | p => if p = 3 then 0 else if p = 5 then 0 else if p = 7 then 4 else if p = 11 then 5 else if p = 13 then 5 else if p = 17 then 9 else if p = 19 then 3 else if p = 23 then 1 else if p = 29 then 23 else if p = 31 then 2 else if p = 37 then 34 else if p = 41 then 17 else if p = 43 then 13 else if p = 47 then 29 else if p = 53 then 8 else if p = 59 then 14 else if p = 61 then 7 else if p = 67 then 59 else if p = 71 then 28 else if p = 73 then 62 else if p = 79 then 37 else if p = 83 then 19 else 0
theorem cover_85 : ∀ m ∈ Finset.Icc 1 85, ∃ p ∈ Finset.Icc 3 85, p.Prime ∧ a_85 p % p = m % p := by
  native_decide

def a_86 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 2 else if p = 7 then 6 else if p = 11 then 10 else if p = 13 then 6 else if p = 17 then 15 else if p = 19 then 1 else if p = 23 then 18 else if p = 29 then 2 else if p = 31 then 30 else if p = 37 then 9 else if p = 41 then 40 else if p = 43 then 36 else if p = 47 then 28 else if p = 53 then 25 else if p = 59 then 4 else if p = 61 then 24 else if p = 67 then 3 else if p = 71 then 51 else if p = 73 then 0 else if p = 79 then 16 else if p = 83 then 33 else 0
theorem cover_86 : ∀ m ∈ Finset.Icc 1 86, ∃ p ∈ Finset.Icc 3 86, p.Prime ∧ a_86 p % p = m % p := by
  native_decide

def a_87 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 0 else if p = 7 then 6 else if p = 11 then 0 else if p = 13 then 8 else if p = 17 then 0 else if p = 19 then 17 else if p = 23 then 9 else if p = 29 then 24 else if p = 31 then 11 else if p = 37 then 26 else if p = 41 then 18 else if p = 43 then 29 else if p = 47 then 7 else if p = 53 then 3 else if p = 59 then 12 else if p = 61 then 23 else if p = 67 then 57 else if p = 71 then 39 else if p = 73 then 14 else if p = 79 then 2 else if p = 83 then 38 else 0
theorem cover_87 : ∀ m ∈ Finset.Icc 1 87, ∃ p ∈ Finset.Icc 3 87, p.Prime ∧ a_87 p % p = m % p := by
  native_decide

def a_88 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 3 else if p = 11 then 9 else if p = 13 then 5 else if p = 17 then 12 else if p = 19 then 8 else if p = 23 then 8 else if p = 29 then 4 else if p = 31 then 1 else if p = 37 then 23 else if p = 41 then 27 else if p = 43 then 35 else if p = 47 then 30 else if p = 53 then 39 else if p = 59 then 15 else if p = 61 then 11 else if p = 67 then 2 else if p = 71 then 50 else if p = 73 then 48 else if p = 79 then 47 else if p = 83 then 14 else 0
theorem cover_88 : ∀ m ∈ Finset.Icc 1 88, ∃ p ∈ Finset.Icc 3 88, p.Prime ∧ a_88 p % p = m % p := by
  native_decide

def a_89 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 2 else if p = 7 then 3 else if p = 11 then 9 else if p = 13 then 0 else if p = 17 then 12 else if p = 19 then 12 else if p = 23 then 14 else if p = 29 then 15 else if p = 31 then 5 else if p = 37 then 11 else if p = 41 then 33 else if p = 43 then 41 else if p = 47 then 21 else if p = 53 then 18 else if p = 59 then 30 else if p = 61 then 51 else if p = 67 then 23 else if p = 71 then 6 else if p = 73 then 8 else if p = 79 then 56 else if p = 83 then 54 else if p = 89 then 35 else 0
theorem cover_89 : ∀ m ∈ Finset.Icc 1 89, ∃ p ∈ Finset.Icc 3 89, p.Prime ∧ a_89 p % p = m % p := by
  native_decide

def a_90 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 3 else if p = 11 then 7 else if p = 13 then 9 else if p = 17 then 10 else if p = 19 then 14 else if p = 23 then 0 else if p = 29 then 2 else if p = 31 then 8 else if p = 37 then 20 else if p = 41 then 1 else if p = 43 then 32 else if p = 47 then 30 else if p = 53 then 12 else if p = 59 then 53 else if p = 61 then 50 else if p = 67 then 5 else if p = 71 then 54 else if p = 73 then 47 else if p = 79 then 63 else if p = 83 then 68 else if p = 89 then 15 else 0
theorem cover_90 : ∀ m ∈ Finset.Icc 1 90, ∃ p ∈ Finset.Icc 3 90, p.Prime ∧ a_90 p % p = m % p := by
  native_decide

def a_91 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 3 else if p = 11 then 2 else if p = 13 then 9 else if p = 17 then 16 else if p = 19 then 8 else if p = 23 then 14 else if p = 29 then 15 else if p = 31 then 23 else if p = 37 then 32 else if p = 41 then 12 else if p = 43 then 29 else if p = 47 then 42 else if p = 53 then 20 else if p = 59 then 18 else if p = 61 then 14 else if p = 67 then 63 else if p = 71 then 62 else if p = 73 then 5 else if p = 79 then 39 else if p = 83 then 47 else if p = 89 then 30 else 0
theorem cover_91 : ∀ m ∈ Finset.Icc 1 91, ∃ p ∈ Finset.Icc 3 91, p.Prime ∧ a_91 p % p = m % p := by
  native_decide

def a_92 : ℕ → ℕ | p => if p = 3 then 0 else if p = 5 then 1 else if p = 7 then 1 else if p = 11 then 3 else if p = 13 then 10 else if p = 17 then 6 else if p = 19 then 13 else if p = 23 then 5 else if p = 29 then 24 else if p = 31 then 6 else if p = 37 then 7 else if p = 41 then 38 else if p = 43 then 34 else if p = 47 then 20 else if p = 53 then 17 else if p = 59 then 55 else if p = 61 then 4 else if p = 67 then 52 else if p = 71 then 2 else if p = 73 then 19 else if p = 79 then 59 else if p = 83 then 0 else if p = 89 then 35 else 0
theorem cover_92 : ∀ m ∈ Finset.Icc 1 92, ∃ p ∈ Finset.Icc 3 92, p.Prime ∧ a_92 p % p = m % p := by
  native_decide

def a_93 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 2 else if p = 7 then 2 else if p = 11 then 4 else if p = 13 then 8 else if p = 17 then 5 else if p = 19 then 14 else if p = 23 then 6 else if p = 29 then 16 else if p = 31 then 7 else if p = 37 then 4 else if p = 41 then 27 else if p = 43 then 20 else if p = 47 then 3 else if p = 53 then 1 else if p = 59 then 24 else if p = 61 then 5 else if p = 67 then 35 else if p = 71 then 18 else if p = 73 then 11 else if p = 79 then 1 else if p = 83 then 53 else if p = 89 then 36 else 0
theorem cover_93 : ∀ m ∈ Finset.Icc 1 93, ∃ p ∈ Finset.Icc 3 93, p.Prime ∧ a_93 p % p = m % p := by
  native_decide

def a_94 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 2 else if p = 7 then 4 else if p = 11 then 4 else if p = 13 then 11 else if p = 17 then 1 else if p = 19 then 14 else if p = 23 then 6 else if p = 29 then 25 else if p = 31 then 5 else if p = 37 then 4 else if p = 41 then 3 else if p = 43 then 8 else if p = 47 then 9 else if p = 53 then 38 else if p = 59 then 21 else if p = 61 then 23 else if p = 67 then 66 else if p = 71 then 65 else if p = 73 then 20 else if p = 79 then 68 else if p = 83 then 30 else if p = 89 then 45 else 0
theorem cover_94 : ∀ m ∈ Finset.Icc 1 94, ∃ p ∈ Finset.Icc 3 94, p.Prime ∧ a_94 p % p = m % p := by
  native_decide

def a_95 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 2 else if p = 7 then 4 else if p = 11 then 1 else if p = 13 then 2 else if p = 17 then 1 else if p = 19 then 14 else if p = 23 then 21 else if p = 29 then 26 else if p = 31 then 20 else if p = 37 then 9 else if p = 41 then 24 else if p = 43 then 5 else if p = 47 then 3 else if p = 53 then 6 else if p = 59 then 38 else if p = 61 then 5 else if p = 67 then 8 else if p = 71 then 63 else if p = 73 then 68 else if p = 79 then 30 else if p = 83 then 29 else if p = 89 then 36 else 0
theorem cover_95 : ∀ m ∈ Finset.Icc 1 95, ∃ p ∈ Finset.Icc 3 95, p.Prime ∧ a_95 p % p = m % p := by
  native_decide

def a_96 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 4 else if p = 11 then 2 else if p = 13 then 7 else if p = 17 then 10 else if p = 19 then 4 else if p = 23 then 15 else if p = 29 then 5 else if p = 31 then 16 else if p = 37 then 9 else if p = 41 then 7 else if p = 43 then 7 else if p = 47 then 30 else if p = 53 then 12 else if p = 59 then 3 else if p = 61 then 8 else if p = 67 then 8 else if p = 71 then 54 else if p = 73 then 14 else if p = 79 then 17 else if p = 83 then 45 else if p = 89 then 29 else 0
theorem cover_96 : ∀ m ∈ Finset.Icc 1 96, ∃ p ∈ Finset.Icc 3 96, p.Prime ∧ a_96 p % p = m % p := by
  native_decide

def a_97 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 3 else if p = 7 then 1 else if p = 11 then 10 else if p = 13 then 4 else if p = 17 then 9 else if p = 19 then 5 else if p = 23 then 20 else if p = 29 then 1 else if p = 31 then 14 else if p = 37 then 12 else if p = 41 then 6 else if p = 43 then 41 else if p = 47 then 27 else if p = 53 then 37 else if p = 59 then 13 else if p = 61 then 35 else if p = 67 then 39 else if p = 71 then 9 else if p = 73 then 2 else if p = 79 then 44 else if p = 83 then 11 else if p = 89 then 51 else if p = 97 then 42 else 0
theorem cover_97 : ∀ m ∈ Finset.Icc 1 97, ∃ p ∈ Finset.Icc 3 97, p.Prime ∧ a_97 p % p = m % p := by
  native_decide

def a_98 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 1 else if p = 7 then 5 else if p = 11 then 1 else if p = 13 then 9 else if p = 17 then 9 else if p = 19 then 6 else if p = 23 then 1 else if p = 29 then 10 else if p = 31 then 27 else if p = 37 then 5 else if p = 41 then 28 else if p = 43 then 30 else if p = 47 then 37 else if p = 53 then 4 else if p = 59 then 13 else if p = 61 then 3 else if p = 67 then 18 else if p = 71 then 49 else if p = 73 then 15 else if p = 79 then 55 else if p = 83 then 7 else if p = 89 then 52 else if p = 97 then 43 else 0
theorem cover_98 : ∀ m ∈ Finset.Icc 1 98, ∃ p ∈ Finset.Icc 3 98, p.Prime ∧ a_98 p % p = m % p := by
  native_decide

def a_99 : ℕ → ℕ | p => if p = 3 then 1 else if p = 5 then 1 else if p = 7 then 3 else if p = 11 then 9 else if p = 13 then 5 else if p = 17 then 14 else if p = 19 then 12 else if p = 23 then 0 else if p = 29 then 2 else if p = 31 then 0 else if p = 37 then 10 else if p = 41 then 13 else if p = 43 then 35 else if p = 47 then 30 else if p = 53 then 10 else if p = 59 then 15 else if p = 61 then 29 else if p = 67 then 32 else if p = 71 then 27 else if p = 73 then 68 else if p = 79 then 33 else if p = 83 then 8 else if p = 89 then 72 else if p = 97 then 39 else 0
theorem cover_99 : ∀ m ∈ Finset.Icc 1 99, ∃ p ∈ Finset.Icc 3 99, p.Prime ∧ a_99 p % p = m % p := by
  native_decide

def a_100 : ℕ → ℕ | p => if p = 3 then 2 else if p = 5 then 4 else if p = 7 then 1 else if p = 11 then 6 else if p = 13 then 3 else if p = 17 then 12 else if p = 19 then 18 else if p = 23 then 13 else if p = 29 then 9 else if p = 31 then 27 else if p = 37 then 14 else if p = 41 then 25 else if p = 43 then 33 else if p = 47 then 40 else if p = 53 then 7 else if p = 59 then 31 else if p = 61 then 30 else if p = 67 then 3 else if p = 71 then 48 else if p = 73 then 52 else if p = 79 then 21 else if p = 83 then 10 else if p = 89 then 73 else if p = 97 then 45 else 0
theorem cover_100 : ∀ m ∈ Finset.Icc 1 100, ∃ p ∈ Finset.Icc 3 100, p.Prime ∧ a_100 p % p = m % p := by
  native_decide
