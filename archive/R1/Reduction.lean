import Mathlib

/-! Arithmetic kernel of the Goldberg A₂ multiplicity reduction.
The analytic input is deliberately represented by explicit hypotheses.
This file does not formalize the Bergweiler–Eremenko theorems. -/
namespace GoldbergR1

def effectiveN (N : ℕ) : ℕ := if N % 2 = 0 then 2 * N - 3 else N

theorem large_effectiveN (N : ℕ) (hN : 6 ≤ N) (h7 : N ≠ 7) :
    9 ≤ effectiveN N := by
  by_cases h : N % 2 = 0
  · simp only [effectiveN, if_pos h]
    omega
  · simp only [effectiveN, if_neg h]
    omega

theorem remaining_pairs (m n q : ℕ)
    (hn : 1 ≤ n) (hm : n < m) (hq : 3 ≤ q) (hqN : q ≤ m + n)
    (htrace : effectiveN (m + n) < 9)
    (h7 : m + n ≠ 7)
    (h41 : ¬ (m = 4 ∧ n = 1)) :
    ((m = 2 ∧ n = 1 ∧ q = 3) ∨
     (m = 3 ∧ n = 1 ∧ (q = 3 ∨ q = 4)) ∨
     (m = 3 ∧ n = 2 ∧ (q = 3 ∨ q = 4 ∨ q = 5))) := by
  have hsmall : m + n ≤ 5 := by
    by_contra h
    have hl : 6 ≤ m + n := by omega
    have hh := large_effectiveN (m + n) hl h7
    omega
  omega

end GoldbergR1

#print axioms GoldbergR1.remaining_pairs
