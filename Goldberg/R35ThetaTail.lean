import Goldberg.R35JensenLower

namespace Goldberg
noncomputable section
open scoped BigOperators

/-- Monotonicity in the exponent for a nonnegative base at most one. -/
private theorem pow_antitone (Q : ℝ) (h0 : 0 ≤ Q) (h1 : Q ≤ 1)
    (a b : ℕ) (hab : a ≤ b) : Q^b ≤ Q^a := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hab
  rw [hd,pow_add]
  have h : Q^d ≤ 1 := by
    simpa using pow_le_pow_left₀ h0 h1 d
  calc
    Q^a * Q^d ≤ Q^a * 1 := mul_le_mul_of_nonneg_left h (pow_nonneg h0 _)
    _ = _ := mul_one _

/-- A summable geometric majorant for the entire omitted complex series.
In particular no assumption about a truncation error or a numerical
quadrature is needed to obtain this tail bound. -/
theorem geometric_power_tail (q : ℂ) (Q C : ℝ) (a b : ℕ) (e : ℕ → ℕ)
    (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) (hq : ‖q‖ ≤ Q)
    (hC : 0 ≤ C) (hb : 0 < b)
    (he : ∀ n, a+b*n ≤ e n) :
    Summable (fun n : ℕ => ‖(C:ℂ)*q^(e n)‖) ∧
    ‖∑' n : ℕ, (C:ℂ)*q^(e n)‖ ≤ C*Q^a/(1-Q^b) := by
  have hqb : Q^b < 1 := by
    simpa using pow_lt_pow_left₀ hQ1 hQ0 (n := b) (ne_of_gt hb)
  have hg : Summable (fun n : ℕ => C*Q^a*(Q^b)^n) :=
    (summable_geometric_of_lt_one (pow_nonneg hQ0 b) hqb).mul_left _
  have hbound : ∀ n : ℕ, ‖(C:ℂ)*q^(e n)‖ ≤ C*Q^a*(Q^b)^n := by
    intro n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC,norm_pow]
    calc
      _ ≤ C*Q^(e n) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg q) hq _) hC
      _ ≤ C*Q^(a+b*n) := mul_le_mul_of_nonneg_left
        (pow_antitone Q hQ0 hQ1.le _ _ (he n)) hC
      _ = _ := by rw [pow_add,pow_mul]; ring
  have hs : Summable (fun n : ℕ => ‖(C:ℂ)*q^(e n)‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  refine ⟨hs,?_⟩
  calc
    _ ≤ ∑' n : ℕ, ‖(C:ℂ)*q^(e n)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, C*Q^a*(Q^b)^n := hs.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (pow_nonneg hQ0 b) hqb,div_eq_mul_inv]

private theorem nat_le_sq (n : ℕ) : n ≤ n*n := by
  cases n with
  | zero => simp
  | succ n =>
    calc
      n+1 = (n+1)*1 := by simp
      _ ≤ (n+1)*(n+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le n))

/-- The theta3 tail after J terms, with a quadratic exponent gap. -/
theorem theta3_tail (q : ℂ) (Q : ℝ) (J : ℕ)
    (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) (hq : ‖q‖ ≤ Q) :
    ‖∑' n : ℕ, (2:ℂ)*q^((J+1+n)^2)‖ ≤
      2*Q^((J+1)^2)/(1-Q^(2*J+3)) := by
  have h := geometric_power_tail q Q 2 ((J+1)^2) (2*J+3)
    (fun n => (J+1+n)^2) hQ0 hQ1 hq (by norm_num) (by omega)
    (by intro n; nlinarith only [nat_le_sq n])
  exact h.2

/-- The normalized theta2 tail after J terms. -/
theorem theta2_tail (q : ℂ) (Q : ℝ) (J : ℕ)
    (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) (hq : ‖q‖ ≤ Q) :
    ‖∑' n : ℕ, q^((J+1+n)*(J+2+n))‖ ≤
      Q^((J+1)*(J+2))/(1-Q^(2*J+4)) := by
  have h := geometric_power_tail q Q 1 ((J+1)*(J+2)) (2*J+4)
    (fun n => (J+1+n)*(J+2+n)) hQ0 hQ1 hq (by norm_num) (by omega)
    (by intro n; nlinarith only [nat_le_sq n])
  simpa using h.2

end
end Goldberg
#print axioms Goldberg.geometric_power_tail
#print axioms Goldberg.theta3_tail
#print axioms Goldberg.theta2_tail
