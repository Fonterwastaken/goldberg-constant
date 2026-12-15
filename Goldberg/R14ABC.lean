import Goldberg.R14

namespace Goldberg
noncomputable section

/-- Arithmetic implication of the Fourier coefficient bounds. -/
theorem r14abc_fourier_numeric (e p s : ℝ)
    (he0 : 0 ≤ e) (he : e ≤ 17/2000) (hp : p ≤ 22/7)
    (hs0 : 0 ≤ s) (hs : s ≤ 1024/3087) :
    4*p*e*s < 1/25 := by
  have h1 := mul_le_mul_of_nonneg_right hp he0
  have h2 := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 22/7)
  have h3 := h1.trans h2
  have h4 := mul_le_mul_of_nonneg_right h3 hs0
  have h5 := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ (22/7)*(17/2000))
  have h6 := h4.trans h5
  calc
    4*p*e*s = 4*((p*e)*s) := by ring
    _ ≤ 4*((22/7 : ℝ)*(17/2000)*(1024/3087)) :=
      mul_le_mul_of_nonneg_left h6 (by norm_num)
    _ < 1/25 := by norm_num

theorem r14abc_imag_numeric (e : ℝ) (he : e ≤ (17/2000 : ℝ)) :
    e*(1+256/441) < (27/2000 : ℝ) := by
  have h := mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 1+256/441)
  linarith

/-- Combinatorial consequence of an external analytic critical-count bound. -/
theorem r14abc_support_g8 (k M : ℕ) (h : M ≤ k-2) (hM : 2 ≤ M) :
    4 ≤ k := by omega

theorem r14abc_support_g1 (k M : ℕ) (h : M ≤ k-2)
    (hM : 1 ≤ M) (hk : k ≤ 3) : k = 3 ∧ M = 1 := by omega

theorem r14abc_gap_budget :
    3*(20/(3/10:ℝ))+20/(9/2:ℝ) < 205 := by norm_num

theorem r14abc_critical_sum_gap (u v : ℝ) (hv : 0 ≤ v)
    (hmax : u ≤ 13/100) :
    u+(87/100)*v ≤ 1-(1-u)*(1-v) := by
  have h := mul_le_mul_of_nonneg_right hmax hv
  nlinarith only [h]

end
end Goldberg
#print axioms Goldberg.r14abc_fourier_numeric
#print axioms Goldberg.r14abc_imag_numeric
#print axioms Goldberg.r14abc_support_g8
#print axioms Goldberg.r14abc_support_g1
#print axioms Goldberg.r14abc_gap_budget
#print axioms Goldberg.r14abc_critical_sum_gap
