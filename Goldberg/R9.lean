import Goldberg.R8

namespace Goldberg
noncomputable section

/-- Algebraic monotonicity of the scaled cusp-area budget. -/
theorem collar_budget_scaling (s u v q C : ℝ)
    (hs : 1 ≤ s) (hu : u ≤ 1) (hv : v ≤ 1)
    (huv : u ≤ s*v) (hq : 0 ≤ q) (hC : 3*q ≤ C) :
    C-2*q*v ≤ s^2*(C-2*q*u) := by
  have ha := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hs)
  have hdiff : u-v ≤ s-1 := by nlinarith
  have hb := mul_le_mul_of_nonneg_left hu hq
  have hbudget : q ≤ C-2*q*u := by linarith
  have hpos : 0 ≤ s^2-1 := by nlinarith [sq_nonneg (s-1)]
  have hc := mul_le_mul_of_nonneg_left hbudget hpos
  have hd := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2*q by positivity)
  have he := mul_nonneg hq (sq_nonneg (s-1))
  nlinarith only [hc, hd, he]

/-- The upper bound no longer needs any analytic or existence premise. -/
theorem A2_le_mu : A₂ ≤ μ := by
  apply le_csInf twoPoint_nonempty
  rintro r ⟨c, _, hc⟩
  exact csInf_le radii_bdd ⟨c, hc⟩

/-- The witness removes the existence field from the main reduction. -/
theorem goldberg_iff_four_inputs
    (htrace : ∀ c : Configuration, ∀ r : ℝ, SmallCounterexample c r →
      effectiveN (c.m+c.n) < 9)
    (hseven : ∀ c : Configuration, ∀ r : ℝ, SmallCounterexample c r → c.m+c.n ≠ 7)
    (hfour : ∀ c : Configuration, ∀ r : ℝ, SmallCounterexample c r →
      ¬ (c.m = 4 ∧ c.n = 1))
    (hcore : ∀ c : Configuration, ∀ r : ℝ, SmallCounterexample c r →
      ¬ (4 ≤ c.m+c.n ∧ c.q ≤ 4)) :
    A₂ = μ ↔ BoundG1 ∧ BoundG8 :=
  goldberg_iff_residual ⟨twoPoint_nonempty, htrace, hseven, hfour, hcore⟩

/-- Exact arithmetic implication from the external analytic slit and exponential bounds. -/
theorem slit_three (r e E b : ℝ) (hr : 0 ≤ r) (hR : r ≤ (26/1000 : ℝ))
    (he : 0 < e) (hE : e ≤ E) (hb : 0 ≤ b) (hprod : b*E < (158739/100000 : ℝ))
    (hslit : (1+Real.sqrt (1-r^(6:ℕ)))^2 ≤ (r*e)^3) : b < r := by
  have hd := radical_lower 3 r (26/1000) (999999/1000000) hr hR
    (by norm_num) (by norm_num)
  have hs : (1999999/1000000 : ℝ) ≤ 1+Real.sqrt (1-r^(6:ℕ)) := by
    change (999999/1000000 : ℝ) ≤ Real.sqrt (1-r^(6:ℕ)) at hd
    linarith
  have hp : (1999999/1000000 : ℝ)^2 ≤ (1+Real.sqrt (1-r^(6:ℕ)))^2 :=
    pow_le_pow_left₀ (by norm_num) hs _
  have hf : (158739/100000 : ℝ)^3 ≤ (1999999/1000000 : ℝ)^2 := by norm_num
  exact power_certificate 3 r e E b (158739/100000)
    (by decide) hr he hE hb hprod (hf.trans (hp.trans hslit))

theorem slit_five (r e E b : ℝ) (hr : 0 ≤ r) (hR : r ≤ (26/1000 : ℝ))
    (he : 0 < e) (hE : e ≤ E) (hb : 0 ≤ b) (hprod : b*E < (13195/10000 : ℝ))
    (hslit : (1+Real.sqrt (1-r^(10:ℕ)))^2 ≤ (r*e)^5) : b < r := by
  have hd := radical_lower 5 r (26/1000) (999999/1000000) hr hR
    (by norm_num) (by norm_num)
  have hs : (1999999/1000000 : ℝ) ≤ 1+Real.sqrt (1-r^(10:ℕ)) := by
    change (999999/1000000 : ℝ) ≤ Real.sqrt (1-r^(10:ℕ)) at hd
    linarith
  have hp : (1999999/1000000 : ℝ)^2 ≤ (1+Real.sqrt (1-r^(10:ℕ)))^2 :=
    pow_le_pow_left₀ (by norm_num) hs _
  have hf : (13195/10000 : ℝ)^5 ≤ (1999999/1000000 : ℝ)^2 := by norm_num
  exact power_certificate 5 r e E b (13195/10000)
    (by decide) hr he hE hb hprod (hf.trans (hp.trans hslit))

theorem r9_g1_numeric (r e : ℝ) (hr : 0 ≤ r) (hR : r ≤ (26/1000 : ℝ))
    (he : 0 < e) (hE : e ≤ (16055/100 : ℝ))
    (hslit : (1+Real.sqrt (1-r^(6:ℕ)))^2 ≤ (r*e)^3) :
    (1977/200000 : ℝ) < r :=
  slit_three r e (16055/100) (1977/200000) hr hR he hE
    (by norm_num) (by norm_num) hslit

theorem r9_g8_numeric (r e : ℝ) (hr : 0 ≤ r) (hR : r ≤ (26/1000 : ℝ))
    (he : 0 < e) (hE : e ≤ (57427/1000 : ℝ))
    (hslit : (1+Real.sqrt (1-r^(10:ℕ)))^2 ≤ (r*e)^5) :
    (919/40000 : ℝ) < r :=
  slit_five r e (57427/1000) (919/40000) hr hR he hE
    (by norm_num) (by norm_num) hslit

theorem r9_g1_cutoff_numeric (r e : ℝ) (hr : 0 ≤ r) (hR : r ≤ (26/1000 : ℝ))
    (he : 0 < e) (hE : e ≤ (62067/1000 : ℝ))
    (hslit : (1+Real.sqrt (1-r^(6:ℕ)))^2 ≤ (r*e)^3) :
    (51/2000 : ℝ) < r :=
  slit_three r e (62067/1000) (51/2000) hr hR he hE
    (by norm_num) (by norm_num) hslit

theorem r9_g8_cutoff_numeric (r e : ℝ) (hr : 0 ≤ r) (hR : r ≤ (26/1000 : ℝ))
    (he : 0 < e) (hE : e ≤ (51692/1000 : ℝ))
    (hslit : (1+Real.sqrt (1-r^(10:ℕ)))^2 ≤ (r*e)^5) :
    (51/2000 : ℝ) < r :=
  slit_five r e (51692/1000) (51/2000) hr hR he hE
    (by norm_num) (by norm_num) hslit

end
end Goldberg
#print axioms Goldberg.collar_budget_scaling
#print axioms Goldberg.A2_le_mu
#print axioms Goldberg.goldberg_iff_four_inputs
#print axioms Goldberg.r9_g1_numeric
#print axioms Goldberg.r9_g8_numeric
#print axioms Goldberg.r9_g1_cutoff_numeric
#print axioms Goldberg.r9_g8_cutoff_numeric
