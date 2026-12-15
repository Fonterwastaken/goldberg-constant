import Goldberg.R11
namespace Goldberg
noncomputable section

/-- Polynomial minorant used in the R12 quadrature. -/
theorem sqrt_minorant (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1-v)*(1+v/2) ≤ Real.sqrt (1-v) := by
  have hn : 0 ≤ (1-v)*(1+v/2) := mul_nonneg (sub_nonneg.mpr hv1) (by linarith)
  have hc : 0 ≤ (1-v)*v^2*(3+v) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hv1) (sq_nonneg v)) (by linarith)
  have hdiff : 1-v-((1-v)*(1+v/2))^2 = (1-v)*v^2*(3+v)/4 := by ring
  have hsq : ((1-v)*(1+v/2))^2 ≤ 1-v := by linarith
  have hreal := Real.sq_sqrt (sub_nonneg.mpr hv1)
  have hr := Real.sqrt_nonneg (1-v)
  by_contra! hlt
  have hlt2 := pow_lt_pow_left₀ hlt hr (n := 2) (by decide)
  linarith

/-- Numerical implication only: the harmonic lower bound and comparison
with the real-symmetric interpolation threshold are external premises. -/
theorem symmetric_g1_cutoff_numeric (d t : ℝ)
    (hd : (3/80 : ℝ) < d)
    (ht : Real.pi*d/4 ≤ t) (hpi : (157/50 : ℝ) < Real.pi) :
    (471/16000 : ℝ) < t := by
  have hd0 : 0 < d := by linarith
  have h1 := mul_lt_mul_of_pos_right hpi hd0
  have h2 := mul_lt_mul_of_pos_left hd (show (0:ℝ) < 157/50 by norm_num)
  linarith

theorem symmetric_cutoff_above_mu (t : ℝ)
    (h : (471/16000 : ℝ) < t) (hm : μ < (51/2000 : ℝ)) : μ < t := by
  linarith

end
end Goldberg
#print axioms Goldberg.sqrt_minorant
#print axioms Goldberg.symmetric_g1_cutoff_numeric
#print axioms Goldberg.symmetric_cutoff_above_mu
