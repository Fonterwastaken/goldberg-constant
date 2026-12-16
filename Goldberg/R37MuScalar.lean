import Goldberg.R24MuBarrier

namespace Goldberg
noncomputable section

/-- The rational harmonic barrier at the center implies the cutoff
using the actual trigonometric functions. This avoids numerical
evaluation of tan and any appeal to rounded values of the constant.
The conformal representation and harmonic comparison are separate. -/
theorem r37_mu_trig_cutoff (H : ℝ)
    (hH : (96757/100000:ℝ)<H) (hH1 : H≤1) :
    Real.tan (Real.pi*(1-H)/4)<(51/2000:ℝ) := by
  let θ : ℝ := Real.pi*(1-H)/4
  let B : ℝ := (22/7:ℝ)*(1-96757/100000)/4
  have ht0 : 0≤θ := by
    dsimp [θ]
    exact div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hH1)) (by norm_num)
  have hp : Real.pi<(22/7:ℝ) := by linarith only [Real.pi_lt_d4]
  have hB : 0<B := by norm_num [B]
  have htB : θ<B := by
    dsimp [θ,B]
    have h1 := mul_le_mul_of_nonneg_right hp.le (sub_nonneg.mpr hH1)
    have h2 := mul_lt_mul_of_pos_left
      (show 1-H<1-(96757/100000:ℝ) by linarith only [hH])
      (show (0:ℝ)<22/7 by norm_num)
    linarith only [h1,h2]
  have ht2 : θ^2≤B^2 := pow_le_pow_left₀ ht0 htB.le 2
  have hc : 1-B^2/2≤Real.cos θ := by
    have hh : 1-θ^2/2≤Real.cos θ := Real.one_sub_sq_div_two_le_cos
    exact (sub_le_sub_left (div_le_div_of_nonneg_right ht2 (by norm_num : (0:ℝ)≤2)) 1).trans hh
  have hcp : 0<Real.cos θ := by
    have h : 0<1-B^2/2 := by norm_num [B]
    exact h.trans_le hc
  have hs : Real.sin θ≤θ := Real.sin_le ht0
  have hrat : B<(51/2000:ℝ)*(1-B^2/2) := by norm_num [B]
  have hbound := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤51/2000)
  change Real.tan θ<(51/2000:ℝ)
  rw [Real.tan_eq_sin_div_cos]
  apply (div_lt_iff₀ hcp).2
  exact hs.trans_lt (htB.trans (hrat.trans_le (by simpa [mul_comm] using hbound)))

/-- End of the exact cutoff argument: once the conformal formula and
harmonic comparison are derived, no scalar or numerical obligation
remains. -/
theorem r37_mu_from_harmonic_barrier (H : ℝ)
    (hH1 : H≤1)
    (hcomp : Real.sqrt 2*(4516288311/6601000000:ℝ)≤H)
    (hformula : μ=Real.tan (Real.pi*(1-H)/4)) :
    μ<(51/2000:ℝ) := by
  rw [hformula]
  exact r37_mu_trig_cutoff H (mu_barrier_center.trans_le hcomp) hH1

end
end Goldberg
#print axioms Goldberg.r37_mu_trig_cutoff
#print axioms Goldberg.r37_mu_from_harmonic_barrier
