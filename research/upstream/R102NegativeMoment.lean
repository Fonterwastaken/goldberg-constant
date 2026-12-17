import R90CauchyProjection
import NormalizedPoisson

namespace Goldberg
open Complex Metric Set Filter NoWanderingDomains
open scoped BigOperators Topology
noncomputable section

/-- The negative first Laurent moment is the derivative of the
inverse-coordinate logarithmic part; no infinite series is needed. -/
theorem r102_negative_moment (g L N : ℂ → ℂ)
    (hL : DifferentiableOn ℂ L (closedBall (0:ℂ) 1))
    (hN : DifferentiableOn ℂ N (closedBall (0:ℂ) 1))
    (hg : ContinuousOn g (sphere (0:ℂ) 1))
    (hdec : ∀ z∈sphere (0:ℂ) 1,g z=L z+N z⁻¹) :
    Real.circleAverage (fun z => z*g z) 0 1=deriv N 0 := by
  let f : ℂ → ℂ := fun z => g z⁻¹
  have hm (z : ℂ) (hz : z∈sphere (0:ℂ) 1) : z⁻¹∈sphere (0:ℂ) 1 := by
    have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
    rw [mem_sphere,dist_zero_right,norm_inv,hn,inv_one]
  have hf : ContinuousOn f (sphere (0:ℂ) 1) := by
    apply hg.comp
    · apply continuousOn_id.inv₀
      intro z hz
      change z≠0
      have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
      exact norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    · exact hm
  have hd (z : ℂ) (hz : z∈sphere (0:ℂ) 1) : f z=N z+L z⁻¹ := by
    dsimp [f]
    rw [hdec _ (hm z hz),inv_inv,add_comm]
  have hp := r90_log_derivative_projection f N L hN hL hf hd 1 0
    (mem_ball_self (by norm_num : (0:ℝ)<1))
  have he : Real.circleAverage (fun z => r90_kernel 1 0 z*f z) 0 1 =
      Real.circleAverage (fun z => z⁻¹*g z⁻¹) 0 1 := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
    have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    simp only [r90_kernel,Complex.ofReal_one,one_mul,sub_zero,f]
    field_simp [hz0] <;> ring
  rw [he,Complex.ofReal_one,one_mul] at hp
  have hi : Real.circleAverage (fun z => z⁻¹*g z⁻¹) 0 1 =
      Real.circleAverage (fun z => z*g z) 0 1 :=
    Real.circleAverage_zero_one_congr_inv
  rw [hi] at hp
  exact hp

/-- A holomorphic logarithm of 1-z has derivative -1 at zero,
independently of the chosen logarithm branch. -/
theorem r102_log_one_sub_deriv (B : ℂ → ℂ)
    (hB : DifferentiableOn ℂ B disk)
    (hex : ∀ z∈disk,Complex.exp (B z)=1-z) :
    deriv B 0 = -1 := by
  have h0 : (0:ℂ)∈disk := mem_ball_self (by norm_num : (0:ℝ)<1)
  have hd := hB.differentiableAt (isOpen_ball.mem_nhds h0)
  have he : (fun z => Complex.exp (B z))=ᶠ[𝓝 (0:ℂ)] fun z => 1-z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact hex z hz
  have h' := (hd.hasDerivAt.cexp.congr_of_eventuallyEq he.symm).unique
    ((hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hasDerivAt_id 0))
  rw [hex _ h0,sub_zero,one_mul] at h'
  simpa using h'

theorem r102_negative_sum_deriv {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (B : ℂ → ℂ) (C : ℂ)
    (hB : DifferentiableOn ℂ B disk)
    (hex : ∀ z∈disk,Complex.exp (B z)=1-z) :
    deriv (fun z => C+∑ i∈S,B (a i*z)) 0 = -∑ i∈S,a i := by
  have h0 : (0:ℂ)∈disk := mem_ball_self (by norm_num : (0:ℝ)<1)
  have hd := hB.differentiableAt (isOpen_ball.mem_nhds h0)
  have hD := r102_log_one_sub_deriv B hB hex
  have hi (i : ι) (hi : i∈S) :
      HasDerivAt (fun z => B (a i*z)) (-a i) 0 := by
    have ha : HasDerivAt (fun z : ℂ => a i*z) (a i) 0 := by
      simpa using (hasDerivAt_id (0:ℂ)).const_mul (a i)
    have hB' : HasDerivAt B (-1) (a i*0) := by
      simpa [hD] using hd.hasDerivAt
    simpa only [neg_mul,one_mul] using hB'.comp 0 ha
  have hs := HasDerivAt.fun_sum hi
  have h := hs.const_add C
  rw [h.deriv,Finset.sum_neg_distrib]

/-- Real-part bound for an individual negative logarithm factor.
This saves the old absolute negative-series tail estimate. -/
theorem r102_log_real_upper (B : ℂ → ℂ)
    (hex : ∀ z∈disk,Complex.exp (B z)=1-z) (z : ℂ) (hz : z∈disk) :
    (B z-B 0).re≤‖z‖ := by
  have h0 : (0:ℂ)∈disk := mem_ball_self (by norm_num : (0:ℝ)<1)
  have he (v : ℂ) (hv : v∈disk) : Real.exp (B v).re=‖1-v‖ := by
    rw [← Complex.norm_exp,hex v hv]
  have hb (v : ℂ) (hv : v∈disk) : (B v).re=Real.log ‖1-v‖ := by
    rw [← he v hv,Real.log_exp]
  have hp : 0<‖1-z‖ := (Real.exp_pos _).trans_eq (he z hz)
  have ht := norm_sub_le (1:ℂ) z
  rw [norm_one] at ht
  rw [Complex.sub_re,hb z hz,hb 0 h0,sub_zero,norm_one,Real.log_one,sub_zero]
  linarith only [Real.log_le_sub_one_of_pos hp,ht]

/-- For the replicated actual zero set, the negative coefficient
has the required mR bound, with R^2=r. -/
theorem r102_actual_zero_moment_bound (c : Configuration) (r R : ℝ)
    (hR : 0<R) (hR2 : R^2=r) (hc : c.Encloses r) :
    ‖∑ i∈normalizedZeroIndex c, i.1/(R:ℂ)‖≤(c.zeroMass:ℝ)*R := by
  classical
  have hi (i : Σ _ : ℂ, ℕ) (hi : i∈normalizedZeroIndex c) : ‖i.1/(R:ℂ)‖≤R := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    apply (div_le_iff₀ hR).2
    rw [← pow_two,hR2]
    exact hc.1 _ (normalizedZeroIndex_mem c i hi)
  calc
    _ ≤ ∑ i∈normalizedZeroIndex c,‖i.1/(R:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i∈normalizedZeroIndex c,R := Finset.sum_le_sum hi
    _ = _ := by
      have hcard : (normalizedZeroIndex c).card=c.zeroMass := by
        simp [normalizedZeroIndex,Configuration.zeroMass,Finset.card_sigma]
      simp [hcard,nsmul_eq_mul]

end
end Goldberg

#print axioms Goldberg.r102_negative_moment
#print axioms Goldberg.r102_log_one_sub_deriv
#print axioms Goldberg.r102_negative_sum_deriv
#print axioms Goldberg.r102_log_real_upper
#print axioms Goldberg.r102_actual_zero_moment_bound
