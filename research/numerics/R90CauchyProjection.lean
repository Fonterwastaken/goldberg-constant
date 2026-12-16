import R85ActualComposition
import Mathlib.Analysis.Complex.Harmonic.Poisson

namespace NoWanderingDomains
open Complex Metric Set MeasureTheory Real
open scoped BigOperators
noncomputable section

/-- The normalized complex Cauchy derivative kernel. On the unit
circle its absolute value is a scalar multiple of the positive
Poisson kernel. No estimate by absolute Fourier coefficients. -/
def r90_kernel (s : ℝ) (w z : ℂ) : ℂ := (s:ℂ)*z/(z-w)^2

theorem r90_kernel_norm (s : ℝ) (w z : ℂ)
    (hs : 0≤s) (hw : ‖w‖<1) (hz : ‖z‖=1) :
    ‖r90_kernel s w z‖ =
      (s/(1-‖w‖^2))*poissonKernel 0 w z := by
  have h0 : 0<1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have hne : z-w≠0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [he] at hz
    linarith
  have hd : ‖z-w‖≠0 := norm_ne_zero_iff.mpr hne
  rw [r90_kernel,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hs,hz,mul_one,poissonKernel_def]
  simp only [sub_zero,one_pow]
  field_simp [h0.ne',hd]

theorem r90_circleAverage_norm_le (f : ℂ → ℂ) :
    ‖Real.circleAverage f 0 1‖≤Real.circleAverage (fun z => ‖f z‖) 0 1 := by
  rw [Real.circleAverage_def,Real.circleAverage_def,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0≤(2*Real.pi)⁻¹),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm (by positivity : 0≤2*Real.pi))
    (by positivity)

/-- Exact L1 norm of the derivative kernel, using the existing
Poisson formula for a constant holomorphic function. -/
theorem r90_kernel_average (s : ℝ) (w : ℂ) (hs : 0≤s) (hw : ‖w‖<1) :
    Real.circleAverage (fun z => ‖r90_kernel s w z‖) 0 1 =
      s/(1-‖w‖^2) := by
  have hw' : w∈ball (0:ℂ) 1 := by simpa [mem_ball,dist_zero_right] using hw
  have hconst : DiffContOnCl ℂ (fun _ : ℂ => (1:ℂ)) (ball (0:ℂ) 1) :=
    (differentiableOn_const : DifferentiableOn ℂ (fun _ : ℂ => (1:ℂ))
      (closedBall (0:ℂ) 1)).mono closure_ball_subset_closedBall |>.diffContOnCl
  have hpoisson := hconst.circleAverage_poissonKernel_smul hw'
  have hpi : Real.circleAverage (poissonKernel 0 w) 0 1=1 := by
    have hh := congrArg Complex.re hpoisson
    have he : (fun z => (poissonKernel 0 w z:ℂ)) =
        poissonKernel 0 w • (fun _ : ℂ => (1:ℂ)) := by
      funext z
      simp [Pi.smul_apply,Complex.real_smul]
    rw [← he] at hh
    -- commute real part with the average
    have hc : ContinuousOn (poissonKernel 0 w) (sphere (0:ℂ) |(1:ℝ)|) := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw')
    have hi : CircleIntegrable (fun z => (poissonKernel 0 w z:ℂ)) 0 1 :=
      (Complex.continuous_ofReal.comp_continuousOn hc).circleIntegrable'
    have he' := Complex.reCLM.circleAverage_comp_comm hi
    simpa [Function.comp_def] using he'.trans hh
  calc
    _ = Real.circleAverage (fun z => (s/(1-‖w‖^2))*poissonKernel 0 w z) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz' : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
      exact r90_kernel_norm s w z hs hw hz'
    _ = (s/(1-‖w‖^2))*Real.circleAverage (poissonKernel 0 w) 0 1 := by
      simpa only [smul_eq_mul] using
        (Real.circleAverage_fun_smul (a := s/(1-‖w‖^2))
          (f := poissonKernel 0 w) (c := (0:ℂ)) (R := (1:ℝ)))
    _ = _ := by rw [hpi,mul_one]

/-- Direct bound for the actual error function, rather than a
hypothetical sequence of Fourier errors. -/
theorem r90_project_error (e : ℂ → ℂ) (s C : ℝ) (w : ℂ)
    (hs : 0≤s) (hC : 0≤C) (hw : ‖w‖<1)
    (he : ContinuousOn e (sphere (0:ℂ) 1))
    (hb : ∀ z∈sphere (0:ℂ) 1,‖e z‖≤C) :
    ‖Real.circleAverage (fun z => r90_kernel s w z*e z) 0 1‖≤
      C*(s/(1-‖w‖^2)) := by
  have hk : ContinuousOn (r90_kernel s w) (sphere (0:ℂ) 1) := by
    unfold r90_kernel
    apply (continuous_const.mul continuous_id).continuousOn.div
      ((continuous_id.sub continuous_const).pow 2).continuousOn
    intro z hz
    apply pow_ne_zero
    apply sub_ne_zero.mpr
    intro h
    have hh : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
    rw [h] at hh
    linarith
  have hf : ContinuousOn (fun z => ‖r90_kernel s w z*e z‖) (sphere (0:ℂ) 1) :=
    (hk.mul he).norm
  have hg : ContinuousOn (fun z => C*‖r90_kernel s w z‖) (sphere (0:ℂ) 1) :=
    continuousOn_const.mul hk.norm
  calc
    _≤Real.circleAverage (fun z => ‖r90_kernel s w z*e z‖) 0 1 :=
      r90_circleAverage_norm_le _
    _≤Real.circleAverage (fun z => C*‖r90_kernel s w z‖) 0 1 := by
      apply Real.circleAverage_mono (hf.circleIntegrable (by norm_num))
        (hg.circleIntegrable (by norm_num))
      intro z hz
      have hz' : z∈sphere (0:ℂ) 1 := by simpa using hz
      rw [norm_mul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hb z hz') (norm_nonneg _)
    _=C*(s/(1-‖w‖^2)) := by
      rw [show (fun z => C*‖r90_kernel s w z‖)=
        (fun z => C • ‖r90_kernel s w z‖) by rfl,
        Real.circleAverage_fun_smul, r90_kernel_average s w hs hw,smul_eq_mul]

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r90_kernel_norm
#print axioms NoWanderingDomains.r90_circleAverage_norm_le
#print axioms NoWanderingDomains.r90_kernel_average
#print axioms NoWanderingDomains.r90_project_error
