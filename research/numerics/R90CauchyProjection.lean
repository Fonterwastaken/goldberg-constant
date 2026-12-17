import Mathlib.Analysis.Complex.Harmonic.Poisson

namespace NoWanderingDomains
open Complex Metric Set MeasureTheory Real Filter
open scoped BigOperators Topology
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
  field_simp [h0.ne',hd] <;> simp [hz]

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
    (differentiableOn_const (1:ℂ) : DifferentiableOn ℂ (fun _ : ℂ => (1:ℂ))
      (closedBall (0:ℂ) 1)).mono closure_ball_subset_closedBall |>.diffContOnCl
  have hpoisson := hconst.circleAverage_poissonKernel_smul hw'
  have hpi : Real.circleAverage (poissonKernel 0 w) 0 1=1 := by
    have hh := congrArg Complex.re hpoisson
    have he : (fun z => (poissonKernel 0 w z:ℂ)) =
        poissonKernel 0 w • (fun _ : ℂ => (1:ℂ)) := by
      funext z
      simp [Pi.smul_apply,smul_eq_mul]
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
      change Real.circleAverage (fun z => (s/(1-‖w‖^2)) • poissonKernel 0 w z) 0 1 =
        (s/(1-‖w‖^2)) • Real.circleAverage (poissonKernel 0 w) 0 1
      exact Real.circleAverage_fun_smul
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
    change z=w at h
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

/-- Cauchy's actual positive-mode projector reproduces a holomorphic
function on the disk. -/
theorem r90_positive_projection (L : ℂ → ℂ) (w : ℂ)
    (hL : DifferentiableOn ℂ L (closedBall (0:ℂ) 1))
    (hw : w∈ball (0:ℂ) 1) :
    Real.circleAverage (fun z => z/(z-w)*L z) 0 1=L w := by
  have hc : DiffContOnCl ℂ L (ball (0:ℂ) |(1:ℝ)|) := by
    rw [abs_one]
    exact (hL.mono closure_ball_subset_closedBall).diffContOnCl
  simpa [sub_zero,smul_eq_mul] using hc.circleAverage_smul_div (R := (1:ℝ))
    (by simpa using hw)

/-- The same projector annihilates all nonconstant negative modes,
without an infinite Laurent-series computation: invert the circle
and apply the mean-value theorem to N(z)/(1-w*z). -/
theorem r90_negative_projection (N : ℂ → ℂ) (w : ℂ)
    (hN : DifferentiableOn ℂ N (closedBall (0:ℂ) 1))
    (hw : w∈ball (0:ℂ) 1) :
    Real.circleAverage (fun z => z/(z-w)*N z⁻¹) 0 1=N 0 := by
  have hnorm : ‖w‖<1 := by simpa [mem_ball,dist_zero_right] using hw
  let F : ℂ → ℂ := fun z => N z/(1-w*z)
  have hn (z : ℂ) (hz : z∈closedBall (0:ℂ) 1) : 1-w*z≠0 := by
    have hzn : ‖z‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hz
    intro he
    have h := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp he)
    rw [norm_one,norm_mul] at h
    have hle := mul_le_mul_of_nonneg_left hzn (norm_nonneg w)
    linarith
  have hF : DifferentiableOn ℂ F (closedBall (0:ℂ) 1) :=
    hN.div ((differentiableOn_const (1:ℂ)).sub
      ((differentiableOn_const w).mul differentiableOn_id)) hn
  have hc : DiffContOnCl ℂ F (ball (0:ℂ) |(1:ℝ)|) := by
    rw [abs_one]
    exact (hF.mono closure_ball_subset_closedBall).diffContOnCl
  calc
    _ = Real.circleAverage (fun z => F z⁻¹) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hzn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
      have hz0 : z≠0 := by
        intro h
        rw [h,norm_zero] at hzn
        norm_num at hzn
      have hzw : z-w≠0 := by
        intro h
        have hh := sub_eq_zero.mp h
        rw [hh] at hzn
        linarith
      have hden : 1-w*z⁻¹≠0 := by
        apply hn
        rw [mem_closedBall,dist_zero_right,norm_inv,hzn,inv_one]
      dsimp [F]
      field_simp [hz0,hzw,hden] <;> ring
    _ = Real.circleAverage F 0 1 := Real.circleAverage_zero_one_congr_inv
    _ = F 0 := hc.circleAverage
    _ = N 0 := by simp [F]

/-- The actual derivative projection of a boundary logarithm:
if it is the sum of an analytic interior part L and a reflected
analytic negative part N, the derivative kernel recovers L'.
This is an equality on genuine functions, not a coefficient array. -/
theorem r90_log_derivative_projection (g L N : ℂ → ℂ)
    (hL : DifferentiableOn ℂ L (closedBall (0:ℂ) 1))
    (hN : DifferentiableOn ℂ N (closedBall (0:ℂ) 1))
    (he : ContinuousOn g (sphere (0:ℂ) 1))
    (hdec : ∀ z∈sphere (0:ℂ) 1,g z=L z+N z⁻¹)
    (s : ℝ) (w : ℂ) (hw : w∈ball (0:ℂ) 1) :
    Real.circleAverage (fun z => r90_kernel s w z*g z) 0 1=(s:ℂ)*deriv L w := by
  let P : ℂ → ℂ := fun v => Real.circleAverage
    (fun z => herglotzRieszKernel 0 v z • g z) 0 1
  have hgi : CircleIntegrable g 0 1 := he.circleIntegrable (by norm_num)
  have hP (v : ℂ) (hv : v∈ball (0:ℂ) 1) :
      P v=2*(L v+N 0)-Real.circleAverage g 0 1 := by
    have hvn : ‖v‖<1 := by simpa [mem_ball,dist_zero_right] using hv
    let k : ℂ → ℂ := fun z => z/(z-v)
    have hk : ContinuousOn k (sphere (0:ℂ) 1) := by
      apply continuous_id.continuousOn.div (continuous_id.sub continuous_const).continuousOn
      intro z hz
      have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
      intro h
      change z-v=0 at h
      rw [sub_eq_zero.mp h] at hn
      linarith
    have hLc := hL.continuousOn.mono sphere_subset_closedBall
    have hNc : ContinuousOn (fun z : ℂ => N z⁻¹) (sphere (0:ℂ) 1) := by
      apply hN.continuousOn.comp
      · apply continuousOn_id.inv₀
        intro z hz
        have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
        change z≠0
        exact norm_ne_zero_iff.mp (by rw [hn]; norm_num)
      · intro z hz
        have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
        rw [mem_closedBall,dist_zero_right,norm_inv,hn,inv_one]
    have h1 : Real.circleAverage (fun z => k z*g z) 0 1=L v+N 0 := by
      calc
        _=Real.circleAverage (fun z => k z*L z+k z*N z⁻¹) 0 1 := by
          apply Real.circleAverage_congr_sphere
          intro z hz
          change k z*g z=k z*L z+k z*N z⁻¹
          rw [hdec z (by simpa using hz),mul_add]
        _=L v+N 0 := by
          have hsum := Real.circleAverage_fun_add
            ((hk.mul hLc).circleIntegrable (by norm_num))
            ((hk.mul hNc).circleIntegrable (by norm_num))
          change Real.circleAverage (fun z => k z*L z+k z*N z⁻¹) 0 1 =
            Real.circleAverage (fun z => k z*L z) 0 1+
              Real.circleAverage (fun z => k z*N z⁻¹) 0 1 at hsum
          rw [hsum]
          exact congrArg₂ (·+·) (r90_positive_projection L v hL hv)
            (r90_negative_projection N v hN hv)
    have h2 : CircleIntegrable (fun z => (2:ℂ) • (k z*g z)) 0 1 :=
      ((continuousOn_const.mul (hk.mul he)).circleIntegrable (by norm_num))
    calc
      P v=Real.circleAverage (fun z => (2:ℂ) • (k z*g z)-g z) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        have hzn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
        have hzw : z-v≠0 := by
          intro h
          rw [sub_eq_zero.mp h] at hzn
          linarith
        simp only [herglotzRieszKernel_def,sub_zero,smul_eq_mul,k]
        field_simp [hzw] <;> ring
      _=2*(L v+N 0)-Real.circleAverage g 0 1 := by
        rw [Real.circleAverage_fun_sub h2 hgi,Real.circleAverage_fun_smul,h1,smul_eq_mul]
  have hLw : DifferentiableAt ℂ L w :=
    hL.differentiableAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall)
  have hlocal : P =ᶠ[𝓝 w] fun v => 2*(L v+N 0)-Real.circleAverage g 0 1 := by
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    exact hP v hv
  have hder := (((hLw.hasDerivAt.add_const (N 0)).const_mul 2).sub_const
    (Real.circleAverage g 0 1)).congr_of_eventuallyEq hlocal
  have hactual := hasDerivAt_circleAverage_herglotzRieszKernel_smul hgi hw
  have hh := hactual.unique hder
  have hscale : Real.circleAverage (fun z => r90_kernel s w z*g z) 0 1 =
      ((s:ℂ)/2) • Real.circleAverage
        (fun z => (2*z/(z-w)^2) • g z) 0 1 := by
    rw [← Real.circleAverage_fun_smul]
    apply Real.circleAverage_congr_sphere
    intro z hz
    simp [r90_kernel,smul_eq_mul]
    ring
  rw [hscale,hh,smul_eq_mul]
  ring

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r90_kernel_norm
#print axioms NoWanderingDomains.r90_circleAverage_norm_le
#print axioms NoWanderingDomains.r90_kernel_average
#print axioms NoWanderingDomains.r90_project_error

#print axioms NoWanderingDomains.r90_positive_projection
#print axioms NoWanderingDomains.r90_negative_projection
#print axioms NoWanderingDomains.r90_log_derivative_projection
