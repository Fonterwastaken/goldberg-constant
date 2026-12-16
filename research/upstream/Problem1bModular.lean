import NoWanderingDomains.Hyperbolic.ModularLambda.TriplyPunctured
import NoWanderingDomains.NormalFamilies.StrongMontel.SphereMontel
import NoWanderingDomains.NormalFamilies.StrongMontel.ModularLift

/- Concrete q-disk function from the independently pinned upstream library.
   This certifies the function, not yet cyclic subordination for arbitrary f. -/
namespace NoWanderingDomains
open Complex Metric Set

noncomputable def goldbergCyclicB (q : ℂ) : ℂ := 1 - modularLambdaH_cusp q

theorem goldberg_invQParam_im_pos {q : ℂ} (hq : q ≠ 0) (hn : ‖q‖ < 1) :
    0 < (Function.Periodic.invQParam 2 q).im := by
  rw [Function.Periodic.im_invQParam]
  have hl := Real.log_neg (norm_pos_iff.mpr hq) hn
  have hp := Real.pi_pos
  have hf : -((2 : ℝ)/(2*Real.pi)) < 0 := neg_neg_of_pos (by positivity)
  convert mul_pos_of_neg_of_neg hf hl using 1 <;> ring

theorem goldberg_cusp_eq_lambda {q : ℂ} (hq : q ≠ 0) :
    modularLambdaH_cusp q = modularLambdaH (Function.Periodic.invQParam 2 q) := by
  have heq := Function.Periodic.qParam_right_inv (by norm_num : (2 : ℝ) ≠ 0) hq
  have h := modularLambdaH_cusp_qParam (Function.Periodic.invQParam 2 q)
  rw [heq] at h
  exact h

theorem goldberg_cyclicB_holomorphic :
    DifferentiableOn ℂ goldbergCyclicB (ball (0 : ℂ) 1) := by
  exact differentiableOn_const.sub modularLambdaH_cusp_differentiableOn_unitBall

theorem goldberg_cyclicB_zero : goldbergCyclicB 0 = 1 := by
  simp [goldbergCyclicB, modularLambdaH_cusp_zero]

theorem goldberg_cyclicB_deriv_zero : HasDerivAt goldbergCyclicB (-16) 0 := by
  simpa [goldbergCyclicB] using
    (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub modularLambdaH_cusp_hasDerivAt_zero

theorem goldberg_cyclicB_nonzero {q : ℂ} (hq : ‖q‖ < 1) :
    goldbergCyclicB q ≠ 0 := by
  by_cases hz : q = 0
  · rw [hz, goldberg_cyclicB_zero]; norm_num
  · unfold goldbergCyclicB
    rw [goldberg_cusp_eq_lambda hz]
    exact sub_ne_zero.mpr (modularLambdaH_ne_one (goldberg_invQParam_im_pos hz hq)).symm

theorem goldberg_cyclicB_one_iff {q : ℂ} (hq : ‖q‖ < 1) :
    goldbergCyclicB q = 1 ↔ q = 0 := by
  constructor
  · intro h
    by_contra hn
    have hh := modularLambdaH_ne_zero (goldberg_invQParam_im_pos hn hq)
    unfold goldbergCyclicB at h
    rw [goldberg_cusp_eq_lambda hn] at h
    exact hh (by linear_combination -h)
  · rintro rfl
    exact goldberg_cyclicB_zero

/-- Exact modular cusp inversion from the upstream theta transformations and
    Jacobi identity. No infinite product representation is needed. -/
theorem goldberg_cusp_inversion {τ : ℂ} (hτ : 0 < τ.im) :
    1 - modularLambdaH (τ+1) = (modularLambdaH (-1/τ))⁻¹ := by
  rw [modularLambdaH_T_smul, modularLambdaH_S_smul hτ]
  have h3 := theta3_ne_zero hτ
  have h4 := theta4_ne_zero hτ
  have hj := jacobi_identity hτ
  rw [div_pow, inv_div]
  field_simp [h4]
  <;> linear_combination hj

/-- Uniform two-sided cusp bound once the nome is at most 1/512. -/
theorem goldberg_lambda_cusp_norm_bounds {τ : ℂ} (hτ : 1 ≤ τ.im)
    (hs : Real.exp (-Real.pi*τ.im) ≤ 1/512) :
    8*Real.exp (-Real.pi*τ.im) ≤ ‖modularLambdaH τ‖ ∧
      ‖modularLambdaH τ‖ ≤ 24*Real.exp (-Real.pi*τ.im) := by
  let t := Real.exp (-Real.pi*τ.im)
  let q := Complex.exp (Real.pi*Complex.I*τ)
  have ht : 0 < t := Real.exp_pos _
  have hq : ‖q‖ = t := by
    dsimp [q,t]
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re,Complex.mul_im]
    ring
  have h16 : ‖(16 : ℂ)*q‖ = 16*t := by rw [norm_mul,hq]; norm_num
  have hbound := modularLambdaH_norm_sub_lead_le_of_im_ge_one hτ
  change ‖modularLambdaH τ - 16*q‖ ≤ _ at hbound
  have he : Real.exp (-2*Real.pi*τ.im)=t^2 := by
    dsimp [t]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he] at hbound
  have hsmall : 4096*t^2 ≤ 8*t := by
    change t ≤ 1/512 at hs
    nlinarith [mul_nonneg ht.le (show 0 ≤ 1/512-t by linarith)]
  have hu := norm_sub_norm_le (modularLambdaH τ) (16*q)
  rw [h16] at hu
  have hl := norm_sub_norm_le (16*q) (modularLambdaH τ)
  rw [h16,norm_sub_rev] at hl
  change 8*t ≤ ‖modularLambdaH τ‖ ∧ ‖modularLambdaH τ‖ ≤ 24*t
  constructor <;> linarith

end NoWanderingDomains

#print axioms NoWanderingDomains.goldberg_cyclicB_holomorphic
#print axioms NoWanderingDomains.goldberg_cyclicB_deriv_zero
#print axioms NoWanderingDomains.goldberg_cyclicB_nonzero
#print axioms NoWanderingDomains.goldberg_cyclicB_one_iff
#print axioms NoWanderingDomains.goldberg_cusp_inversion
#print axioms NoWanderingDomains.goldberg_lambda_cusp_norm_bounds
#print axioms NoWanderingDomains.montel_caratheodory_sphere
#print axioms NoWanderingDomains.modularLambdaHRestrict_isCoveringMapOn
#print axioms NoWanderingDomains.pseudoDist_schwarzPick
#print axioms NoWanderingDomains.exists_log_of_ball_of_ne_zero
#print axioms NoWanderingDomains.modularLambdaH_cusp_qParam
#print axioms NoWanderingDomains.modularLambdaH_norm_sub_lead_le_of_im_ge_one
