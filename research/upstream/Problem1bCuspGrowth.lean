import Problem1bModular

/- Explicit logarithmic growth of the actual modular function at its
   pole cusp. No series-to-lambda identification or free function is used. -/
namespace NoWanderingDomains
open Complex Metric Set

/-- Two-sided logarithmic cusp bounds, uniform in the real part of the
    transformed upper-half-plane parameter. -/
theorem goldberg_cusp_log_bounds {τ : ℂ} (hτ : 0 < τ.im)
    (hY : 1 ≤ (-1/τ).im) (hsmall : Real.exp (-Real.pi*(-1/τ).im) ≤ 1/512) :
    Real.pi*(-1/τ).im - Real.log 24 ≤
      Real.log ‖goldbergCyclicB (Function.Periodic.qParam 2 (τ+1))‖ ∧
    Real.log ‖goldbergCyclicB (Function.Periodic.qParam 2 (τ+1))‖ ≤
      Real.pi*(-1/τ).im - Real.log 8 := by
  let Y := (-1/τ).im
  let t := Real.exp (-Real.pi*Y)
  let L := modularLambdaH (-1/τ)
  have ht : 0 < t := Real.exp_pos _
  have ⟨hl,hu⟩ := goldberg_lambda_cusp_norm_bounds hY hsmall
  change 8*t ≤ ‖L‖ at hl
  change ‖L‖ ≤ 24*t at hu
  have hL : 0 < ‖L‖ := lt_of_lt_of_le (mul_pos (by norm_num) ht) hl
  have hB : goldbergCyclicB (Function.Periodic.qParam 2 (τ+1)) = L⁻¹ := by
    unfold goldbergCyclicB
    rw [modularLambdaH_cusp_qParam]
    exact goldberg_cusp_inversion hτ
  have hloglo := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 8) ht) hl
  have hloghi := Real.log_le_log hL hu
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) ht.ne'] at hloglo
  rw [Real.log_mul (by norm_num : (24 : ℝ) ≠ 0) ht.ne'] at hloghi
  have hlogt : Real.log t = -Real.pi*Y := Real.log_exp _
  rw [hlogt] at hloglo hloghi
  rw [hB,norm_inv,Real.log_inv]
  change Real.pi*Y-Real.log 24 ≤ -Real.log ‖L‖ ∧
    -Real.log ‖L‖ ≤ Real.pi*Y-Real.log 8
  constructor <;> linarith

theorem goldberg_im_radial_inversion (y : ℝ) (hy : 0 < y) :
    (-1/((y : ℂ)*Complex.I)).im = 1/y := by
  have hny : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have he : (-1:ℂ)/((y:ℂ)*Complex.I) = Complex.I/(y:ℂ) := by
    apply (div_eq_div_iff (mul_ne_zero hny Complex.I_ne_zero) hny).mpr
    calc
      (-1:ℂ)*(y:ℂ) = (y:ℂ)*(Complex.I*Complex.I) := by simp [Complex.I_mul_I]
      _ = Complex.I*((y:ℂ)*Complex.I) := by ring
  rw [he,Complex.div_ofReal_im,Complex.I_im]

theorem goldberg_radial_nome (y : ℝ) :
    Function.Periodic.qParam 2 ((y : ℂ)*Complex.I+1) =
      -(Real.exp (-Real.pi*y) : ℂ) := by
  unfold Function.Periodic.qParam
  push_cast
  have he : 2*(Real.pi:ℂ)*Complex.I*((y:ℂ)*Complex.I+1)/2 =
      (-(Real.pi:ℂ)*(y:ℂ))+(Real.pi:ℂ)*Complex.I := by
    ring_nf
    simp [Complex.I_sq] <;> ring
  have hc : (-(Real.pi:ℂ)*(y:ℂ)) = ((-Real.pi*y:ℝ):ℂ) := by push_cast; ring
  rw [he,hc,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one,← Complex.ofReal_exp]

/-- Sharp radial coefficient bounds for the concrete cyclic cover. -/
theorem goldberg_radial_log_bounds (y : ℝ) (hy : 0 < y)
    (hY : 1 ≤ 1/y) (hs : Real.exp (-Real.pi*(1/y)) ≤ 1/512) :
    Real.pi/y - Real.log 24 ≤
      Real.log ‖goldbergCyclicB (-(Real.exp (-Real.pi*y) : ℂ))‖ ∧
    Real.log ‖goldbergCyclicB (-(Real.exp (-Real.pi*y) : ℂ))‖ ≤
      Real.pi/y - Real.log 8 := by
  have him : 0 < ((y : ℂ)*Complex.I).im := by simpa [Complex.mul_im] using hy
  have hInv := goldberg_im_radial_inversion y hy
  have h := goldberg_cusp_log_bounds him (by rwa [hInv]) (by rwa [hInv])
  rw [hInv,goldberg_radial_nome] at h
  simpa [div_eq_mul_inv] using h

/-- Epsilon-form of the exact leading radial coefficient, proved for the
    genuine modular function rather than an abstract majorant. -/
theorem goldberg_radial_log_limit :
    ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ y : ℝ, 0 < y → y < d →
      |y * Real.log ‖goldbergCyclicB (-(Real.exp (-Real.pi*y) : ℂ))‖ - Real.pi| < e := by
  intro e he
  let C := Real.log 24+Real.log 512+Real.pi+1
  have h24 : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
  have h8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have h512 : 0 ≤ Real.log 512 := Real.log_nonneg (by norm_num)
  have hC : 0 < C := by dsimp [C]; linarith [Real.pi_pos]
  let d := min 1 (min (Real.pi/C) (e/C))
  have hd : 0 < d := lt_min one_pos (lt_min (div_pos Real.pi_pos hC) (div_pos he hC))
  refine ⟨d,hd,?_⟩
  intro y hy hyd
  have hy1 : y < 1 := hyd.trans_le (min_le_left _ _)
  have hyP : y < Real.pi/C := hyd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyE : y < e/C := hyd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hYP : C < Real.pi/y := by
    apply (lt_div_iff₀ hy).mpr
    have hh := (lt_div_iff₀ hC).mp hyP
    simpa [mul_comm] using hh
  have hY : 1 ≤ 1/y := (le_div_iff₀ hy).mpr (by linarith)
  have hs : Real.exp (-Real.pi*(1/y)) ≤ 1/512 := by
    rw [show -Real.pi*(1/y) = -(Real.pi/y) by ring]
    have hle : -(Real.pi/y) ≤ -Real.log 512 := by dsimp [C] at hYP; linarith [Real.pi_pos]
    calc
      Real.exp (-(Real.pi/y)) ≤ Real.exp (-Real.log 512) := Real.exp_le_exp.mpr hle
      _ = 1/512 := by simp [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<512),one_div]
  obtain ⟨hl,hu⟩ := goldberg_radial_log_bounds y hy hY hs
  have hl' := mul_le_mul_of_nonneg_left hl hy.le
  have hu' := mul_le_mul_of_nonneg_left hu hy.le
  have hπ : y*(Real.pi/y)=Real.pi := by field_simp [hy.ne'] <;> ring
  rw [mul_sub,hπ] at hl' hu'
  have hE := (lt_div_iff₀ hC).mp hyE
  have hsmall : y*Real.log 24 < e := by
    have hh : Real.log 24 ≤ C := by dsimp [C]; linarith [Real.pi_pos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh hy.le) hE
  apply abs_lt.mpr
  constructor
  · linarith
  · linarith [mul_nonneg hy.le h8]

end NoWanderingDomains

#print axioms NoWanderingDomains.goldberg_cusp_log_bounds
#print axioms NoWanderingDomains.goldberg_radial_log_bounds
#print axioms NoWanderingDomains.goldberg_radial_log_limit
