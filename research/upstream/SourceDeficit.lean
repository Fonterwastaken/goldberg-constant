import RealFourierHeight
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace NoWanderingDomains
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

/-- Nonzero integer Fourier modes annihilate a constant exactly. -/
theorem r62_phase_integral_zero (n : ℤ) (hn : n≠0) :
    (∫ x in (0:ℝ)..1, r55_phase n x)=0 := by
  let c : ℂ := -(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)
  have hc : c≠0 := by
    dsimp [c]
    exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hn))
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  have he : Complex.exp c=1 := by
    dsimp [c]
    rw [show -(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)=
      ((-n:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast; ring]
    rw [Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
  change (∫ x in (0:ℝ)..1,Complex.exp (c*(x:ℂ)))=0
  rw [integral_exp_mul_complex hc]
  simp [he]

/-- The nonzero modes of a nonnegative function are bounded by its
mean, with no bound on its pointwise supremum. -/
theorem r62_nonnegative_coeff (v : ℝ → ℝ)
    (hv : ∀ x∈Icc (0:ℝ) 1,0≤v x) (n : ℤ) :
    ‖r55_coeff (fun x => (v x:ℂ)) n‖≤∫ x in (0:ℝ)..1,v x := by
  unfold r55_coeff
  refine (intervalIntegral.norm_integral_le_integral_norm
    (f := fun x : ℝ => (v x:ℂ)*r55_phase n x) (by norm_num)).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro x hx
  rw [norm_mul,r55_phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (hv x (by simpa [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using hx))

/-- If a real function has mean zero and only a one-sided upper
bound, its nonzero modes are still bounded by that upper bound.
This is the actual Fourier deficit estimate, not a uniform
two-sided bound on the boundary values. -/
theorem r62_upper_deficit (v : ℝ → ℝ) (hc : Continuous v)
    (C : ℝ) (hup : ∀ x∈Icc (0:ℝ) 1,v x≤C)
    (hmean : (∫ x in (0:ℝ)..1,v x)=0)
    (n : ℤ) (hn : n≠0) :
    ‖r55_coeff (fun x => (v x:ℂ)) n‖≤C := by
  let d : ℝ → ℝ := fun x => C-v x
  have hd : ∀ x∈Icc (0:ℝ) 1,0≤d x := fun x hx => sub_nonneg.mpr (hup x hx)
  have hm : (∫ x in (0:ℝ)..1,d x)=C := by
    dsimp [d]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),hmean]
    simp
  have hb := r62_nonnegative_coeff d hd n
  rw [hm] at hb
  have hp : Continuous (r55_phase n) := by unfold r55_phase; fun_prop
  have hcv : Continuous (fun x : ℝ => (v x:ℂ)*r55_phase n x) :=
    (Complex.continuous_ofReal.comp hc).mul hp
  have hcc : Continuous (fun x : ℝ => (C:ℂ)*r55_phase n x) := continuous_const.mul hp
  have he : r55_coeff (fun x => (d x:ℂ)) n =
      -r55_coeff (fun x => (v x:ℂ)) n := by
    unfold r55_coeff
    simp only [d,Complex.ofReal_sub,sub_mul]
    rw [intervalIntegral.integral_sub (hcc.intervalIntegrable _ _)
      (hcv.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      r62_phase_integral_zero n hn,mul_zero,zero_sub]
  rwa [he,norm_neg] at hb

/-- Exact two-height solution for complex coefficients (no assumption
that the coefficients are real). q=exp(-2*pi*n*y). Equations are
multiplied by q to avoid division by a small number. -/
theorem r62_complex_height_bounds (q : ℝ) (A B P M : ℂ)
    (hq0 : 0<q) (hq1 : q<1)
    (hp : (q:ℂ)^2*A+B=2*(q:ℂ)*P)
    (hm : A+(q:ℂ)^2*B=2*(q:ℂ)*M) :
    ‖A‖≤2*(q*‖M‖+q^3*‖P‖)/(1-q^4) ∧
    ‖B‖≤2*(q*‖P‖+q^3*‖M‖)/(1-q^4) := by
  have hden : 0<1-q^4 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hq1 hq0.le (n := 4) (by decide))
  have hd : (1:ℂ)-(q:ℂ)^4≠0 := by
    exact_mod_cast hden.ne'
  have heA : A*((1:ℂ)-(q:ℂ)^4)=2*(q:ℂ)*M-2*(q:ℂ)^3*P := by
    linear_combination hm-(q:ℂ)^2*hp
  have heB : B*((1:ℂ)-(q:ℂ)^4)=2*(q:ℂ)*P-2*(q:ℂ)^3*M := by
    linear_combination hp-(q:ℂ)^2*hm
  have hn : ‖(1:ℂ)-(q:ℂ)^4‖=1-q^4 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hden]
  have hscale : ‖(q:ℂ)‖=q := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0]
  have htwo : ‖(2:ℂ)‖=2 := by norm_num
  have hbound (X Y Z : ℂ)
      (he : X*((1:ℂ)-(q:ℂ)^4)=2*(q:ℂ)*Y-2*(q:ℂ)^3*Z) :
      ‖X‖≤2*(q*‖Y‖+q^3*‖Z‖)/(1-q^4) := by
    have hh := congrArg (fun z : ℂ => ‖z‖) he
    rw [norm_mul,hn] at hh
    apply (le_div_iff₀ hden).2
    rw [hh]
    have h := norm_sub_le (2*(q:ℂ)*Y) (2*(q:ℂ)^3*Z)
    simp only [norm_mul,norm_pow,htwo,hscale] at h
    linarith only [h]
  exact ⟨hbound A M P heA,hbound B P M heB⟩

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r62_phase_integral_zero
#print axioms NoWanderingDomains.r62_nonnegative_coeff
#print axioms NoWanderingDomains.r62_upper_deficit
#print axioms NoWanderingDomains.r62_complex_height_bounds
