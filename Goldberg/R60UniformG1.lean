import Goldberg.R48Certificate
import Goldberg.R47ShortAssembly

namespace Goldberg
namespace ShortG1
noncomputable section

/-- Revised uniform (rather than Wiener) error budget for the
existing four-box table. Exact scalar comparison, no analytic input
is asserted. -/
theorem r60_uniform_tail :
    (473/1000:ℝ)*(159688/1000000)/(1-159688/1000000)^2+
      30*(159688/1000000:ℝ)^7*(7-6*(159688/1000000))/(1-159688/1000000)^2
    < 10765/100000 := by
  norm_num

theorem r60_old_table_max (i : Fin 4) :
    upper (boxU.getD i.val []) (boxA.getD i.val []) ≤ 789012631 := by
  fin_cases i
  · rw [short_box0]
  · rw [short_box1]; decide
  · rw [short_box2]; decide
  · rw [short_box3]; decide

/-- Reuse the already checked integer table without generating
another recurrence. The only change is the justified larger error
allowance. The actual coefficient boxes and analytic majorization
remain hypotheses. -/
theorem r60_uniform_four_box (i : Fin 4) (x e : ℝ)
    (U : ℤ → ℂ) (D : ℕ → ℕ → ℂ) (A : ℕ → ℂ)
    (hU : ∀ j, ‖U j‖*(S:ℝ)≤(getU (boxU.getD i.val []) j:ℝ))
    (hD : ∀ k∈Finset.range 8, ∀ n∈Finset.range 9,
      ‖D (k+1) n‖*(S:ℝ)≤(((boxA.getD i.val []).getD n 0*((n:ℤ)-4).natAbs^(k+1):ℕ):ℝ))
    (hA : ∀ j∈Finset.range 4, ‖A (j+1)‖*(S:ℝ)≤((boxA.getD i.val []).getD (j+5) 0:ℝ))
    (he : e≤10765/100000)
    (hx : x≤finiteMajor U D A e) : x < (82/100:ℝ) := by
  let e' : ℝ := e-3065/100000
  have he' : e'*(S:ℝ)≤77000000 := by
    dsimp [e']
    norm_num [S]
    linarith only [he]
  have hshift : finiteMajor U D A e = finiteMajor U D A e'+3065/100000 := by
    unfold finiteMajor baseMajor
    dsimp [e']
    ring
  have hh := r48_finite_majorization (boxU.getD i.val []) (boxA.getD i.val [])
    U D A e' hU hD hA he'
  have hu : (upper (boxU.getD i.val []) (boxA.getD i.val []):ℝ)≤789012631 := by
    exact_mod_cast r60_old_table_max i
  have hcap := hh.trans hu
  rw [show (S:ℝ)=(1000000000:ℝ) by norm_num [S]] at hcap
  rw [hshift] at hx
  linarith only [hcap,hx]

end
end ShortG1

/-- A weaker genuine derivative bound would suffice for the exact
stationary critical-point data already used in the original model. -/
theorem r60_stationary_uniform_impossible (w : G1StationaryData)
    (hr : w.r≤(51/2000:ℝ))
    (h : (51/2000:ℝ)*‖deriv w.H w.d/w.H w.d‖<(82/100:ℝ)) : False := by
  have hp := r16_critical_product w.H w.a w.b w.d w.H_diff w.critical
  have he := r16_critical_log_algebra (w.d-w.a) (w.d-w.b) (w.H w.d)
    (deriv w.H w.d) w.da_ne w.db_ne w.H_ne hp
  have heq : ‖deriv w.H w.d/w.H w.d‖=‖1/(w.d-w.a)+1/(w.d-w.b)‖ := by
    rw [he,norm_neg]
  have hl := w.stationary_gap
  rw [← heq] at hl
  have hh := mul_le_mul_of_nonneg_right hr (norm_nonneg (deriv w.H w.d/w.H w.d))
  linarith only [h,hl,hh]

end Goldberg

#print axioms Goldberg.ShortG1.r60_uniform_tail
#print axioms Goldberg.ShortG1.r60_old_table_max
#print axioms Goldberg.ShortG1.r60_uniform_four_box
#print axioms Goldberg.r60_stationary_uniform_impossible

namespace Goldberg
namespace ShortG1
noncomputable section

/-- Scalar bound for the squared L2 norm of the derivative projection
weights. The actual Bessel inequality for the analytic error is a
separate obligation. -/
theorem r55s_bessel_weight_square :
    (159688/1000000:ℝ)^2*(1+(159688/1000000:ℝ)^2)/
      (1-(159688/1000000:ℝ)^2)^3 < (17/100:ℝ)^2 := by
  norm_num

/-- Bessel error allowance and the unchanged polynomial tail. -/
theorem r55s_bessel_tail :
    (473/1000:ℝ)*(17/100)+
      30*(159688/1000000:ℝ)^7*(7-6*(159688/1000000))/(1-159688/1000000)^2
    < 811/10000 := by
  norm_num

/-- Reuse the original four-box table with the improved error
allowance. This restores the original strict 4/5 interface without
assuming an absolute sum bound for all error coefficients. -/
theorem r55s_bessel_four_box (i : Fin 4) (x e : ℝ)
    (U : ℤ → ℂ) (D : ℕ → ℕ → ℂ) (A : ℕ → ℂ)
    (hU : ∀ j, ‖U j‖*(S:ℝ)≤(getU (boxU.getD i.val []) j:ℝ))
    (hD : ∀ k∈Finset.range 8, ∀ n∈Finset.range 9,
      ‖D (k+1) n‖*(S:ℝ)≤(((boxA.getD i.val []).getD n 0*((n:ℤ)-4).natAbs^(k+1):ℕ):ℝ))
    (hA : ∀ j∈Finset.range 4, ‖A (j+1)‖*(S:ℝ)≤((boxA.getD i.val []).getD (j+5) 0:ℝ))
    (he : e≤811/10000)
    (hx : x≤finiteMajor U D A e) : x < (794/1000:ℝ) := by
  let e' : ℝ := e-41/10000
  have he' : e'*(S:ℝ)≤77000000 := by
    dsimp [e']
    norm_num [S]
    linarith only [he]
  have hshift : finiteMajor U D A e = finiteMajor U D A e'+41/10000 := by
    unfold finiteMajor baseMajor
    dsimp [e']
    ring
  have hh := r48_finite_majorization (boxU.getD i.val []) (boxA.getD i.val [])
    U D A e' hU hD hA he'
  have hu : (upper (boxU.getD i.val []) (boxA.getD i.val []):ℝ)≤789012631 := by
    exact_mod_cast r60_old_table_max i
  have hcap := hh.trans hu
  rw [show (S:ℝ)=(1000000000:ℝ) by norm_num [S]] at hcap
  rw [hshift] at hx
  linarith only [hcap,hx]

end
end ShortG1
end Goldberg

#print axioms Goldberg.ShortG1.r55s_bessel_weight_square
#print axioms Goldberg.ShortG1.r55s_bessel_tail
#print axioms Goldberg.ShortG1.r55s_bessel_four_box
