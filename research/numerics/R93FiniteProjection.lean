import R90CauchyProjection
import Goldberg.R93LaurentEvaluation
import Goldberg.R90CauchyBudget

namespace Goldberg.ShortG1
open Complex Metric Set NoWanderingDomains
open scoped BigOperators
noncomputable section

def r93_pos (p : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ j∈Finset.range 28,p j*z^(j+1)

def r93_neg (q : ℕ → ℂ) (c z : ℂ) : ℂ :=
  c+∑ j∈Finset.range 28,q j*z^(j+1)

def r93_poly (p q : ℕ → ℂ) (c z : ℂ) : ℂ :=
  r93_pos p z+r93_neg q c z⁻¹

/-- Exact derivative of the positive part of the degree-28 polynomial
(four target modes plus eight powers of the three source modes). -/
theorem r93_pos_deriv (p : ℕ → ℂ) (w : ℂ) :
    deriv (r93_pos p) w=∑ j∈Finset.range 28,p j*((j+1:ℕ):ℂ)*w^j := by
  have hd : HasDerivAt (r93_pos p)
      (∑ j∈Finset.range 28,p j*((j+1:ℕ):ℂ)*w^j) w := by
    unfold r93_pos
    apply HasDerivAt.fun_sum
    intro j hj
    simpa [mul_assoc] using (hasDerivAt_pow (j+1) w).const_mul (p j)
  exact hd.deriv

theorem r93_pos_diff (p : ℕ → ℂ) : Differentiable ℂ (r93_pos p) := by
  unfold r93_pos
  fun_prop

theorem r93_neg_diff (q : ℕ → ℂ) (c : ℂ) : Differentiable ℂ (r93_neg q c) := by
  unfold r93_neg
  fun_prop

theorem r93_poly_cont (p q : ℕ → ℂ) (c : ℂ) :
    ContinuousOn (r93_poly p q c) (sphere (0:ℂ) 1) := by
  apply (r93_pos_diff p).continuous.continuousOn.add
  apply (r93_neg_diff q c).continuous.comp_continuousOn
  apply continuousOn_id.inv₀
  intro z hz
  have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
  exact norm_ne_zero_iff.mp (by rw [hn]; norm_num)

theorem r93_poly_projection (p q : ℕ → ℂ) (c : ℂ) (s : ℝ) (w : ℂ)
    (hw : w∈ball (0:ℂ) 1) :
    Real.circleAverage (fun z => r90_kernel s w z*r93_poly p q c z) 0 1 =
      (s:ℂ)*(∑ j∈Finset.range 28,p j*((j+1:ℕ):ℂ)*w^j) := by
  rw [r90_log_derivative_projection (r93_poly p q c) (r93_pos p) (r93_neg q c)
    (r93_pos_diff p).differentiableOn (r93_neg_diff q c).differentiableOn
    (r93_poly_cont p q c) (fun z hz => rfl) s w hw, r93_pos_deriv]

/-- Every coefficient after the sixth has at most the seventh
derivative weight. A finite polynomial needs no infinite tail bound. -/
theorem r93_tail_weight (n : ℕ) :
    ((n+7:ℕ):ℝ)*(159688/1000000:ℝ)^(n+7)≤
      7*(159688/1000000:ℝ)^7 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have h := r48_weight_step (n+7) (by omega)
      have he : n+1+7=n+7+1 := by omega
      rw [he]
      exact h.trans ih

theorem r93_finite_tail (p : ℕ → ℂ)
    (hp : (∑ j∈Finset.range 22,‖p (j+6)‖)≤18) :
    (∑ j∈Finset.range 22,‖p (j+6)‖*((j+7:ℕ):ℝ)*(159688/1000000:ℝ)^(j+7))
      ≤18*7*(159688/1000000:ℝ)^7 := by
  calc
    _ ≤ ∑ j∈Finset.range 22,‖p (j+6)‖*(7*(159688/1000000:ℝ)^7) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (r93_tail_weight j) (norm_nonneg _)
    _ = (∑ j∈Finset.range 22,‖p (j+6)‖)*(7*(159688/1000000:ℝ)^7) := by
      rw [Finset.sum_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hp (show 0≤7*(159688/1000000:ℝ)^7 by positivity)
      linarith only [h]

/-- With the already established .533 uniform residual bound and
the polynomial coefficient mass 18, the finite-tail estimate gives
an even smaller total error allowance. -/
theorem r93_finite_budget :
    (533/1000:ℝ)*(159688/1000000)/(1-(159688/1000000:ℝ)^2)+
      18*7*(159688/1000000:ℝ)^7 < 878/10000 := by
  norm_num

end
end Goldberg.ShortG1

#print axioms Goldberg.ShortG1.r93_pos_deriv
#print axioms Goldberg.ShortG1.r93_pos_diff
#print axioms Goldberg.ShortG1.r93_neg_diff
#print axioms Goldberg.ShortG1.r93_poly_cont
#print axioms Goldberg.ShortG1.r93_poly_projection
#print axioms Goldberg.ShortG1.r93_tail_weight
#print axioms Goldberg.ShortG1.r93_finite_tail
#print axioms Goldberg.ShortG1.r93_finite_budget
