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

/-- Apply the exact polynomial projection and its finite tail to an
actual continuous boundary logarithm. The uniform approximation and
coefficient mass are the remaining analytic input, not a hypothesized
bound on the resulting derivative. -/
theorem r94_projection_majorization_general (g : ℂ → ℂ) (p q : ℕ → ℂ) (c : ℂ)
    (s C E : ℝ) (w : ℂ)
    (hC : 0≤C)
    (hbudget : C*(159688/1000000)/(1-(159688/1000000:ℝ)^2)+18*7*(159688/1000000:ℝ)^7≤E)
    (hs : 0≤s) (hsR : s≤159688/1000000)
    (hw : ‖w‖≤159688/1000000)
    (hg : ContinuousOn g (sphere (0:ℂ) 1))
    (herr : ∀ z∈sphere (0:ℂ) 1,‖g z-r93_poly p q c z‖≤C)
    (hp : (∑ j∈Finset.range 22,‖p (j+6)‖)≤18) :
    ‖Real.circleAverage (fun z => r90_kernel s w z*g z) 0 1‖≤
      (∑ j∈Finset.range 6,‖p j‖*((j+1:ℕ):ℝ)*(159688/1000000:ℝ)^(j+1))
        +E := by
  let R : ℝ := 159688/1000000
  have hR : 0≤R := by norm_num [R]
  have hR1 : R<1 := by norm_num [R]
  have hw1 : ‖w‖<1 := hw.trans_lt hR1
  have hwb : w∈ball (0:ℂ) 1 := by simpa [mem_ball,dist_zero_right] using hw1
  let P := r93_poly p q c
  let e : ℂ → ℂ := fun z => g z-P z
  have hP := r93_poly_cont p q c
  have he : ContinuousOn e (sphere (0:ℂ) 1) := hg.sub hP
  have herr' : ∀ z∈sphere (0:ℂ) 1,‖e z‖≤(C:ℝ) := herr
  have hb := r90_project_error e s C w hs hC hw1 he herr'
  have hratio : s/(1-‖w‖^2)≤R/(1-R^2) := by
    have hden : 0<1-R^2 := by nlinarith only [hR,hR1]
    have hden' : 0<1-‖w‖^2 := by nlinarith [norm_nonneg w]
    have hsq := pow_le_pow_left₀ (norm_nonneg w) hw 2
    exact (div_le_div_of_nonneg_right hsR hden'.le).trans
      (div_le_div_of_nonneg_left hR hden (by linarith only [hsq]))
  have hErr : ‖Real.circleAverage (fun z => r90_kernel s w z*e z) 0 1‖≤
      (C:ℝ)*R/(1-R^2) := by
    have h := mul_le_mul_of_nonneg_left hratio hC
    exact hb.trans (by simpa [mul_div_assoc] using h)
  have hk : ContinuousOn (r90_kernel s w) (sphere (0:ℂ) 1) := by
    unfold r90_kernel
    apply (continuous_const.mul continuous_id).continuousOn.div
      ((continuous_id.sub continuous_const).pow 2).continuousOn
    intro z hz
    apply pow_ne_zero
    apply sub_ne_zero.mpr
    intro h
    have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
    rw [h] at hn
    linarith
  have hsplit : Real.circleAverage (fun z => r90_kernel s w z*g z) 0 1 =
      Real.circleAverage (fun z => r90_kernel s w z*P z) 0 1+
      Real.circleAverage (fun z => r90_kernel s w z*e z) 0 1 := by
    rw [← Real.circleAverage_fun_add ((hk.mul hP).circleIntegrable (by norm_num))
      ((hk.mul he).circleIntegrable (by norm_num))]
    apply Real.circleAverage_congr_sphere
    intro z hz
    dsimp [e]
    ring
  have hpoly : ‖Real.circleAverage (fun z => r90_kernel s w z*P z) 0 1‖≤
      ∑ j∈Finset.range 28,‖p j‖*((j+1:ℕ):ℝ)*R^(j+1) := by
    rw [show P=r93_poly p q c by rfl,r93_poly_projection p q c s w hwb,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
    calc
      _ ≤ s*(∑ j∈Finset.range 28,‖p j*((j+1:ℕ):ℂ)*w^j‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hs
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        have hpow := pow_le_pow_left₀ (norm_nonneg w) hw j
        have hprod := mul_le_mul hsR hpow (pow_nonneg (norm_nonneg w) _) hR
        have hh := mul_le_mul_of_nonneg_left hprod
          (show 0≤‖p j‖*((j+1:ℕ):ℝ) by positivity)
        simp only [norm_mul,norm_pow,Complex.norm_natCast,pow_succ] at *
        nlinarith only [hh]
  have hTail := r93_finite_tail p hp
  have hsum : (∑ j∈Finset.range 28,‖p j‖*((j+1:ℕ):ℝ)*R^(j+1)) =
      (∑ j∈Finset.range 6,‖p j‖*((j+1:ℕ):ℝ)*R^(j+1))+
      (∑ j∈Finset.range 22,‖p (j+6)‖*((j+7:ℕ):ℝ)*R^(j+7)) := by
    rw [show (28:ℕ)=6+22 by decide,Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [show 6+j=j+6 by omega,show j+6+1=j+7 by omega]
  have hbgt := hbudget
  rw [hsplit]
  have htri := norm_add_le
    (Real.circleAverage (fun z => r90_kernel s w z*P z) 0 1)
    (Real.circleAverage (fun z => r90_kernel s w z*e z) 0 1)
  rw [hsum] at hpoly
  dsimp [R] at hErr hpoly
  linarith only [htri,hErr,hpoly,hTail,hbgt]


theorem r93_projection_majorization (g : ℂ → ℂ) (p q : ℕ → ℂ) (c : ℂ)
    (s : ℝ) (w : ℂ)
    (hs : 0≤s) (hsR : s≤159688/1000000)
    (hw : ‖w‖≤159688/1000000)
    (hg : ContinuousOn g (sphere (0:ℂ) 1))
    (herr : ∀ z∈sphere (0:ℂ) 1,‖g z-r93_poly p q c z‖≤533/1000)
    (hp : (∑ j∈Finset.range 22,‖p (j+6)‖)≤18) :
    ‖Real.circleAverage (fun z => r90_kernel s w z*g z) 0 1‖≤
      (∑ j∈Finset.range 6,‖p j‖*((j+1:ℕ):ℝ)*(159688/1000000:ℝ)^(j+1))
        +878/10000 := by
  exact r94_projection_majorization_general g p q c s (533/1000) (878/10000) w
    (by norm_num) r93_finite_budget.le hs hsR hw hg herr hp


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

#print axioms Goldberg.ShortG1.r93_projection_majorization

#print axioms Goldberg.ShortG1.r94_projection_majorization_general
