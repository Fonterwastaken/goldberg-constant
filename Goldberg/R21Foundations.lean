import Goldberg.R20Blaschke

namespace Goldberg
noncomputable section

/-- Two-point support: numerator identity for the weighted Cauchy transform. -/
theorem r21_two_numerator (x y l m t : ℂ)
    (hs : l+m=1) (hm : l*x+m*y=0) :
    l*(1-t*y)+m*(1-t*x)=1-t*(x+y) := by
  calc
    _ = (l+m)*(1-t*(x+y))+t*(l*x+m*y) := by ring
    _ = _ := by rw [hs,hm]; ring

/-- Three-point support: the second coefficient vanishes because
the points have modulus one and the first moment vanishes in both
the conjugated and unconjugated coordinates. -/
theorem r21_three_pair_moment (u v w l m n : ℂ)
    (hu : star u*u=1) (hv : star v*v=1) (hw : star w*w=1)
    (hm : l*u+m*v+n*w=0) :
    l*star v*star w + m*star u*star w + n*star u*star v=0 := by
  calc
    _ = l*(star u*u)*star v*star w +
        m*(star v*v)*star u*star w + n*(star w*w)*star u*star v := by
          rw [hu,hv,hw]; ring
    _ = (star u*star v*star w)*(l*u+m*v+n*w) := by ring
    _ = 0 := by rw [hm,mul_zero]

theorem r21_three_numerator (x y z l m n t : ℂ)
    (hs : l+m+n=1) (hm : l*x+m*y+n*z=0)
    (hp : l*y*z+m*x*z+n*x*y=0) :
    l*(1-t*y)*(1-t*z)+m*(1-t*x)*(1-t*z)+n*(1-t*x)*(1-t*y)
      = 1-t*(x+y+z) := by
  calc
    _ = (l+m+n)*(1-t*(x+y+z))+t*(l*x+m*y+n*z)+
        t^2*(l*y*z+m*x*z+n*x*y) := by ring
    _ = _ := by rw [hs,hm,hp]; ring

/-- The Blaschke numerator follows by polynomial multiplication,
rather than a classification of rational inner functions. -/
theorem r21_three_blaschke_numerator (u v w t : ℂ)
    (hu : star u*u=1) (hv : star v*v=1) (hw : star w*w=1) :
    1-t*(star u+star v+star w) -
      (1-t*star u)*(1-t*star v)*(1-t*star w)
    = (star u*star v*star w)*t^2*(t-(u+v+w)) := by
  have hp : star u*star v+star u*star w+star v*star w =
      (star u*star v*star w)*(u+v+w) := by
    calc
      _ = (star w*w)*star u*star v+
          (star v*v)*star u*star w+(star u*u)*star v*star w := by
            rw [hu,hv,hw]; ring
      _ = _ := by ring
  calc
    _ = t^3*(star u*star v*star w)-t^2*
          (star u*star v+star u*star w+star v*star w) := by ring
    _ = _ := by rw [hp]; ring

/-- Exact inversion of the two Fourier-line equations, in a form
without division by the exponential scale. P and Q are the two
observed coefficients after multiplying by the positive scale R. -/
theorem r21_fourier_inversion (a b R P Q : ℂ)
    (hp : P=a*R^2-b) (hq : Q=a-b*R^2) :
    a*(1-R^4)=Q-R^2*P ∧
    b*(1-R^4)=R^2*Q-P := by
  rw [hp,hq]
  constructor <;> ring

/-- Triangle inequality for the inverted coefficient. This is the
finite algebraic part of the strip estimate, not the Fourier theorem. -/
theorem r21_fourier_majorant (a b P Q : ℂ) (R : ℝ)
    (hR : 0 < R) (hR1 : R < 1)
    (hp : P=a*(R:ℂ)^2-b) (hq : Q=a-b*(R:ℂ)^2) :
    ‖a‖ ≤ (‖Q‖+R^2*‖P‖)/(1-R^4) ∧
    ‖b‖ ≤ (R^2*‖Q‖+‖P‖)/(1-R^4) := by
  have hpow : R^4 < 1 := by
    have h := pow_lt_pow_left₀ hR1 hR.le (n := 4) (by decide)
    simpa using h
  have hden : 0 < 1-R^4 := sub_pos.mpr hpow
  have hcast : 1-(R:ℂ)^4 = ((1-R^4:ℝ):ℂ) := by push_cast; ring
  obtain ⟨ha,hb⟩ := r21_fourier_inversion a b (R:ℂ) P Q hp hq
  have hna := congrArg (fun z : ℂ => ‖z‖) ha
  have hnb := congrArg (fun z : ℂ => ‖z‖) hb
  change ‖a*(1-(R:ℂ)^4)‖ = ‖Q-(R:ℂ)^2*P‖ at hna
  change ‖b*(1-(R:ℂ)^4)‖ = ‖(R:ℂ)^2*Q-P‖ at hnb
  rw [hcast,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hden] at hna hnb
  have h1 := norm_sub_le Q ((R:ℂ)^2*P)
  have h2 := norm_sub_le ((R:ℂ)^2*Q) P
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] at h1 h2
  exact ⟨(le_div_iff₀ hden).2 (hna.trans_le h1),
         (le_div_iff₀ hden).2 (hnb.trans_le h2)⟩

/-- Sound interval multiplication before outward rounding.
The result holds for arbitrary real endpoints, including mixed signs. -/
theorem r21_linear_interval (c x l u : ℝ) (hx : l ≤ x ∧ x ≤ u) :
    min (c*l) (c*u) ≤ c*x ∧ c*x ≤ max (c*l) (c*u) := by
  by_cases hc : 0 ≤ c
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx.1 hc),
      (mul_le_mul_of_nonneg_left hx.2 hc).trans (le_max_right _ _)⟩
  · have hc' : c ≤ 0 := le_of_lt (lt_of_not_ge hc)
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx.2 hc'),
      (mul_le_mul_of_nonpos_left hx.1 hc').trans (le_max_left _ _)⟩

theorem r21_interval_mul (x y l u a b : ℝ)
    (hx : l ≤ x ∧ x ≤ u) (hy : a ≤ y ∧ y ≤ b) :
    min (min (l*a) (l*b)) (min (u*a) (u*b)) ≤ x*y ∧
    x*y ≤ max (max (l*a) (l*b)) (max (u*a) (u*b)) := by
  have hl := r21_linear_interval l y a b hy
  have hu := r21_linear_interval u y a b hy
  have hh := r21_linear_interval y x l u hx
  rw [mul_comm y l,mul_comm y u,mul_comm y x] at hh
  exact ⟨(min_le_min hl.1 hu.1).trans hh.1,
      hh.2.trans (max_le_max hl.2 hu.2)⟩

/-- The finite-convolution estimate used at every iteration of the
Wiener-algebra certificate. Infinite-series truncation and the
coefficient enclosure remain separate analytic obligations. -/
theorem r21_convolution_majorant (s : Finset ℤ) (a b : ℤ → ℂ)
    (A B : ℤ → ℝ) (j : ℤ)
    (ha : ∀ i, ‖a i‖ ≤ A i) (hb : ∀ i, ‖b i‖ ≤ B i) :
    ‖∑ i ∈ s, a i*b (j-i)‖ ≤ ∑ i ∈ s, A i*B (j-i) := by
  calc
    _ ≤ ∑ i ∈ s, ‖a i*b (j-i)‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (ha i) (hb (j-i)) (norm_nonneg _) ((norm_nonneg _).trans (ha i))

end
end Goldberg
#print axioms Goldberg.r21_three_pair_moment
#print axioms Goldberg.r21_three_numerator
#print axioms Goldberg.r21_three_blaschke_numerator
#print axioms Goldberg.r21_fourier_majorant
#print axioms Goldberg.r21_interval_mul
#print axioms Goldberg.r21_convolution_majorant
