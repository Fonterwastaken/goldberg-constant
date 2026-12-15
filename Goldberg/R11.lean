import Goldberg.R9

namespace Goldberg
noncomputable section

/-- Scalar margin estimate for the multiplicative deformation.
The complex triangle inequality and Rouché argument are not formalized here. -/
theorem multiplicative_margin (delta t M x y : ℝ)
    (hd : 0 < delta) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hx : delta ≤ x) (hy : y ≤ x+1)
    (hsmall : t*M*(delta+1) < delta) :
    t*M*y < x := by
  have htm : 0 ≤ t*M := mul_nonneg ht hM
  have h1 : t*M < 1 := by
    by_contra hn
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt hn) (show 0 ≤ delta+1 by linarith)
    linarith
  have h2 := mul_le_mul_of_nonneg_left hy htm
  have h3 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h1.le)
  nlinarith only [hsmall, h2, h3]

/-- For two active equal-radius points which are not antipodal, their sum
strictly separates both points from zero. Coordinates in the real plane. -/
theorem two_active_separator (x y u v r : ℝ)
    (hp : x^2+y^2 = r^2) (hq : u^2+v^2 = r^2)
    (hn : (x+u)^2+(y+v)^2 > 0) :
    0 < x*(x+u)+y*(y+v) ∧ 0 < u*(x+u)+v*(y+v) := by
  constructor <;> nlinarith only [hp, hq, hn]

/-- A singleton active point of positive radius admits a separating direction. -/
theorem singleton_active_separator (x y r : ℝ)
    (hr : 0 < r) (hp : x^2+y^2 = r^2) : 0 < x*x+y*y := by
  have h := mul_pos hr hr
  nlinarith only [hp, h]

/-- The arithmetic reduction: a strict uniform contraction is not alone
enough; this stronger numerical inequality implies the length cutoff. -/
theorem length_cutoff_of_contraction (L T theta ell : ℝ)
    (ht : 0 ≤ theta) (hgap : theta*T < L) (himage : L ≤ theta*ell) :
    T < ell := by
  by_contra hn
  have h := mul_le_mul_of_nonneg_left (le_of_not_gt hn) ht
  linarith

end
end Goldberg
#print axioms Goldberg.multiplicative_margin
#print axioms Goldberg.two_active_separator
#print axioms Goldberg.singleton_active_separator
#print axioms Goldberg.length_cutoff_of_contraction
