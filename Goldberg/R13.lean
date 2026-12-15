import Goldberg.R12

namespace Goldberg
noncomputable section

/-- Finite weighted variance identity: the algebra behind the Clark-measure
deficit. The representation by a probability measure is an analytic input. -/
theorem weighted_variance_three (a b c x y z u v w : ℝ)
    (hs : a+b+c = 1) :
    a*(x^2+u^2)+b*(y^2+v^2)+c*(z^2+w^2) -
      ((a*x+b*y+c*z)^2+(a*u+b*v+c*w)^2) =
    a*b*((x-y)^2+(u-v)^2)+a*c*((x-z)^2+(u-w)^2)+
      b*c*((y-z)^2+(v-w)^2) := by
  calc
    _ = a*b*((x-y)^2+(u-v)^2)+a*c*((x-z)^2+(u-w)^2)+
        b*c*((y-z)^2+(v-w)^2) +
        (1-(a+b+c))*(a*(x^2+u^2)+b*(y^2+v^2)+c*(z^2+w^2)) := by ring
    _ = _ := by rw [hs]; ring

/-- Numerator of the two-point reciprocal inequality. -/
theorem reciprocal_gap_numerator (x y : ℝ) : 4*x*y ≤ (x+y)^2 := by
  nlinarith [sq_nonneg (x-y)]

/-- A uniform derivative bound of 0.9755 suffices for the G8 length gate.
The geometric estimate supplying that bound is not asserted here. -/
theorem g8_theta_suffices (ell d : ℝ) (hd0 : 0 ≤ d)
    (hd : d ≤ (1951/2000 : ℝ))
    (himage : (4584863339/10^9 : ℝ) ≤ d*ell) :
    (47/10 : ℝ) < ell := by
  by_contra! h
  have hm := mul_le_mul_of_nonneg_left h hd0
  have hm2 := mul_le_mul_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 47/10)
  nlinarith only [himage, hm, hm2]

/-- Numerical implication of a squared derivative deficit. -/
theorem g8_pair_deficit_numeric (d E : ℝ)
    (hdef : d^2 ≤ 1-E) (hE : (1/20 : ℝ) < E) :
    d < (1951/2000 : ℝ) := by
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1951/2000) h 2
  nlinarith only [hh, hdef, hE]

/-- Arithmetic core of the A-cusp height estimate. -/
theorem cusp_height_A (c h e : ℝ) (hc : 16 ≤ c^2)
    (hhc : h^2*c^2 ≤ 24) (he : e^2 ≤ 2) :
    (h*e)^2 ≤ 3 := by
  have h16 := mul_le_mul_of_nonneg_left hc (sq_nonneg h)
  have hh : h^2 ≤ 3/2 := by nlinarith only [h16, hhc]
  have h1 := mul_le_mul_of_nonneg_right hh (sq_nonneg e)
  have h2 := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3/2)
  calc
    (h*e)^2 = h^2*e^2 := by ring
    _ ≤ (3/2)*e^2 := h1
    _ ≤ 3 := by linarith only [h2]

end
end Goldberg
#print axioms Goldberg.weighted_variance_three
#print axioms Goldberg.reciprocal_gap_numerator
#print axioms Goldberg.g8_theta_suffices
#print axioms Goldberg.g8_pair_deficit_numeric
#print axioms Goldberg.cusp_height_A
