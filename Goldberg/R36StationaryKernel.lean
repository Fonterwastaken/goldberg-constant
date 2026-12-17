import Goldberg.R21Foundations
import Goldberg.R24Factorization

namespace Goldberg
noncomputable section

/-- A direct polynomial identity for the stationary kernel. Unlike
subtracting Cauchy transforms and cancelling t², this does not
require t ≠ 0, even as an intermediate step. -/
theorem r36_three_kernel_numerator (x y z l m n t : ℂ)
    (hs : l+m+n=1) (hm : l*x+m*y+n*z=0)
    (hp : l*y*z+m*x*z+n*x*y=0) :
    l*x^2*(1-t*y)*(1-t*z)+m*y^2*(1-t*x)*(1-t*z)+
      n*z^2*(1-t*x)*(1-t*y) =
      x*y*z*t-(x*y+x*z+y*z) := by
  linear_combination
    (x+y+z-t*(x*y+x*z+y*z)+t^2*x*y*z)*hm+
    (t*x*y*z-(x*y+x*z+y*z))*hs+hp

/-- Exact rational stationary equation for three supported marks.
The moment constraints arise from the disk automorphism variations;
the nonvanishing denominators follow from the critical point not
being a marked point. -/
theorem r36_three_kernel (u v w l m n t : ℂ)
    (hu : star u*u=1) (hv : star v*v=1) (hw : star w*w=1)
    (hs : l+m+n=1)
    (hm : l*star u+m*star v+n*star w=0)
    (hm' : l*u+m*v+n*w=0)
    (h1 : 1-t*star u≠0) (h2 : 1-t*star v≠0) (h3 : 1-t*star w≠0) :
    l*(star u)^2/(1-t*star u)+m*(star v)^2/(1-t*star v)+
      n*(star w)^2/(1-t*star w) =
    (star u*star v*star w)*(t-(u+v+w))/
      ((1-t*star u)*(1-t*star v)*(1-t*star w)) := by
  have hp := r21_three_pair_moment u v w l m n hu hv hw hm'
  have hn := r36_three_kernel_numerator (star u) (star v) (star w) l m n t hs hm hp
  have hpair : star u*star v+star u*star w+star v*star w =
      (star u*star v*star w)*(u+v+w) := by
    calc
      _ = (star w*w)*star u*star v+
          (star v*v)*star u*star w+(star u*u)*star v*star w := by
            rw [hu,hv,hw]; ring
      _ = _ := by ring
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) h3)).2
  rw [add_mul,add_mul]
  have hcancel (a b c d : ℂ) (hb : b≠0) :
      a/b*(b*c*d)=a*c*d := by
    rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hb]
  calc
    _ = l*(star u)^2*(1-t*star v)*(1-t*star w)+
        m*(star v)^2*(1-t*star u)*(1-t*star w)+
        n*(star w)^2*(1-t*star u)*(1-t*star v) := by
      rw [hcancel _ _ _ _ h1]
      rw [show (1-t*star u)*(1-t*star v)*(1-t*star w) =
        (1-t*star v)*(1-t*star u)*(1-t*star w) by ring]
      rw [hcancel _ _ _ _ h2]
      rw [show (1-t*star v)*(1-t*star u)*(1-t*star w) =
        (1-t*star w)*(1-t*star u)*(1-t*star v) by ring]
      rw [hcancel _ _ _ _ h3]
    _ = _ := by rw [hpair] at hn; linear_combination hn

/-- The full stationary cancellation at three supported points,
with t=0 included. The output is the input of r20_blaschke_inverse_gap
after rotating the singleton mark to 1. -/
theorem r36_three_stationary_cancelled (u v w l m n t : ℂ) (r : ℝ)
    (hu : star u*u=1) (hv : star v*v=1) (hw : star w*w=1)
    (hs : l+m+n=1)
    (hm : l*star u+m*star v+n*star w=0)
    (hm' : l*u+m*v+n*w=0)
    (h1 : 1-t*star u≠0) (h2 : 1-t*star v≠0) (h3 : 1-t*star w≠0)
    (h4 : 1-((r:ℂ)^2*t)*star u≠0)
    (h5 : 1-((r:ℂ)^2*t)*star v≠0)
    (h6 : 1-((r:ℂ)^2*t)*star w≠0)
    (hQ : l*(star u)^2/(1-t*star u)+m*(star v)^2/(1-t*star v)+
      n*(star w)^2/(1-t*star w) =
      (r:ℂ)^4*(l*(star u)^2/(1-((r:ℂ)^2*t)*star u)+
      m*(star v)^2/(1-((r:ℂ)^2*t)*star v)+
      n*(star w)^2/(1-((r:ℂ)^2*t)*star w))) :
    let a := u+v+w
    (t-a)*(1-(r:ℂ)^2*star a*t) -
      (r:ℂ)^4*((r:ℂ)^2*t-a)*(1-star a*t) = 0 := by
  dsimp only
  let a := u+v+w
  let η := star u*star v*star w
  let P := fun t : ℂ => (1-t*star u)*(1-t*star v)*(1-t*star w)
  have hη : η≠0 := by
    intro h
    have hu' : star u≠0 := by intro h0; rw [h0,zero_mul] at hu; exact zero_ne_one hu
    have hv' : star v≠0 := by intro h0; rw [h0,zero_mul] at hv; exact zero_ne_one hv
    have hw' : star w≠0 := by intro h0; rw [h0,zero_mul] at hw; exact zero_ne_one hw
    exact (mul_ne_zero (mul_ne_zero hu' hv') hw') h
  have hP1 : P t≠0 := mul_ne_zero (mul_ne_zero h1 h2) h3
  have hP2 : P ((r:ℂ)^2*t)≠0 := mul_ne_zero (mul_ne_zero h4 h5) h6
  rw [r36_three_kernel u v w l m n t hu hv hw hs hm hm' h1 h2 h3,
      r36_three_kernel u v w l m n ((r:ℂ)^2*t) hu hv hw hs hm hm' h4 h5 h6] at hQ
  change η*(t-a)/P t = (r:ℂ)^4*(η*((r:ℂ)^2*t-a)/P ((r:ℂ)^2*t)) at hQ
  have hcross : η*((t-a)*P ((r:ℂ)^2*t)-
      (r:ℂ)^4*((r:ℂ)^2*t-a)*P t)=0 := by
    have h' : η*(t-a)/P t = ((r:ℂ)^4*(η*((r:ℂ)^2*t-a)))/P ((r:ℂ)^2*t) := by
      calc
        _ = (r:ℂ)^4*(η*((r:ℂ)^2*t-a)/P ((r:ℂ)^2*t)) := hQ
        _ = _ := (mul_div_assoc _ _ _).symm
    have hc := (div_eq_div_iff hP1 hP2).mp h'
    linear_combination hc
  have hzero := (mul_eq_zero.mp hcross).resolve_left hη
  have hpoly (x : ℂ) : P x = 1-x*star a-η*x^2*(x-a) := by
    have hh := r21_three_blaschke_numerator u v w x hu hv hw
    change 1-x*(star u+star v+star w)-P x=η*x^2*(x-a) at hh
    have hstar : star a=star u+star v+star w := by simp [a,star_add]
    rw [hstar]
    linear_combination -hh
  rw [hpoly ((r:ℂ)^2*t),hpoly t] at hzero
  change (t-a)*(1-(r:ℂ)^2*star a*t) -
      (r:ℂ)^4*((r:ℂ)^2*t-a)*(1-star a*t)=0
  linear_combination hzero

/-- Two antipodal supported marks have no stationary critical point.
Equal weights follow from the barycenter constraint. -/
theorem r36_two_stationary_impossible (x t s : ℂ)
    (hx : x≠0) (hs : s^2≠1)
    (h1 : 1-t*x≠0) (h2 : 1+t*x≠0)
    (h3 : 1-s*t*x≠0) (h4 : 1+s*t*x≠0)
    (h : x^2/(1-t*x)+x^2/(1+t*x) =
      s^2*(x^2/(1-s*t*x)+x^2/(1+s*t*x))) : False := by
  have ha : 1-x*t≠0 := by simpa [mul_comm] using h1
  have hb : 1+x*t≠0 := by simpa [mul_comm] using h2
  have hc : 1-x*s*t≠0 := by simpa [mul_comm,mul_left_comm,mul_assoc] using h3
  have hd : 1+x*s*t≠0 := by simpa [mul_comm,mul_left_comm,mul_assoc] using h4
  have he : x^2*(1/(1-t*x)+1/(1+t*x)) =
      x^2*(s^2*(1/(1-s*t*x)+1/(1+s*t*x))) := by
    simp only [mul_add,mul_one_div]
    linear_combination h
  have hh := mul_left_cancel₀ (pow_ne_zero 2 hx) he
  have hL : 1/(1-t*x)+1/(1+t*x)=2/((1-t*x)*(1+t*x)) := by
    field_simp [h1,h2,ha,hb] <;> ring
  have hR : 1/(1-s*t*x)+1/(1+s*t*x)=2/((1-s*t*x)*(1+s*t*x)) := by
    field_simp [h3,h4,hc,hd] <;> ring
  rw [hL,hR,← mul_div_assoc] at hh
  have hcross := (div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)).mp hh
  have hzero : (2:ℂ)*x^2*(1-s^2)=0 := by
    linear_combination x^2*hcross
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx))
    (sub_ne_zero.mpr (Ne.symm hs))) hzero

/-- Real part of the Cayley kernel. Used to constrain the critical
coordinate inside the unit disk rather than assuming it. -/
theorem r36_cayley_kernel_re (z : ℂ) :
    ((1+z)/(1-z)).re = (1-‖z‖^2)/Complex.normSq (1-z) := by
  rw [Complex.div_re,← Complex.normSq_eq_norm_sq]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,zero_add,zero_sub,Complex.normSq_apply]
  ring

end
end Goldberg

#print axioms Goldberg.r36_three_kernel_numerator
#print axioms Goldberg.r36_three_kernel
#print axioms Goldberg.r36_three_stationary_cancelled
#print axioms Goldberg.r36_two_stationary_impossible
#print axioms Goldberg.r36_cayley_kernel_re
