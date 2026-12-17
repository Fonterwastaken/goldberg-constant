import Goldberg.R40MuBarrierComplex

namespace Goldberg
open Complex
noncomputable section

/-- Reciprocal coordinate used in the actual tangent-circle domain. -/
def r89_dual (u : ℂ) : ℂ := 1/(2*u)

theorem r89_dual_re (u : ℂ) (hu : u.re=1) :
    (r89_dual u).re=1/(2*(1+u.im^2)) := by
  rw [r89_dual,one_div,Complex.inv_re,Complex.normSq_apply]
  simp only [Complex.mul_re,Complex.mul_im,
    zero_mul,mul_zero,sub_zero,add_zero,hu]
  norm_num at *
  have h : (0:ℝ)<1+u.im^2 := by positivity
  field_simp [ne_of_gt h, show (2:ℝ)*1*(2*1)+(2*u.im)^2≠0 by positivity]
  <;> ring

/-- On the line Re u=1, convert the reflected rational summand
to the exact two positive-denominator terms in the old certificate. -/
theorem r89_dual_muF (b : ℝ) (u : ℂ) (hb : 1<b) (hu : u.re=1) :
    (muF b (r89_dual u)).re =
      ((2*b-1)/((2*b-1)^2+4*b^2*u.im^2)+
       (2*b+1)/((2*b+1)^2+4*b^2*u.im^2))/b := by
  have hu0 : u≠0 := by
    intro h
    rw [h,Complex.zero_re] at hu
    norm_num at hu
  have hb0 : (b:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hm : 2*(b:ℂ)*u-1≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,hu] at hh
    linarith
  have hp : 2*(b:ℂ)*u+1≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,hu] at hh
    linarith
  have hm' : (b:ℂ)-r89_dual u≠0 := by
    intro h
    apply hm
    have hh := congrArg (fun w : ℂ => w*(2*u)) h
    dsimp [r89_dual] at hh
    field_simp [hu0] at hh
    linear_combination hh
  have hp' : (b:ℂ)+r89_dual u≠0 := by
    intro h
    apply hp
    have hh := congrArg (fun w : ℂ => w*(2*u)) h
    dsimp [r89_dual] at hh
    field_simp [hu0] at hh
    linear_combination hh
  have he : muF b (r89_dual u)=
      (1/(2*(b:ℂ)*u-1)+1/(2*(b:ℂ)*u+1))/(b:ℂ) := by
    unfold muF
    have hm'' : (b:ℂ)-1/(2*u)≠0 := hm'
    have hp'' : (b:ℂ)+1/(2*u)≠0 := hp'
    dsimp [r89_dual]
    field_simp [hu0,hb0,hm,hp,hm'',hp'']
    <;> field_simp [hm,hp,show -1+(b:ℂ)*u*2≠0 by simpa [sub_eq_add_neg,mul_comm,mul_left_comm,mul_assoc,add_comm] using hm,show 1+(b:ℂ)*u*2≠0 by simpa [mul_comm,mul_left_comm,mul_assoc,add_comm] using hp] <;> ring
  rw [he]
  have hdiv (z : ℂ) : (z/(b:ℂ)).re=z.re/b := by
    rw [div_eq_mul_inv,Complex.mul_re,← Complex.ofReal_inv]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,div_eq_mul_inv]
  rw [hdiv,Complex.add_re]
  simp only [one_div,Complex.inv_re,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add,hu]
  norm_num <;> ring_nf

/-- The actual complex barrier, not a supplied scalar function,
has the exact certified boundary residual. -/
theorem r89_inner_boundary_identity (u : ℂ) (hu : u.re=1) :
    1-(muBarrier u (r89_dual u)).re=muBoundaryOriginal (u.im^2) := by
  have h7 := r89_dual_muF (7/4) u (by norm_num) hu
  have h2 := r89_dual_muF 2 u (by norm_num) hu
  have h5 := r89_dual_muF (5/2) u (by norm_num) hu
  unfold muBarrier
  norm_num [Complex.add_re,Complex.mul_re,Complex.div_re,
    Complex.normSq_apply,Complex.neg_re,Complex.neg_im,Complex.add_im]
  rw [r89_dual_re u hu,h7,h2,h5,
    r40_muF_re (7/4) u,r40_muF_re 2 u,r40_muF_re (5/2) u,hu]
  unfold muBoundaryOriginal
  have hs : 0≤u.im^2 := sq_nonneg _
  field_simp <;> ring_nf <;> positivity

theorem r89_inner_boundary (u : ℂ) (hu : u.re=1) :
    (muBarrier u (r89_dual u)).re≤1 := by
  have h := mu_boundary_nonnegative (u.im^2) (sq_nonneg _)
  rw [← r89_inner_boundary_identity u hu] at h
  linarith

theorem r89_dual_involutive (u : ℂ) (hu : u≠0) :
    r89_dual (r89_dual u)=u := by
  unfold r89_dual
  field_simp [hu]

/-- Symmetry treats the second tangent circle without a second
numerical computation. -/
theorem r89_second_boundary (u v : ℂ) (hu : u≠0)
    (hv : v=r89_dual u) (hv1 : v.re=1) :
    (muBarrier u v).re≤1 := by
  have he : r89_dual v=u := by rw [hv,r89_dual_involutive u hu]
  have h := r89_inner_boundary v hv1
  rw [he] at h
  have hs : muBarrier u v=muBarrier v u := by unfold muBarrier; ring
  rw [hs]
  exact h

end
end Goldberg

#print axioms Goldberg.r89_dual_re
#print axioms Goldberg.r89_dual_muF
#print axioms Goldberg.r89_inner_boundary_identity
#print axioms Goldberg.r89_inner_boundary
#print axioms Goldberg.r89_dual_involutive
#print axioms Goldberg.r89_second_boundary
