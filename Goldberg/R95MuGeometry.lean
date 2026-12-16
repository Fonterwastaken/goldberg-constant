import Goldberg.R89MuBoundary
import Goldberg.R37MuScalar

namespace Goldberg
open Complex Set Metric
noncomputable section

/-- The actual two internally tangent removed disks in BE (8.4). -/
def r95_Q3 : Set ℂ :=
  {z | ‖z‖<1 ∧ Real.sqrt 2-1<‖z+((2-Real.sqrt 2:ℝ):ℂ)‖ ∧
    Real.sqrt 2-1<‖z-((2-Real.sqrt 2:ℝ):ℂ)‖}

def r95_u (z : ℂ) : ℂ := (1-z)/((Real.sqrt 2:ℂ)*(1+z))
def r95_v (z : ℂ) : ℂ := r95_u (-z)

theorem r95_sqrt_two_bounds : 1<Real.sqrt 2 ∧ Real.sqrt 2<2 := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  constructor <;> nlinarith

/-- Exact real part of the Cayley coordinate in the unit disk. -/
theorem r95_u_re (z : ℂ) (hz : z≠-1) :
    (r95_u z).re=(1-‖z‖^2)/(Real.sqrt 2*‖1+z‖^2) := by
  have hp : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have h1 : (1:ℂ)+z≠0 := by
    intro he
    apply hz
    linear_combination he
  have hnorm : 0<‖(1:ℂ)+z‖ := norm_pos_iff.mpr h1
  have hden : 0<(1+z.re)^2+z.im^2 := by
    have hh : ‖(1:ℂ)+z‖^2=(1+z.re)^2+z.im^2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply,Complex.add_re,Complex.add_im]
      ring
    rw [← hh]
    positivity
  unfold r95_u
  rw [Complex.div_re,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
    zero_mul,mul_zero,sub_zero,zero_add,add_zero]
  have hD : Real.sqrt 2*((1+z.re)^2+z.im^2)≠0 := by positivity
  have hD' : (Real.sqrt 2*(1+z.re))^2+(Real.sqrt 2*z.im)^2≠0 := by
    rw [show (Real.sqrt 2*(1+z.re))^2+(Real.sqrt 2*z.im)^2 =
      (Real.sqrt 2)^2*((1+z.re)^2+z.im^2) by ring]
    positivity
  field_simp [hD,hD'] <;> ring

/-- Algebraic identity for the removed left disk. The coefficient
sqrt(2)+1 is positive, so signs and equality are preserved. -/
theorem r95_left_circle_identity (z : ℂ) :
    Real.sqrt 2*‖1+z‖^2-(1-‖z‖^2)=
      (Real.sqrt 2+1)*(‖z+((2-Real.sqrt 2:ℝ):ℂ)‖^2-(Real.sqrt 2-1)^2) := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hc : (Real.sqrt 2+1)*(2-Real.sqrt 2)=Real.sqrt 2 := by nlinarith only [hs]
  have hd : (2-Real.sqrt 2)^2-(Real.sqrt 2-1)^2=3-2*Real.sqrt 2 := by ring
  have hz : ‖z+((2-Real.sqrt 2:ℝ):ℂ)‖^2=
      ‖z‖^2+2*z.re*(2-Real.sqrt 2)+(2-Real.sqrt 2)^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
    ring
  have hz' : ‖(1:ℂ)+z‖^2=1+2*z.re+‖z‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,zero_add]
    ring
  rw [hz,hz']
  have he : (Real.sqrt 2+1)*(3-2*Real.sqrt 2)=Real.sqrt 2-1 := by nlinarith only [hs]
  calc
    _ = (Real.sqrt 2+1)*‖z‖^2+2*z.re*Real.sqrt 2+(Real.sqrt 2-1) := by ring
    _ = (Real.sqrt 2+1)*‖z‖^2+
        2*z.re*((Real.sqrt 2+1)*(2-Real.sqrt 2))+
        (Real.sqrt 2+1)*(3-2*Real.sqrt 2) := by rw [hc,he]
    _ = _ := by rw [hd]; ring

theorem r95_left_inside (z : ℂ) (hz : ‖z‖<1)
    (hleft : Real.sqrt 2-1<‖z+((2-Real.sqrt 2:ℝ):ℂ)‖) :
    0<(r95_u z).re ∧ (r95_u z).re<1 := by
  have hne : z≠-1 := by
    intro h
    rw [h,norm_neg,norm_one] at hz
    exact (lt_irrefl _ hz)
  have hs : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h1 : (1:ℂ)+z≠0 := by
    intro h
    apply hne
    linear_combination h
  have hD : 0<Real.sqrt 2*‖1+z‖^2 := mul_pos hs (pow_pos (norm_pos_iff.mpr h1) _)
  have hr : 0<Real.sqrt 2-1 := sub_pos.mpr r95_sqrt_two_bounds.1
  have hsq := pow_lt_pow_left₀ hr.le hleft (n := 2) (by decide)
  have hpos := mul_pos (show 0<Real.sqrt 2+1 by positivity) (sub_pos.mpr hsq)
  rw [← r95_left_circle_identity] at hpos
  rw [r95_u_re z hne]
  constructor
  · apply div_pos _ hD
    have hn := norm_nonneg z
    nlinarith
  · apply (div_lt_one hD).2
    linarith only [hpos]

theorem r95_Q3_coordinates (z : ℂ) (hz : z∈r95_Q3) :
    (0<(r95_u z).re ∧ (r95_u z).re<1) ∧
    (0<(r95_v z).re ∧ (r95_v z).re<1) := by
  obtain ⟨h0,hL,hR⟩ := hz
  refine ⟨r95_left_inside z h0 hL,r95_left_inside (-z) (by simpa using h0) ?_⟩
  have he : -z+((2-Real.sqrt 2:ℝ):ℂ)=-(z-((2-Real.sqrt 2:ℝ):ℂ)) := by ring
  rw [he,norm_neg]
  exact hR

theorem r95_reciprocal_coordinates (z : ℂ) (h1 : z≠1) (hm : z≠-1) :
    r95_v z=r89_dual (r95_u z) := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hs0 : (Real.sqrt 2:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hplus : (1:ℂ)+z≠0 := by intro h; apply hm; linear_combination h
  have hminus : (1:ℂ)-z≠0 := by intro h; apply h1; linear_combination -h
  have hsC : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast hs
  unfold r95_v r95_u r89_dual
  rw [sub_neg_eq_add,add_neg_eq_sub]
  rw [← hsC]
  field_simp [hplus,hminus,hs0] <;> ring

theorem r95_outer_coordinate (z : ℂ) (hz : ‖z‖=1) (hm : z≠-1) :
    (r95_u z).re=0 := by rw [r95_u_re z hm,hz]; norm_num

theorem r95_left_boundary (z : ℂ) (hm : z≠-1)
    (hL : ‖z+((2-Real.sqrt 2:ℝ):ℂ)‖=Real.sqrt 2-1) :
    (r95_u z).re=1 := by
  have hplus : (1:ℂ)+z≠0 := by intro h; apply hm; linear_combination h
  have hd : Real.sqrt 2*‖1+z‖^2≠0 := by positivity
  have h := r95_left_circle_identity z
  rw [hL,sub_self,mul_zero] at h
  rw [r95_u_re z hm]
  apply (div_eq_iff hd).2
  linarith

end
end Goldberg

#print axioms Goldberg.r95_u_re
#print axioms Goldberg.r95_left_circle_identity
#print axioms Goldberg.r95_left_inside
#print axioms Goldberg.r95_Q3_coordinates
#print axioms Goldberg.r95_reciprocal_coordinates
#print axioms Goldberg.r95_outer_coordinate
#print axioms Goldberg.r95_left_boundary
