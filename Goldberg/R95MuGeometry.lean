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
    _ = _ := by ring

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

/-- Each real reciprocal term is bounded directly on the strip;
the imaginary parts of the Cayley coordinates can be unbounded.
This bound suffices at the two exceptional tangencies. -/
theorem r95_muF_bounded (b : ℝ) (u : ℂ)
    (hb : 7/4≤b) (hu : 0≤u.re ∧ u.re≤1) :
    |(muF b u).re|≤4/3 := by
  have hterm (a y : ℝ) (ha : 3/4≤a) : 0≤a/(a^2+y^2) ∧ a/(a^2+y^2)≤4/3 := by
    have hp : 0<a := by linarith
    have hd : 0<a^2+y^2 := by positivity
    refine ⟨div_nonneg hp.le hd.le,(div_le_iff₀ hd).2 ?_⟩
    have hh := mul_nonneg hp.le (show 0≤(4/3:ℝ)*a-1 by linarith)
    nlinarith only [hh,sq_nonneg y]
  obtain ⟨h0,h1⟩ := hterm (b-u.re) u.im (by linarith [hu.2])
  obtain ⟨h2,h3⟩ := hterm (b+u.re) u.im (by linarith [hu.1])
  rw [r40_muF_re,abs_le]
  constructor <;> linarith

/-- Rationalized BE formulas (7.3), (7.5), (8.3). Instead of a
half-angle/tan identity, bound directly in the complementary angle.
No numerical evaluation of a conformal map is assumed. -/
theorem r95_BE_scalar_cutoff (H x : ℝ)
    (hH : (96757/100000:ℝ)<H) (hH1 : H≤1)
    (hx : x=Real.cos (Real.pi*H/2)/
      (1+Real.sqrt (1-Real.cos (Real.pi*H/2)^2))) :
    x<(51/2000:ℝ) := by
  let d : ℝ := Real.pi*(1-H)/2
  let B : ℝ := (35673/700000:ℝ)
  have hd0 : 0≤d := by
    dsimp [d]
    exact div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hH1)) (by norm_num)
  have hp : Real.pi<(22/7:ℝ) := by linarith only [Real.pi_lt_d4]
  have hdB : d<B := by
    dsimp [d,B]
    have h := mul_le_mul_of_nonneg_right hp.le (sub_nonneg.mpr hH1)
    linarith only [h,hH]
  have hB0 : 0<B := by norm_num [B]
  have hsq := pow_le_pow_left₀ hd0 hdB.le 2
  have hc : 1-B^2/2≤Real.cos d :=
    (sub_le_sub_left (div_le_div_of_nonneg_right hsq (by norm_num : (0:ℝ)≤2)) 1).trans
      Real.one_sub_sq_div_two_le_cos
  have hcp : 0<Real.cos d := (by norm_num [B] : 0<1-B^2/2).trans_le hc
  have hsin : Real.sin d≤d := Real.sin_le hd0
  have hangle : Real.pi*H/2=Real.pi/2-d := by dsimp [d]; ring
  have he : Real.cos (Real.pi*H/2)=Real.sin d := by rw [hangle,Real.cos_pi_div_two_sub]
  have hsqrt : Real.sqrt (1-Real.sin d^2)=Real.cos d := by
    rw [show 1-Real.sin d^2=Real.cos d^2 by linarith only [Real.sin_sq_add_cos_sq d],
      Real.sqrt_sq_eq_abs,abs_of_pos hcp]
  have hrat : B<(51/2000:ℝ)*(2-B^2/2) := by norm_num [B]
  rw [hx,he,hsqrt]
  apply (div_lt_iff₀ (by linarith only [hcp] : 0<1+Real.cos d)).2
  have h := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤51/2000)
  linarith only [hsin,hdB,hrat,h]


end
end Goldberg

#print axioms Goldberg.r95_u_re
#print axioms Goldberg.r95_left_circle_identity
#print axioms Goldberg.r95_left_inside
#print axioms Goldberg.r95_Q3_coordinates
#print axioms Goldberg.r95_reciprocal_coordinates
#print axioms Goldberg.r95_outer_coordinate
#print axioms Goldberg.r95_left_boundary

#print axioms Goldberg.r95_muF_bounded
#print axioms Goldberg.r95_BE_scalar_cutoff
