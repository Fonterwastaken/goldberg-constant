import Problem1bLowerProfile

/- Exact geometry of the lower-family inverse coordinate. No real
   symmetry of the perturbed outer root is assumed. -/
namespace Goldberg1bLower
open Set Metric Complex

noncomputable def Z (s : ℝ) (w : ℂ) : ℂ := ((s:ℂ)-w)/((s:ℂ)+w)
noncomputable def W (s : ℝ) (z : ℂ) : ℂ := (s:ℂ)*(1-z)/(1+z)

theorem Z_den_norm (s : ℝ) (hs : 0 < s) (w : ℂ) (hw : 0 ≤ w.re) :
    s ≤ ‖(s:ℂ)+w‖ := by
  have hh := Complex.abs_re_le_norm ((s:ℂ)+w)
  rw [Complex.add_re,Complex.ofReal_re,abs_of_nonneg (by linarith : 0 ≤ s+w.re)] at hh
  linarith

theorem Z_den_ne (s : ℝ) (hs : 0 < s) (w : ℂ) (hw : 0 ≤ w.re) :
    (s:ℂ)+w≠0 := norm_pos_iff.mp (hs.trans_le (Z_den_norm s hs w hw))

theorem Z_holomorphicAt (s : ℝ) (hs : 0 < s) (w : ℂ) (hw : 0 ≤ w.re) :
    DifferentiableAt ℂ (Z s) w :=
  ((differentiableAt_id.const_sub (s:ℂ)).div (differentiableAt_id.const_add (s:ℂ))
    (Z_den_ne s hs w hw))

theorem Z_disk (s : ℝ) (hs : 0 < s) (w : ℂ) (hw : 0 < w.re) : ‖Z s w‖ < 1 := by
  rw [Z,norm_div,div_lt_one (norm_pos_iff.mpr (Z_den_ne s hs w hw.le))]
  have hh : ‖(s:ℂ)-w‖^2 < ‖(s:ℂ)+w‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
    nlinarith [mul_pos hs hw]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hh

theorem W_den_ne {z : ℂ} (hz : ‖z‖ < 1) : 1+z≠0 := by
  intro h
  have he : z= -1 := by linear_combination h
  rw [he,norm_neg,norm_one] at hz
  linarith

theorem W_re (s : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    (W s z).re = s*(1-‖z‖^2)/‖1+z‖^2 := by
  unfold W
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im,Complex.sub_re,Complex.sub_im,zero_mul,zero_sub,sub_zero,
    Complex.add_re,Complex.add_im,zero_add,add_zero]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.normSq_apply]
  ring

theorem W_positive (s : ℝ) (hs : 0 < s) (z : ℂ) (hz : ‖z‖ < 1) : 0 < (W s z).re := by
  rw [W_re s z hz]
  have hnum : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  exact div_pos (mul_pos hs hnum) (sq_pos_of_pos (norm_pos_iff.mpr (W_den_ne hz)))

theorem W_holomorphicAt (s : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (W s) z :=
  (((differentiableAt_id.const_sub (1:ℂ)).const_mul (s:ℂ)).div
    (differentiableAt_id.const_add (1:ℂ)) (W_den_ne hz))

theorem Z_W (s : ℝ) (hs : 0 < s) (z : ℂ) (hz : ‖z‖ < 1) : Z s (W s z)=z := by
  have hsC : (s:ℂ)≠0 := by exact_mod_cast hs.ne'
  have hden := Z_den_ne s hs (W s z) (W_positive s hs z hz).le
  unfold Z
  apply (div_eq_iff hden).mpr
  unfold W
  field_simp [W_den_ne hz,hsC] <;> ring

theorem W_Z (s : ℝ) (hs : 0 < s) (w : ℂ) (hw : 0 < w.re) : W s (Z s w)=w := by
  have hsC : (s:ℂ)≠0 := by exact_mod_cast hs.ne'
  have hden := W_den_ne (Z_disk s hs w hw)
  unfold W
  apply (div_eq_iff hden).mpr
  unfold Z
  field_simp [Z_den_ne s hs w hw.le,hsC] <;> ring

theorem Z_dist_one (s : ℝ) (hs : 0 < s) (w : ℂ) (hw : 0 ≤ w.re) :
    ‖Z s w-1‖ ≤ 2*‖w‖/s := by
  have hden := Z_den_ne s hs w hw
  have hEq : Z s w-1=(-2:ℂ)*w/((s:ℂ)+w) := by
    unfold Z; field_simp [hden] <;> ring
  rw [hEq,norm_div,norm_mul]
  norm_num
  exact div_le_div_of_nonneg_left (by positivity) hs (Z_den_norm s hs w hw)

theorem W_large_on_inner_disk (s : ℝ) (hs : 0 < s) (z : ℂ) (hz : ‖z‖ ≤ 3/4) :
    s/7 ≤ ‖W s z‖ := by
  have hz1 : ‖z‖ < 1 := by linarith
  have hn := norm_add_le (1:ℂ) z
  rw [norm_one] at hn
  have hnum : 7/16 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have hden : ‖1+z‖^2 ≤ 49/16 := by nlinarith [norm_nonneg (1+z)]
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (W_den_ne hz1))
  have hlow : s/7 ≤ (W s z).re := by
    rw [W_re s z hz1]
    apply (le_div_iff₀ hp).mpr
    have hh := mul_le_mul_of_nonneg_left hden (show 0 ≤ s/7 by positivity)
    have hh' := mul_le_mul_of_nonneg_left hnum hs.le
    linarith
  exact hlow.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

/-- Control the exact outer-root radius even if the root is not real. -/
theorem Z_radius_bound (s v η r : ℝ) (hs : 0 < s) (hv : 0 < v)
    (hη : 0 < η) (hη1 : η < 1) (hr : 0 ≤ r) (hr1 : r < 1) (hsv : v < s)
    (hsEq : s=(1-η)*v*(1+r)/(1-r))
    (w : ℂ) (hw : 0 ≤ w.re) (hnear : ‖w-(v:ℂ)‖ ≤ η*v/2) :
    ‖Z s w‖ ≤ r := by
  have hsC : (s:ℂ)≠0 := by exact_mod_cast hs.ne'
  have hsp : 0 < s+v := add_pos hs hv
  have hspC : (s:ℂ)+(v:ℂ)≠0 := by exact_mod_cast hsp.ne'
  have hEq : Z s w-Z s (v:ℂ) =
      (-2*(s:ℂ))*(w-(v:ℂ))/(((s:ℂ)+w)*((s:ℂ)+(v:ℂ))) := by
    unfold Z
    field_simp [Z_den_ne s hs w hw,hspC] <;> ring
  have hdiff : ‖Z s w-Z s (v:ℂ)‖ ≤ 2*‖w-(v:ℂ)‖/(s+v) := by
    rw [hEq,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    rw [show (s:ℂ)+(v:ℂ)=((s+v:ℝ):ℂ) by push_cast; ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsp]
    norm_num
    have hden : 0 < ‖(s:ℂ)+w‖*(s+v) := mul_pos (hs.trans_le (Z_den_norm s hs w hw)) hsp
    apply (div_le_iff₀ hden).mpr
    have hne : s+v≠0 := hsp.ne'
    have hmul := mul_le_mul_of_nonneg_right (Z_den_norm s hs w hw) (show 0 ≤ 2*‖w-(v:ℂ)‖ by positivity)
    calc
      2*s*‖w-(v:ℂ)‖ ≤ 2*‖w-(v:ℂ)‖*‖(s:ℂ)+w‖ := by nlinarith
      _ = 2*‖w-(v:ℂ)‖/(s+v)*(‖(s:ℂ)+w‖*(s+v)) := by field_simp [hne] <;> ring
  have hreal : ‖Z s (v:ℂ)‖=(s-v)/(s+v) := by
    unfold Z
    rw [← Complex.ofReal_sub,← Complex.ofReal_add,← Complex.ofReal_div,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos (sub_pos.mpr hsv) hsp)]
  have htri := norm_sub_norm_le (Z s w) (Z s (v:ℂ))
  rw [hreal] at htri
  have hb : ‖Z s w‖ ≤ (s-v)/(s+v)+2*‖w-(v:ℂ)‖/(s+v) := by linarith
  have hnear' : 2*‖w-(v:ℂ)‖/(s+v) ≤ η*v/(s+v) :=
    div_le_div_of_nonneg_right (by linarith) hsp.le
  have hsMul : (1-r)*s=(1-η)*v*(1+r) := by rw [hsEq]; field_simp [sub_ne_zero.mpr hr1.ne'] <;> ring
  have hnum : s-v+η*v ≤ r*(s+v) := by
    nlinarith [mul_nonneg hη.le (mul_nonneg hv.le hr)]
  have hbound : (s-v)/(s+v)+η*v/(s+v) ≤ r := by
    rw [← add_div]
    exact (div_le_iff₀ hsp).mpr hnum
  exact hb.trans (by linarith)

end Goldberg1bLower

#print axioms Goldberg1bLower.Z_W
#print axioms Goldberg1bLower.W_Z
#print axioms Goldberg1bLower.W_large_on_inner_disk
#print axioms Goldberg1bLower.Z_radius_bound
