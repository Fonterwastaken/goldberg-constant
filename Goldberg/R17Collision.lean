import Goldberg.R14D

namespace Goldberg
noncomputable section

private lemma shift_norm_bounds (D h : ℂ)
    (hh : ‖h‖ ≤ (1/100000 : ℝ)*‖D‖) :
    (1-1/100000 : ℝ)*‖D‖ ≤ ‖D-h‖ ∧
    ‖D-h‖ ≤ (1+1/100000 : ℝ)*‖D‖ := by
  have ha : ‖D‖ ≤ ‖D-h‖+‖h‖ := by
    calc
      ‖D‖ = ‖D-h+h‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hb : ‖D-h‖ ≤ ‖D‖+‖h‖ := norm_sub_le _ _
  constructor <;> linarith

private lemma shifted_ne (D h : ℂ) (hD : D ≠ 0)
    (hh : ‖h‖ ≤ (1/100000 : ℝ)*‖D‖) : D-h ≠ 0 := by
  have hDpos : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have hbound := (shift_norm_bounds D h hh).1
  apply norm_pos_iff.mp
  linarith

private lemma inv_re_half (D : ℂ) (hD : D ≠ 0)
    (hre : D.re = ‖D‖^2/2) : (D⁻¹).re = 1/2 := by
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, hre]
  have hn : ‖D‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hD)
  field_simp [hn]
  <;> ring

private lemma shift_large_error (D h : ℂ) (hD : D ≠ 0)
    (hh : ‖h‖ ≤ (1/100000 : ℝ)*‖D‖)
    (hlarge : (1/4 : ℝ) ≤ ‖D‖) :
    ‖(D-h)⁻¹-D⁻¹‖ ≤ (1/1000 : ℝ) := by
  have hn := shifted_ne D h hD hh
  have hp : 0 < ‖D-h‖ := norm_pos_iff.mpr hn
  have hq : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have hlow := (shift_norm_bounds D h hh).1
  have hid : (D-h)⁻¹-D⁻¹ = h/((D-h)*D) := by
    field_simp [hD, hn]
    <;> ring
  rw [hid, norm_div, norm_mul]
  apply (div_le_iff₀ (mul_pos hp hq)).2
  have hc : (1/100000 : ℝ) ≤ (1/1000 : ℝ)*‖D-h‖ := by linarith
  have hd := mul_le_mul_of_nonneg_right hc (norm_nonneg D)
  nlinarith only [hd, hh]

private lemma shift_small_inverse (D h : ℂ) (hD : D ≠ 0)
    (hh : ‖h‖ ≤ (1/100000 : ℝ)*‖D‖)
    (hsmall : ‖D‖ < (1/4 : ℝ)) :
    (39/10 : ℝ) < ‖(D-h)⁻¹‖ := by
  have hp : 0 < ‖D-h‖ := norm_pos_iff.mpr (shifted_ne D h hD hh)
  have hhi := (shift_norm_bounds D h hh).2
  rw [norm_inv, ← one_div]
  apply (lt_div_iff₀ hp).2
  linarith

private lemma shift_big_inverse (D h : ℂ) (hD : D ≠ 0)
    (hh : ‖h‖ ≤ (1/100000 : ℝ)*‖D‖)
    (hbig : (1/2 : ℝ) ≤ ‖D‖) :
    ‖(D-h)⁻¹‖ < (21/10 : ℝ) := by
  have hp : 0 < ‖D-h‖ := norm_pos_iff.mpr (shifted_ne D h hD hh)
  have hlo := (shift_norm_bounds D h hh).1
  rw [norm_inv, ← one_div]
  apply (div_lt_iff₀ hp).2
  linarith

private lemma shift_nonpos_re (D h : ℂ) (hD : D ≠ 0)
    (hh : ‖h‖ ≤ (1/100000 : ℝ)*‖D‖)
    (hre : D.re = ‖D‖^2/2) (hs : h.re ≤ 0) :
    (499/1000 : ℝ) ≤ ((D-h)⁻¹).re := by
  have hp : 0 < ‖D-h‖ := norm_pos_iff.mpr (shifted_ne D h hD hh)
  have hq : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have hb := (shift_norm_bounds D h hh).2
  have hsq := pow_le_pow_left₀ (norm_nonneg (D-h)) hb 2
  have hsq' : ‖D-h‖^2 ≤ (1+1/100000 : ℝ)^2*‖D‖^2 := by
    nlinarith only [hsq]
  have h1 := mul_le_mul_of_nonneg_left hsq' (by norm_num : (0:ℝ) ≤ 499/1000)
  have h2 := mul_le_mul_of_nonneg_right
    (by norm_num : (499/1000 : ℝ)*(1+1/100000)^2 ≤ 1/2) (sq_nonneg ‖D‖)
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.sub_re]
  apply (le_div_iff₀ (pow_pos hp 2)).2
  nlinarith only [h1,h2,hre,hs]

/-- Complete three-case reciprocal estimate, including arbitrarily small
nonzero D or E. The nonpositive real-part condition is required only in
the case where both denominators have norm below 1/2. -/
theorem r17_shifted_inverse_gap (D E h : ℂ)
    (hD : D ≠ 0) (hE : E ≠ 0)
    (hrD : D.re = ‖D‖^2/2) (hrE : E.re = ‖E‖^2/2)
    (hsD : ‖h‖ ≤ (1/100000 : ℝ)*‖D‖)
    (hsE : ‖h‖ ≤ (1/100000 : ℝ)*‖E‖)
    (hs : ‖D‖ < 1/2 → ‖E‖ < 1/2 → h.re ≤ 0) :
    (99/100 : ℝ) < ‖(D-h)⁻¹+(E-h)⁻¹‖ := by
  by_cases hlargeD : (1/4 : ℝ) ≤ ‖D‖
  · by_cases hlargeE : (1/4 : ℝ) ≤ ‖E‖
    · have h1 := shift_large_error D h hD hsD hlargeD
      have h2 := shift_large_error E h hE hsE hlargeE
      have h3 := Complex.re_le_norm (D⁻¹-(D-h)⁻¹)
      rw [show D⁻¹-(D-h)⁻¹ = -((D-h)⁻¹-D⁻¹) by ring, norm_neg] at h3
      have h4 := Complex.re_le_norm (E⁻¹-(E-h)⁻¹)
      rw [show E⁻¹-(E-h)⁻¹ = -((E-h)⁻¹-E⁻¹) by ring, norm_neg] at h4
      have h5 := Complex.re_le_norm ((D-h)⁻¹+(E-h)⁻¹)
      simp only [Complex.sub_re, Complex.neg_re, Complex.add_re] at h3 h4 h5
      rw [inv_re_half D hD hrD] at h3
      rw [inv_re_half E hE hrE] at h4
      linarith
    · by_cases hbig : (1/2 : ℝ) ≤ ‖D‖
      · have h1 := shift_small_inverse E h hE hsE (lt_of_not_ge hlargeE)
        have h2 := shift_big_inverse D h hD hsD hbig
        have h3 : ‖(E-h)⁻¹‖ ≤ ‖(D-h)⁻¹+(E-h)⁻¹‖+‖(D-h)⁻¹‖ := by
          calc
            ‖(E-h)⁻¹‖ = ‖((D-h)⁻¹+(E-h)⁻¹)-(D-h)⁻¹‖ := by congr 1 <;> ring
            _ ≤ _ := norm_sub_le _ _
        linarith
      · have hneg := hs (lt_of_not_ge hbig) (by linarith [lt_of_not_ge hlargeE])
        have h1 := shift_nonpos_re D h hD hsD hrD hneg
        have h2 := shift_nonpos_re E h hE hsE hrE hneg
        have h3 := Complex.re_le_norm ((D-h)⁻¹+(E-h)⁻¹)
        rw [Complex.add_re] at h3
        linarith
  · by_cases hbig : (1/2 : ℝ) ≤ ‖E‖
    · have h1 := shift_small_inverse D h hD hsD (lt_of_not_ge hlargeD)
      have h2 := shift_big_inverse E h hE hsE hbig
      have h3 : ‖(D-h)⁻¹‖ ≤ ‖(D-h)⁻¹+(E-h)⁻¹‖+‖(E-h)⁻¹‖ := by
        calc
          ‖(D-h)⁻¹‖ = ‖((D-h)⁻¹+(E-h)⁻¹)-(E-h)⁻¹‖ := by rw [add_sub_cancel_right]
          _ ≤ _ := norm_sub_le _ _
      linarith
    · have hneg := hs (by linarith [lt_of_not_ge hlargeD]) (lt_of_not_ge hbig)
      have h1 := shift_nonpos_re D h hD hsD hrD hneg
      have h2 := shift_nonpos_re E h hE hsE hrE hneg
      have h3 := Complex.re_le_norm ((D-h)⁻¹+(E-h)⁻¹)
      rw [Complex.add_re] at h3
      linarith

/-- Circle identity behind the collision estimate. -/
theorem r17_circle_re (u : ℂ) (hu : ‖u‖ = 1) :
    (1+u).re = ‖1+u‖^2/2 := by
  have h : u.re*u.re+u.im*u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu]
    norm_num
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  nlinarith only [h]

/-- Bound the shift relative to each denominator, without a lower bound
on their separation. -/
private lemma r17_relative_shift (a D u : ℂ) (e : ℝ)
    (hu : ‖u‖ = 1) (ha : ‖a‖ < 1) (hd : a-u = D)
    (he : 0 ≤ e) (he' : e ≤ (1/1000000 : ℝ)*(1-‖a‖^2)) :
    ‖(e:ℂ)*a‖ ≤ (1/100000 : ℝ)*‖D‖ := by
  have ht : 1 ≤ ‖a‖+‖D‖ := by
    calc
      1 = ‖u‖ := hu.symm
      _ = ‖a-(a-u)‖ := by congr 1 <;> ring
      _ ≤ ‖a‖+‖a-u‖ := norm_sub_le _ _
      _ = _ := by rw [hd]
  have h1 : 1-‖a‖ ≤ ‖D‖ := by linarith
  have h2 : 1+‖a‖ ≤ 2 := by linarith
  have h3 := mul_le_mul h1 h2 (by positivity : 0 ≤ 1+‖a‖) (norm_nonneg D)
  have h4 : e ≤ (2/1000000 : ℝ)*‖D‖ := by nlinarith only [h3,he']
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he]
  have h5 := mul_le_mul_of_nonneg_left ha.le he
  nlinarith only [h4,h5,norm_nonneg D]

/-- The collision-uniform inequality from R17, now expressed directly
in terms of the two unit-circle zeros and the real stationary shift. -/
theorem r17_collision_normalized (u v : ℂ) (e : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ha : ‖1+u+v‖ < 1) (he : 0 ≤ e)
    (he' : e ≤ (1/1000000 : ℝ)*(1-‖1+u+v‖^2)) :
    (99/100 : ℝ) <
      ‖(1+u-(e:ℂ)*(1+u+v))⁻¹+(1+v-(e:ℂ)*(1+u+v))⁻¹‖ := by
  have hD : 1+u ≠ 0 := by
    intro hz
    rw [hz, zero_add, hv] at ha
    exact (lt_irrefl (1:ℝ)) ha
  have hE : 1+v ≠ 0 := by
    intro hz
    have h : 1+u+v = u := by calc
      _ = (1+v)+u := by ring
      _ = _ := by rw [hz, zero_add]
    rw [h, hu] at ha
    exact (lt_irrefl (1:ℝ)) ha
  have h1 := r17_relative_shift (1+u+v) (1+u) v e hv ha (by ring) he he'
  have h2 := r17_relative_shift (1+u+v) (1+v) u e hu ha (by ring) he he'
  apply r17_shifted_inverse_gap (1+u) (1+v) ((e:ℂ)*(1+u+v)) hD hE
    (r17_circle_re u hu) (r17_circle_re v hv) h1 h2
  intro hd he2
  have h3 := r17_circle_re u hu
  have h4 := r17_circle_re v hv
  have h5 := pow_le_pow_left₀ (norm_nonneg (1+u)) hd.le 2
  have h6 := pow_le_pow_left₀ (norm_nonneg (1+v)) he2.le 2
  have hre : (1+u+v).re ≤ 0 := by
    simp only [Complex.add_re, Complex.one_re] at h3 h4 ⊢
    linarith only [h3,h4,h5,h6]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos he hre

end
end Goldberg
#print axioms Goldberg.r17_shifted_inverse_gap
#print axioms Goldberg.r17_circle_re
#print axioms Goldberg.r17_collision_normalized
