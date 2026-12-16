import Goldberg.R19Stationary

namespace Goldberg
noncomputable section

/-- Two complex numbers with zero real-plane determinant are collinear,
provided the reference number is nonzero. -/
theorem r19_complex_collinear (t a : ℂ) (ha : a ≠ 0)
    (hcross : t.re*a.im-t.im*a.re=0) :
    ∃ k : ℝ, t=(k:ℂ)*a := by
  by_cases hu : a.re = 0
  · have hv : a.im ≠ 0 := by
      intro hh
      apply ha
      apply Complex.ext <;> simp [hu,hh]
    have hx : t.re = 0 := by
      rw [hu,mul_zero,sub_zero] at hcross
      exact (mul_eq_zero.mp hcross).resolve_right hv
    refine ⟨t.im/a.im, ?_⟩
    apply Complex.ext
    · simp [Complex.mul_re,hu,hx]
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      field_simp [hv]
  · refine ⟨t.re/a.re, ?_⟩
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      field_simp [hu]
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      field_simp [hu]
      linarith

/-- Equation (5.4) implies the normalized stationary shift in equation
(5.5) of the candidate manuscript. No division by a small a is used in
the resulting estimate. The analytic first variation must still supply
the complex equation and the bounds on the two norms. -/
theorem r19_complex_stationary_shift (r : ℝ) (a t : ℂ)
    (hr : 0 < r) (hr' : r ≤ (51/2000 : ℝ))
    (ha : ‖a‖ < 1) (ht : ‖t‖ < 1)
    (h : -(r:ℂ)^2 * star a * t^2 +
      (stationaryC r (‖a‖^2):ℂ)*t-a=0) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ (1/1000000 : ℝ)*(1-‖a‖^2) ∧
      t=((1-e:ℝ):ℂ)*a := by
  have hC := stationaryC_ge_one r (‖a‖^2) (sq_nonneg ‖a‖)
  by_cases ha0 : a=0
  · have hn : (stationaryC r (‖a‖^2):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith)
    have hprod : (stationaryC r (‖a‖^2):ℂ)*t=0 := by
      simpa [ha0] using h
    have ht0 := (mul_eq_zero.mp hprod).resolve_left hn
    refine ⟨0, by norm_num, ?_, ?_⟩
    · simp [ha0]
    · simp [ha0,ht0]
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,Complex.conj_re,
    Complex.conj_im,Complex.zero_re,Complex.zero_im] at hre him
  have hc : (1-r^2*(t.re^2+t.im^2))*(t.re*a.im-t.im*a.re)=0 := by
    linear_combination t.im*hre-t.re*him
  have hnormt := Complex.normSq_eq_norm_sq t
  rw [Complex.normSq_apply] at hnormt
  have htsq : ‖t‖^2 < 1 := by
    nlinarith [norm_nonneg t]
  have htcoord : t.re^2+t.im^2 < 1 := by nlinarith only [hnormt,htsq]
  have cross := stationary_collinear r t.re t.im a.re a.im hr.le
    (by linarith) htcoord hc
  obtain ⟨k,hk⟩ := r19_complex_collinear t a ha0 cross
  have hnorm : ‖t‖ = |k| * ‖a‖ := by
    rw [hk,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hAk : ‖a‖^2*k ≤ 1 := by
    calc
      _ ≤ ‖a‖^2 * |k| := mul_le_mul_of_nonneg_left (le_abs_self k) (sq_nonneg ‖a‖)
      _ = ‖a‖*‖t‖ := by rw [hnorm]; ring
      _ ≤ ‖a‖*1 := mul_le_mul_of_nonneg_left ht.le (norm_nonneg a)
      _ ≤ 1 := by linarith
  have hsa : star a*a = ((‖a‖^2:ℝ):ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have heq : -(r:ℂ)^2*star a*((k:ℂ)*a)^2 =
      -(r:ℂ)^2*(star a*a)*(k:ℂ)^2*a := by ring
  have hh : (stationaryP r (‖a‖^2) k:ℂ)*a = 0 := by
    rw [hk,heq,hsa] at h
    calc
      _ = -(r:ℂ)^2*((‖a‖^2:ℝ):ℂ)*(k:ℂ)^2*a+
          (stationaryC r (‖a‖^2):ℂ)*((k:ℂ)*a)-a := by
        unfold stationaryP
        push_cast
        ring
      _ = 0 := h
  have hp := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right ha0)
  have he := stationary_root_shift r (‖a‖^2) k hr hr'
    (sq_nonneg ‖a‖) (by nlinarith [norm_nonneg a]) hAk hp
  refine ⟨1-k,he.2.2.1,he.2.2.2,?_⟩
  have hid : (1-(1-k):ℝ)=k := by ring
  rw [hid,hk]

end
end Goldberg
#print axioms Goldberg.r19_complex_collinear
#print axioms Goldberg.r19_complex_stationary_shift
