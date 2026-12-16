import Goldberg.R24MuBarrier

namespace Goldberg
noncomputable section

def muF (b : ℝ) (u : ℂ) : ℂ :=
  1/((b:ℂ)-u)-1/((b:ℂ)+u)

def muBarrier (u v : ℂ) : ℂ :=
  (915719/1000000:ℂ)*(u+v)+
  (32008/1000000:ℂ)*(muF (7/4) u+muF (7/4) v)+
  (-366488/1000000:ℂ)*(muF 2 u+muF 2 v)+
  (-135403/1000000:ℂ)*(muF (5/2) u+muF (5/2) v)

theorem r40_muF_re (b : ℝ) (u : ℂ) :
    (muF b u).re =
    (b-u.re)/((b-u.re)^2+u.im^2)-
    (b+u.re)/((b+u.re)^2+u.im^2) := by
  simp only [muF,one_div,Complex.sub_re,Complex.inv_re,
    Complex.ofReal_re,Complex.normSq_apply,Complex.sub_im,
    Complex.ofReal_im,Complex.add_re,Complex.add_im,zero_sub,zero_add]
  ring_nf

/-- All denominators of the actual complex barrier are nonzero on
the closed strip 0 ≤ Re u ≤ 1 (and the same for v). -/
theorem r40_muF_no_poles (b : ℝ) (u : ℂ)
    (hb : 1<b) (hu : 0≤u.re ∧ u.re≤1) :
    (b:ℂ)-u≠0 ∧ (b:ℂ)+u≠0 := by
  constructor
  · intro h
    have hh := congrArg Complex.re h
    simp [Complex.sub_re] at hh
    linarith [hu.2]
  · intro h
    have hh := congrArg Complex.re h
    simp [Complex.add_re] at hh
    linarith [hu.1]

theorem r40_muF_diff (b : ℝ) (u : ℂ) (hb : 1<b)
    (hu : 0≤u.re ∧ u.re≤1) :
    DifferentiableAt ℂ (muF b) u := by
  have hn := r40_muF_no_poles b u hb hu
  unfold muF
  exact ((differentiableAt_const.div
    (differentiableAt_const.sub differentiableAt_id) hn.1)).sub
    (differentiableAt_const.div
      (differentiableAt_const.add differentiableAt_id) hn.2)

theorem r40_muBarrier_outer (u v : ℂ)
    (hu : u.re=0) (hv : v.re=0) :
    (muBarrier u v).re=0 := by
  have hf (b : ℝ) : (muF b u).re=0 := by rw [r40_muF_re,hu]; simp
  have hg (b : ℝ) : (muF b v).re=0 := by rw [r40_muF_re,hv]; simp
  unfold muBarrier
  norm_num [Complex.add_re,Complex.mul_re,Complex.div_re,
    Complex.normSq_apply,hf,hg,hu,hv]

/-- At the center the rational expression is exactly the previously
checked scalar barrier value. -/
theorem r40_muBarrier_center :
    (muBarrier ((1/Real.sqrt 2:ℝ):ℂ) ((1/Real.sqrt 2:ℝ):ℂ)).re =
      Real.sqrt 2*(4516288311/6601000000:ℝ) := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hp : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h1 : (1/Real.sqrt 2:ℝ) = Real.sqrt 2/2 := by
    apply (div_eq_iff (ne_of_gt hp)).2
    nlinarith
  have hsq : (1/Real.sqrt 2:ℝ)^2=1/2 := by rw [h1]; nlinarith
  have hlt : (1/Real.sqrt 2:ℝ)<1 := by
    have hpos : 0≤(1/Real.sqrt 2:ℝ) := by positivity
    nlinarith
  have hf (b : ℝ) (hb : 1<b) :
      (muF b ((1/Real.sqrt 2:ℝ):ℂ)).re =
        (2/Real.sqrt 2)/(b^2-1/2) := by
    unfold muF
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
      Complex.one_re,Complex.one_im,Complex.div_re,Complex.normSq_apply,
      Complex.sub_im,Complex.add_re,Complex.add_im,sub_zero,zero_add,
      zero_sub,neg_zero,mul_zero,zero_mul,zero_div,add_zero,one_mul]
    have hm : b-1/Real.sqrt 2≠0 := by linarith
    have hp' : b+1/Real.sqrt 2≠0 := by positivity
    have hden : b^2-1/2≠0 := by nlinarith
    rw [← hsq]
    field_simp [hm,hp',ne_of_gt hp,hden] <;> ring
  unfold muBarrier
  norm_num [Complex.add_re,Complex.mul_re,Complex.div_re,Complex.normSq_apply,
    hf _ (by norm_num : (1:ℝ)<7/4), hf _ (by norm_num : (1:ℝ)<2),
    hf _ (by norm_num : (1:ℝ)<5/2)]
  rw [h1]
  field_simp [ne_of_gt hp]
  <;> nlinarith only [hs]

end
end Goldberg
#print axioms Goldberg.r40_muF_re
#print axioms Goldberg.r40_muF_no_poles
#print axioms Goldberg.r40_muF_diff
#print axioms Goldberg.r40_muBarrier_outer
#print axioms Goldberg.r40_muBarrier_center
