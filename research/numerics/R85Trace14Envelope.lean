import R85Trace14Axis

namespace NoWanderingDomains
open Complex Set MeasureTheory
open scoped BigOperators ComplexConjugate
noncomputable section

open LeanCert.Core LeanCert.API.Bounds
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def cQ (q : ℚ) : Expr := .const q
private def eL : Expr := .mul (cQ 2) (.log (.add (cQ 7) (.var 0)))
private def eAng : Expr := .mul eL (cQ (1/5))
private def prec : LeanCert.PrecisionOptions :=
  {dyadicExponent := -100, taylorDepth := 60}
private def box48 : IntervalRat := ⟨69282/10000,69283/10000,by norm_num⟩

private theorem root48_mem : Real.sqrt 48 ∈ box48 := by
  have hn := Real.sqrt_nonneg (48:ℝ)
  have hs := Real.sq_sqrt (show (0:ℝ)≤48 by norm_num)
  change ((69282/10000:ℚ):ℝ)≤Real.sqrt 48 ∧ Real.sqrt 48≤((69283/10000:ℚ):ℝ)
  norm_num only [Rat.cast_div,Rat.cast_ofNat]
  constructor
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<(69282/10000:ℝ)+Real.sqrt 48 by linarith)
    nlinarith only [hs,hh]
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<Real.sqrt 48+(69283/10000:ℝ) by linarith)
    nlinarith only [hs,hh]

private theorem upper48 (e : Expr) (q : ℚ)
    (h : checkUpperBound e box48 q prec=true) :
    e.eval (fun _ => Real.sqrt 48)≤(q:ℝ) :=
  verifyUpperBound h (Real.sqrt 48) root48_mem
private theorem lower48 (e : Expr) (q : ℚ)
    (h : checkLowerBound e box48 q prec=true) :
    (q:ℝ)≤e.eval (fun _ => Real.sqrt 48) :=
  verifyLowerBound h (Real.sqrt 48) root48_mem

/-- Both trace-14 axes have an actual continuous outer line inside
the target strip, with a common certified trigonometric budget. -/
theorem r85_geometry14 :
    (1/5:ℝ)<r85_H14 ∧ Real.exp (r85_L14/2)≤14 ∧
    (48/100:ℝ)≤Real.cos (r85_L14*(1/5)) ∧
    |Real.sin (r85_L14*(1/5))|≤(88/100:ℝ) := by
  have hL := upper48 eL (53/10) (by decide +kernel)
  have hc := lower48 (.cos eAng) (48/100) (by decide +kernel)
  have hs1 := upper48 (.sin eAng) (88/100) (by decide +kernel)
  have hs0 := lower48 (.sin eAng) 0 (by decide +kernel)
  have hL' : r85_L14≤(53/10:ℝ) := by simpa [eL,cQ,r85_L14] using hL
  have hc' : (48/100:ℝ)≤Real.cos (r85_L14*(1/5)) := by
    simpa [eAng,eL,cQ,r85_L14] using hc
  have hs1' : Real.sin (r85_L14*(1/5))≤(88/100:ℝ) := by
    simpa [eAng,eL,cQ,r85_L14] using hs1
  have hs0' : 0≤Real.sin (r85_L14*(1/5)) := by
    simpa [eAng,eL,cQ,r85_L14] using hs0
  have hH : (1/5:ℝ)<r85_H14 := by
    unfold r85_H14
    apply (lt_div_iff₀ (show 0<2*r85_L14 by positivity)).2
    linarith [Real.pi_gt_d2,hL']
  have hExp : Real.exp (r85_L14/2)≤14 := by
    have he : r85_L14/2=Real.log (7+Real.sqrt 48) := by unfold r85_L14; ring
    rw [he,Real.exp_log (by positivity)]
    have hn := Real.sqrt_nonneg (48:ℝ)
    have hsq := Real.sq_sqrt (show (0:ℝ)≤48 by norm_num)
    by_contra! h
    have hh := mul_pos (show 0<Real.sqrt 48-7 by linarith)
      (show 0<Real.sqrt 48+7 by linarith)
    nlinarith only [hsq,hh]
  exact ⟨hH,hExp,hc',abs_le.mpr ⟨by linarith,hs1'⟩⟩

private theorem log128_le5 : Real.log 128≤5 := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<128)).2
  exact (by norm_num [Finset.sum_range_succ,Nat.factorial] :
    (128:ℝ)≤∑ i∈Finset.range 10,(5:ℝ)^i/(Nat.factorial i:ℝ)).trans
    (Real.sum_le_exp_of_nonneg (by norm_num) 10)

/-- Uniform actual height and log bounds for both larger-trace axes.
The axis imaginary part is linear in its radius parameter, so
the R84 continuous box at radius one can be reused. -/
theorem r85_trace14_half_line (b a x y : ℝ)
    (ha : 1≤a) (ha4 : a≤4) (hx : 0≤x) (hx2 : x≤1/2)
    (hc : (48/100:ℝ)≤Real.cos (r85_L14*y))
    (hs : |Real.sin (r85_L14*y)|≤(88/100:ℝ)) :
    |Real.log ‖modularLambdaH (r64_axis b a r85_L14 (r79_line x y))‖|≤300 := by
  obtain ⟨hY,hE,_,_⟩ := r85_geometry14
  have hb := r84_axis_height_box b 1 r85_L14 x y 14 (48/100) (88/100)
    (by norm_num) (by norm_num) r85_L14_pos hx hx2 (by norm_num) hE
    (by norm_num) hc (by norm_num) (by norm_num) hs
  have hcos : 0<Real.cos (r85_L14*y) := lt_of_lt_of_le (by norm_num) hc
  have heq : (r64_axis b a r85_L14 (r79_line x y)).im =
      a*(r64_axis b 1 r85_L14 (r79_line x y)).im := by
    rw [r84_axis_im_formula b a _ _ _ hcos,r84_axis_im_formula b 1 _ _ _ hcos]
    ring
  have hl0 : (1/50:ℝ)≤(r64_axis b 1 r85_L14 (r79_line x y)).im :=
    (by norm_num : (1/50:ℝ)≤2*(48/100)/(14+1+2*(88/100))).trans hb.1
  have hu0 : (r64_axis b 1 r85_L14 (r79_line x y)).im≤(20:ℝ) :=
    hb.2.trans (by norm_num : (4:ℝ)/(2-2*(88/100))≤20)
  have hlo : (1/50:ℝ)≤(r64_axis b a r85_L14 (r79_line x y)).im := by
    rw [heq]
    have h := mul_le_mul_of_nonneg_right ha (show 0≤(r64_axis b 1 r85_L14
      (r79_line x y)).im by linarith)
    linarith only [h,hl0]
  have hhi : (r64_axis b a r85_L14 (r79_line x y)).im≤80 := by
    rw [heq]
    have h := mul_le_mul ha4 hu0 (show 0≤(r64_axis b 1 r85_L14
      (r79_line x y)).im by linarith) (by norm_num : (0:ℝ)≤4)
    linarith
  apply r84_log_from_height _ (1/50) 80 80 300
    (by norm_num) hlo hhi (by norm_num) (by norm_num)
  linarith [Real.pi_lt_d4,log128_le5]

theorem r85_trace14_tail_rate : Real.exp (-(2*Real.pi)*(1/5))≤(285/1000:ℝ) := by
  apply le_trans (Real.exp_le_exp.mpr
      (show -(2*Real.pi)*(1/5)≤ -(157/125:ℝ) by linarith [Real.pi_gt_d2]))
  exact r84_exp_neg_bound _ _ (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ,Nat.factorial])

namespace R85Profile41

def U (x y : ℝ) : ℝ := Real.log ‖modularLambdaH (r85_T41 (r79_line x y))‖

theorem reflected (x y : ℝ) (hy0 : -r85_H14<y) (hy1 : y<r85_H14) :
    U (-x) y=U x y := by
  have hz : |(r79_line x y).im|<r85_H14 := by
    rw [r79_line_im]
    exact abs_lt.mpr ⟨hy0,hy1⟩
  have he : r79_line (-x) y= -conj (r79_line x y) := by
    apply Complex.ext <;> simp [r79_line,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im] <;> ring
  unfold U
  rw [he]
  exact r85_T41_log_even _ hz

/-- Actual central tail needed by the trace-14 certificate, with
no supplied target pointwise or Fourier envelope. Finite point
intervals and the final source composition remain separate. -/
theorem r85_target_tail :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip r85_H14) ∧
      (∀ z∈goldberg_horizStrip r85_H14,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip r85_H14,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (r85_T41 z)) ∧
      (∀ j : ℤ,j≠0 → ‖r55_coeff (fun x => g (x:ℂ)) j‖≤660*(285/1000:ℝ)^j.natAbs) := by
  obtain ⟨hY,hE,hcos,hsin⟩ := r85_geometry14
  obtain ⟨k,g,hd,hp,hex,hreal⟩ := r85_T41_log
  have hH : 0<r85_H14 := by linarith
  have hr (x y : ℝ) (hy0 : -r85_H14<y) (hy1 : y<r85_H14) :
      (g (r79_line x y)).re=U x y+(2*Real.pi*(k:ℝ))*y := by
    have hh := hreal (r79_line x y) (r79_line_mem x y hy0 hy1)
    rw [r79_line_im] at hh
    exact hh
  have ha0 := Real.sqrt_nonneg (12:ℝ)
  have hasq := Real.sq_sqrt (show (0:ℝ)≤12 by norm_num)
  have ha : 1≤Real.sqrt 12 := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h ha0 (n := 2) (by decide)
    nlinarith only [hasq,hh]
  have ha4 : Real.sqrt 12≤4 := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤4) (n := 2) (by decide)
    nlinarith only [hasq,hh]
  have hhalf (y : ℝ) (hy0 : -r85_H14<y) (hy1 : y<r85_H14)
      (hc : (48/100:ℝ)≤Real.cos (r85_L14*y))
      (hs : |Real.sin (r85_L14*y)|≤(88/100:ℝ)) :
      ∀ x∈Icc (0:ℝ) 1, |U x y|≤300 := by
    intro x hx
    by_cases h : x≤1/2
    · exact r85_trace14_half_line 4 (Real.sqrt 12) x y ha ha4 hx.1 h hc hs
    · have he := r79_log_reflection_period g U (2*Real.pi*(k:ℝ)) hp hr reflected x y hy0 hy1
      rw [← he]
      exact r85_trace14_half_line 4 (Real.sqrt 12) (1-x) y ha ha4
        (by linarith [hx.2]) (by linarith) hc hs
  have hc' : (48/100:ℝ)≤Real.cos (r85_L14*(-(1/5))) := by
    rw [mul_neg,Real.cos_neg]; exact hcos
  have hs' : |Real.sin (r85_L14*(-(1/5)))|≤(88/100:ℝ) := by
    rw [mul_neg,Real.sin_neg,abs_neg]; exact hsin
  refine ⟨k,g,hd,hp,hex,?_⟩
  exact r85_central_decay hH g hd hp U (fun y => (2*Real.pi*(k:ℝ))*y) hr
    (1/5) 300 660 (285/1000) (by norm_num) hY
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    r85_trace14_tail_rate (by norm_num)
    (hhalf (1/5) (by linarith) hY hcos hsin)
    (hhalf (-(1/5)) (by linarith) (by linarith) hc' hs')

end R85Profile41

namespace R85Profile43

def U (x y : ℝ) : ℝ := Real.log ‖modularLambdaH (r85_T43 (r79_line x y))‖

theorem reflected (x y : ℝ) (hy0 : -r85_H14<y) (hy1 : y<r85_H14) :
    U (-x) y=U x y := by
  have hz : |(r79_line x y).im|<r85_H14 := by
    rw [r79_line_im]
    exact abs_lt.mpr ⟨hy0,hy1⟩
  have he : r79_line (-x) y= -conj (r79_line x y) := by
    apply Complex.ext <;> simp [r79_line,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im] <;> ring
  unfold U
  rw [he]
  exact r85_T43_log_even _ hz

/-- Actual central tail needed by the trace-14 certificate, with
no supplied target pointwise or Fourier envelope. Finite point
intervals and the final source composition remain separate. -/
theorem r85_target_tail :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip r85_H14) ∧
      (∀ z∈goldberg_horizStrip r85_H14,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip r85_H14,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (r85_T43 z)) ∧
      (∀ j : ℤ,j≠0 → ‖r55_coeff (fun x => g (x:ℂ)) j‖≤660*(285/1000:ℝ)^j.natAbs) := by
  obtain ⟨hY,hE,hcos,hsin⟩ := r85_geometry14
  obtain ⟨k,g,hd,hp,hex,hreal⟩ := r85_T43_log
  have hH : 0<r85_H14 := by linarith
  have hr (x y : ℝ) (hy0 : -r85_H14<y) (hy1 : y<r85_H14) :
      (g (r79_line x y)).re=U x y+(2*Real.pi*(k:ℝ))*y := by
    have hh := hreal (r79_line x y) (r79_line_mem x y hy0 hy1)
    rw [r79_line_im] at hh
    exact hh
  have ha0 := Real.sqrt_nonneg (4/3:ℝ)
  have hasq := Real.sq_sqrt (show (0:ℝ)≤4/3 by norm_num)
  have ha : 1≤Real.sqrt (4/3) := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h ha0 (n := 2) (by decide)
    nlinarith only [hasq,hh]
  have ha4 : Real.sqrt (4/3)≤4 := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤4) (n := 2) (by decide)
    nlinarith only [hasq,hh]
  have hhalf (y : ℝ) (hy0 : -r85_H14<y) (hy1 : y<r85_H14)
      (hc : (48/100:ℝ)≤Real.cos (r85_L14*y))
      (hs : |Real.sin (r85_L14*y)|≤(88/100:ℝ)) :
      ∀ x∈Icc (0:ℝ) 1, |U x y|≤300 := by
    intro x hx
    by_cases h : x≤1/2
    · exact r85_trace14_half_line 2 (Real.sqrt (4/3)) x y ha ha4 hx.1 h hc hs
    · have he := r79_log_reflection_period g U (2*Real.pi*(k:ℝ)) hp hr reflected x y hy0 hy1
      rw [← he]
      exact r85_trace14_half_line 2 (Real.sqrt (4/3)) (1-x) y ha ha4
        (by linarith [hx.2]) (by linarith) hc hs
  have hc' : (48/100:ℝ)≤Real.cos (r85_L14*(-(1/5))) := by
    rw [mul_neg,Real.cos_neg]; exact hcos
  have hs' : |Real.sin (r85_L14*(-(1/5)))|≤(88/100:ℝ) := by
    rw [mul_neg,Real.sin_neg,abs_neg]; exact hsin
  refine ⟨k,g,hd,hp,hex,?_⟩
  exact r85_central_decay hH g hd hp U (fun y => (2*Real.pi*(k:ℝ))*y) hr
    (1/5) 300 660 (285/1000) (by norm_num) hY
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    r85_trace14_tail_rate (by norm_num)
    (hhalf (1/5) (by linarith) hY hcos hsin)
    (hhalf (-(1/5)) (by linarith) (by linarith) hc' hs')

end R85Profile43

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r85_geometry14
#print axioms NoWanderingDomains.r85_trace14_half_line
#print axioms NoWanderingDomains.r85_trace14_tail_rate
#print axioms NoWanderingDomains.R85Profile41.reflected
#print axioms NoWanderingDomains.R85Profile41.r85_target_tail
#print axioms NoWanderingDomains.R85Profile43.reflected
#print axioms NoWanderingDomains.R85Profile43.r85_target_tail
