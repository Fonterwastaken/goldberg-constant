import R84FourierEnvelope
import ActualThetaEnvelope
import LeanCert.API.Bounds

namespace NoWanderingDomains
open Complex Set MeasureTheory
open scoped BigOperators ComplexConjugate
noncomputable section

/-- Exact imaginary part of the actual Möbius axis, in a form
that admits uniform continuous-line bounds without grid sampling. -/
theorem r84_axis_im_formula (b a L x y : ℝ)
    (hc : 0<Real.cos (L*y)) :
    (r64_axis b a L (r79_line x y)).im =
      2*a*Real.cos (L*y)/
        (Real.exp (L*x)+(Real.exp (L*x))⁻¹-2*Real.sin (L*y)) := by
  let e := Real.exp (L*x)
  let t := r64_axisT L (r79_line x y)
  have he : 0<e := Real.exp_pos _
  have hr : t.re= -e*Real.sin (L*y) := by
    simp [t,e,r64_axisT,r79_line,Complex.mul_re,Complex.mul_im,
      Complex.exp_re,Complex.exp_im] <;> ring
  have hi : t.im=e*Real.cos (L*y) := by
    simp [t,e,r64_axisT,r79_line,Complex.mul_re,Complex.mul_im,
      Complex.exp_re,Complex.exp_im] <;> ring
  have hden : 0<Complex.normSq (1+t) := by
    rw [Complex.normSq_pos]
    intro h
    have hh : t.im=0 := by
      simpa only [Complex.add_im,Complex.one_im,zero_add,Complex.zero_im] using congrArg Complex.im h
    rw [hi] at hh
    exact (ne_of_gt (mul_pos he hc)) hh
  have hD : Complex.normSq (1+t)=1+e^2-2*e*Real.sin (L*y) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,zero_add,hr,hi]
    have hs := Real.sin_sq_add_cos_sq (L*y)
    linear_combination (e^2)*hs
  have him : (r64_axis b a L (r79_line x y)).im =
      2*a*t.im/Complex.normSq (1+t) := by
    change ((b:ℂ)+(a:ℂ)*(t-1)/(1+t)).im=_
    simp only [Complex.add_re,Complex.add_im,Complex.div_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.one_re,Complex.one_im,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
    ring
  rw [him,hi,hD]
  change 2*a*(e*Real.cos (L*y))/(1+e^2-2*e*Real.sin (L*y)) =
    2*a*Real.cos (L*y)/(e+e⁻¹-2*Real.sin (L*y))
  have hd : 0<1+e^2-2*e*Real.sin (L*y) := by simpa only [hD] using hden
  have hfac : e*(e+e⁻¹-2*Real.sin (L*y))=1+e^2-2*e*Real.sin (L*y) := by
    field_simp [he.ne'] <;> ring
  have hd' : e+e⁻¹-2*Real.sin (L*y)≠0 := by
    intro h
    rw [h,mul_zero] at hfac
    linarith
  apply (div_eq_div_iff hd.ne' hd').2
  rw [← hfac]
  ring

/-- Uniform height box over an entire half-period. Reflection of
the actual log, not an assumed symmetry of a source map, extends
this estimate to the other half. -/
theorem r84_axis_height_box (b a L x y K c s : ℝ)
    (ha : 1≤a) (ha2 : a≤2) (hL : 0<L)
    (hx : 0≤x) (hx2 : x≤1/2)
    (hK : 1≤K) (hE : Real.exp (L/2)≤K)
    (hc : 0<c) (hcos : c≤Real.cos (L*y))
    (hs : 0≤s) (hs1 : s<1) (hsin : |Real.sin (L*y)|≤s) :
    2*c/(K+1+2*s)≤(r64_axis b a L (r79_line x y)).im ∧
    (r64_axis b a L (r79_line x y)).im≤4/(2-2*s) := by
  let e := Real.exp (L*x)
  let D := e+e⁻¹-2*Real.sin (L*y)
  have he : 0<e := Real.exp_pos _
  have he1 : 1≤e := by
    dsimp [e]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hL.le hx)
  have heK : e≤K := by
    dsimp [e]
    apply le_trans (Real.exp_le_exp.mpr ?_) hE
    linarith only [mul_le_mul_of_nonneg_left hx2 hL.le]
  have hei : e⁻¹≤1 := by
    rw [← one_div]
    exact (div_le_iff₀ he).2 (by simpa using he1)
  have hsum : 2≤e+e⁻¹ := by
    have hh : e+e⁻¹=(e^2+1)/e := by field_simp [he.ne'] <;> ring
    rw [hh]
    apply (le_div_iff₀ he).2
    nlinarith only [sq_nonneg (e-1)]
  have hsine := abs_le.mp hsin
  have hDlo : 2-2*s≤D := by dsimp [D]; linarith only [hsum,hsine.2]
  have hDhi : D≤K+1+2*s := by dsimp [D]; linarith only [heK,hei,hsine.1]
  have hDpos : 0<D := lt_of_lt_of_le (by linarith) hDlo
  have hden : 0<K+1+2*s := by linarith
  have hcospos := hc.trans_le hcos
  have hnlo : 2*c≤2*a*Real.cos (L*y) := by
    have hh := mul_le_mul_of_nonneg_right ha hcospos.le
    linarith only [hh,hcos]
  have hnhi : 2*a*Real.cos (L*y)≤4 := by
    have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one (L*y)) (show 0≤a by linarith)
    nlinarith only [hh,ha2]
  have heq : (r64_axis b a L (r79_line x y)).im=2*a*Real.cos (L*y)/D :=
    r84_axis_im_formula b a L x y hcospos
  rw [heq]
  constructor
  · calc
      _ ≤ (2*a*Real.cos (L*y))/(K+1+2*s) :=
        div_le_div_of_nonneg_right hnlo hden.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hDpos hDhi
  · calc
      _ ≤ 4/D := div_le_div_of_nonneg_right hnhi hDpos.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by linarith) hDlo

/-- Direct application of the actual global lambda envelope to
an actual axis height box; no coefficient premise. -/
theorem r84_log_from_height (τ : ℂ) (lo hi B C : ℝ)
    (hlo : 0<lo) (hl : lo≤τ.im) (hu : τ.im≤hi)
    (hB1 : hi≤B) (hB2 : 1/lo≤B)
    (hC : Real.pi*B+Real.log 128≤C) :
    |Real.log ‖modularLambdaH τ‖|≤C := by
  let v : UpperHalfPlane := ⟨τ,hlo.trans_le hl⟩
  have hm : max τ.im (1/τ.im)≤B := by
    apply max_le
    · exact hu.trans hB1
    · exact (div_le_div_of_nonneg_left (by norm_num) hlo hl).trans hB2
  have hh := r51_actual_global_envelope v
  change |Real.log ‖modularLambdaH τ‖|≤Real.pi*max τ.im (1/τ.im)+Real.log 128 at hh
  exact hh.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hm Real.pi_pos.le) _).trans hC)

private theorem r84_log128 : Real.log 128≤5 := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<128)).2
  exact (by norm_num [Finset.sum_range_succ,Nat.factorial] :
    (128:ℝ)≤∑ i∈Finset.range 10,(5:ℝ)^i/(Nat.factorial i:ℝ)).trans
    (Real.sum_le_exp_of_nonneg (by norm_num) 10)

open LeanCert.Core LeanCert.API.Bounds
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def cQ (q : ℚ) : Expr := .const q
private def eL (k : ℚ) : Expr := .mul (cQ 2) (.log (.add (cQ k) (.var 0)))
private def eAng (k Y : ℚ) : Expr := .mul (eL k) (cQ Y)
private def prec : LeanCert.PrecisionOptions :=
  {dyadicExponent := -100, taylorDepth := 60}
private def box8 : IntervalRat := ⟨28284/10000,28285/10000,by norm_num⟩
private def box24 : IntervalRat := ⟨48989/10000,48990/10000,by norm_num⟩

private theorem root8_mem : Real.sqrt 8 ∈ box8 := by
  have hn := Real.sqrt_nonneg (8:ℝ)
  have hs := Real.sq_sqrt (show (0:ℝ)≤8 by norm_num)
  change ((28284/10000:ℚ):ℝ)≤Real.sqrt 8 ∧ Real.sqrt 8≤((28285/10000:ℚ):ℝ)
  norm_num only [Rat.cast_div,Rat.cast_ofNat]
  constructor
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<(28284/10000:ℝ)+Real.sqrt 8 by linarith)
    nlinarith only [hs,hh]
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<Real.sqrt 8+(28285/10000:ℝ) by linarith)
    nlinarith only [hs,hh]

private theorem root24_mem : Real.sqrt 24 ∈ box24 := by
  have hn := Real.sqrt_nonneg (24:ℝ)
  have hs := Real.sq_sqrt (show (0:ℝ)≤24 by norm_num)
  change ((48989/10000:ℚ):ℝ)≤Real.sqrt 24 ∧ Real.sqrt 24≤((48990/10000:ℚ):ℝ)
  norm_num only [Rat.cast_div,Rat.cast_ofNat]
  constructor
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<(48989/10000:ℝ)+Real.sqrt 24 by linarith)
    nlinarith only [hs,hh]
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<Real.sqrt 24+(48990/10000:ℝ) by linarith)
    nlinarith only [hs,hh]

private theorem upper8 (e : Expr) (q : ℚ)
    (h : checkUpperBound e box8 q prec=true) :
    e.eval (fun _ => Real.sqrt 8)≤(q:ℝ) :=
  verifyUpperBound h (Real.sqrt 8) root8_mem
private theorem lower8 (e : Expr) (q : ℚ)
    (h : checkLowerBound e box8 q prec=true) :
    (q:ℝ)≤e.eval (fun _ => Real.sqrt 8) :=
  verifyLowerBound h (Real.sqrt 8) root8_mem
private theorem upper24 (e : Expr) (q : ℚ)
    (h : checkUpperBound e box24 q prec=true) :
    e.eval (fun _ => Real.sqrt 24)≤(q:ℝ) :=
  verifyUpperBound h (Real.sqrt 24) root24_mem
private theorem lower24 (e : Expr) (q : ℚ)
    (h : checkLowerBound e box24 q prec=true) :
    (q:ℝ)≤e.eval (fun _ => Real.sqrt 24) :=
  verifyLowerBound h (Real.sqrt 24) root24_mem

/-- Kernel-checkable scalar geometry for the actual profile 21. -/
theorem r84_geometry21 :
    (2/5:ℝ)<r66_H21 ∧ Real.exp (r66_L21/2)≤6 ∧
    (14/100:ℝ)≤Real.cos (r66_L21*(2/5)) ∧
    |Real.sin (r66_L21*(2/5))|≤(99/100:ℝ) := by
  have hL := upper8 (eL 3) (71/20) (by decide +kernel)
  have hc := lower8 (.cos (eAng 3 (2/5))) (14/100) (by decide +kernel)
  have hs1 := upper8 (.sin (eAng 3 (2/5))) (99/100) (by decide +kernel)
  have hs0 := lower8 (.sin (eAng 3 (2/5))) (0) (by decide +kernel)
  have hL' : r66_L21≤(71/20:ℝ) := by
    simpa [eL,cQ,r66_L21] using hL
  have hc' : (14/100:ℝ)≤Real.cos (r66_L21*(2/5)) := by
    simpa [eAng,eL,cQ,r66_L21] using hc
  have hs1' : Real.sin (r66_L21*(2/5))≤(99/100:ℝ) := by
    simpa [eAng,eL,cQ,r66_L21] using hs1
  have hs0' : 0≤Real.sin (r66_L21*(2/5)) := by
    simpa [eAng,eL,cQ,r66_L21] using hs0
  have hLp := r66_L21_pos
  have hH : (2/5:ℝ)<r66_H21 := by
    unfold r66_H21
    apply (lt_div_iff₀ (show 0<2*r66_L21 by positivity)).2
    linarith [Real.pi_gt_d2,hL']
  have hExp : Real.exp (r66_L21/2)≤6 := by
    have he : r66_L21/2=Real.log (3+Real.sqrt 8) := by unfold r66_L21; ring
    rw [he,Real.exp_log (by positivity)]
    have hn := Real.sqrt_nonneg (8:ℝ)
    have hsq := Real.sq_sqrt (show (0:ℝ)≤8 by norm_num)
    by_contra! h
    have hh := mul_pos (show 0<Real.sqrt 8-3 by linarith) (show 0<Real.sqrt 8+3 by linarith)
    nlinarith only [hsq,hh]
  exact ⟨hH,hExp,hc',abs_le.mpr ⟨by linarith,hs1'⟩⟩

namespace R79Profile21

/-- Actual line bounds for both outer heights, uniformly for all
x in [0,1]. This statement has no supplied Fourier or geometric
pointwise bounds; the arithmetic comparisons use the exact checker. -/
theorem r84_outer_lines :
    (2/5:ℝ)<r66_H21 ∧
    (∀ x∈Icc (0:ℝ) 1, |U x (2/5)|≤700) ∧
    (∀ x∈Icc (0:ℝ) 1, |U x (-(2/5))|≤700) := by
  obtain ⟨hY,hE,hcos,hsin⟩ := r84_geometry21
  obtain ⟨k,g,hd,hp,hex,hreal⟩ := r66_T21_log
  have hr (x y : ℝ) (hy0 : -r66_H21<y) (hy1 : y<r66_H21) :
      (g (r79_line x y)).re=U x y+(2*Real.pi*(k:ℝ))*y := by
    have hh := hreal (r79_line x y) (r79_line_mem x y hy0 hy1)
    rw [r79_line_im] at hh
    exact hh
  have ha0 := Real.sqrt_nonneg (2:ℝ)
  have hasq := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have ha : 1≤Real.sqrt 2 := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h ha0 (n := 2) (by decide)
    nlinarith only [hasq,hh]
  have ha2 : Real.sqrt 2≤2 := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤2) (n := 2) (by decide)
    nlinarith only [hasq,hh]
  have hb (x y : ℝ) (hx : 0≤x) (hx2 : x≤1/2)
      (hc : (14/100:ℝ)≤Real.cos (r66_L21*y))
      (hs : |Real.sin (r66_L21*y)|≤(99/100:ℝ)) :
      |U x y|≤700 := by
    have hh := r84_axis_height_box 2 (Real.sqrt 2) r66_L21 x y 6 (14/100) (99/100)
      ha ha2 r66_L21_pos hx hx2 (by norm_num) hE (by norm_num) hc
      (by norm_num) (by norm_num) hs
    have hl : (1/200:ℝ)≤(r66_T21 (r79_line x y)).im :=
      (by norm_num : (1/200:ℝ)≤2*(14/100)/(6+1+2*(99/100))).trans hh.1
    have hu : (r66_T21 (r79_line x y)).im≤200 :=
      hh.2.trans (by norm_num : (4:ℝ)/(2-2*(99/100))≤200)
    unfold U
    apply r84_log_from_height _ (1/200) 200 200 700
      (by norm_num) hl hu (by norm_num) (by norm_num)
    linarith [Real.pi_lt_d4,r84_log128]
  have hhalf (y : ℝ) (hy0 : -r66_H21<y) (hy1 : y<r66_H21)
      (hc : (14/100:ℝ)≤Real.cos (r66_L21*y))
      (hs : |Real.sin (r66_L21*y)|≤(99/100:ℝ)) :
      ∀ x∈Icc (0:ℝ) 1, |U x y|≤700 := by
    intro x hx
    by_cases h : x≤1/2
    · exact hb x y hx.1 h hc hs
    · have he := r79_log_reflection_period g U (2*Real.pi*(k:ℝ)) hp hr reflected x y hy0 hy1
      rw [← he]
      exact hb (1-x) y (by linarith [hx.2]) (by linarith) hc hs
  have hcos' : (14/100:ℝ)≤Real.cos (r66_L21*(-(2/5))) := by
    rw [mul_neg,Real.cos_neg]; exact hcos
  have hsin' : |Real.sin (r66_L21*(-(2/5)))|≤(99/100:ℝ) := by
    rw [mul_neg,Real.sin_neg,abs_neg]; exact hsin
  exact ⟨hY,hhalf (2/5) (by linarith) hY hcos hsin,
    hhalf (-(2/5)) (by linarith) (by linarith) hcos' hsin'⟩

/-- Actual modular Fourier boxes, with no supplied line, coefficient,
DFT or inversion hypotheses. The result is a target-log statement;
identifying a general source configuration still requires monodromy. -/
theorem r84_actual_boxes :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip r66_H21) ∧
      (∀ z∈goldberg_horizStrip r66_H21,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip r66_H21,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (r66_T21 z)) ∧
      ((DFT65_21.lowerQ false 0:ℝ)≤r79_A g false 0 ∧ r79_A g false 0≤(DFT65_21.upperQ false 0:ℝ)) ∧
      (∀ s n, 0<n → n≤16 →
        (DFT65_21.lowerQ s n:ℝ)≤r79_A g s n ∧ r79_A g s n≤(DFT65_21.upperQ s n:ℝ)) := by
  obtain ⟨hY,hplus,hminus⟩ := r84_outer_lines
  exact r84_boxes_from_lines hY hplus hminus

end R79Profile21

/-- Kernel-checkable scalar geometry for the actual profile 32. -/
theorem r84_geometry32 :
    (1/4:ℝ)<r64_H31 ∧ Real.exp (r64_L31/2)≤10 ∧
    (4/10:ℝ)≤Real.cos (r64_L31*(1/4)) ∧
    |Real.sin (r64_L31*(1/4))|≤(92/100:ℝ) := by
  have hL := upper24 (eL 5) (23/5) (by decide +kernel)
  have hc := lower24 (.cos (eAng 5 (1/4))) (4/10) (by decide +kernel)
  have hs1 := upper24 (.sin (eAng 5 (1/4))) (92/100) (by decide +kernel)
  have hs0 := lower24 (.sin (eAng 5 (1/4))) (0) (by decide +kernel)
  have hL' : r64_L31≤(23/5:ℝ) := by
    simpa [eL,cQ,r64_L31] using hL
  have hc' : (4/10:ℝ)≤Real.cos (r64_L31*(1/4)) := by
    simpa [eAng,eL,cQ,r64_L31] using hc
  have hs1' : Real.sin (r64_L31*(1/4))≤(92/100:ℝ) := by
    simpa [eAng,eL,cQ,r64_L31] using hs1
  have hs0' : 0≤Real.sin (r64_L31*(1/4)) := by
    simpa [eAng,eL,cQ,r64_L31] using hs0
  have hLp := r64_L31_pos
  have hH : (1/4:ℝ)<r64_H31 := by
    unfold r64_H31
    apply (lt_div_iff₀ (show 0<2*r64_L31 by positivity)).2
    linarith [Real.pi_gt_d2,hL']
  have hExp : Real.exp (r64_L31/2)≤10 := by
    have he : r64_L31/2=Real.log (5+Real.sqrt 24) := by unfold r64_L31; ring
    rw [he,Real.exp_log (by positivity)]
    have hn := Real.sqrt_nonneg (24:ℝ)
    have hsq := Real.sq_sqrt (show (0:ℝ)≤24 by norm_num)
    by_contra! h
    have hh := mul_pos (show 0<Real.sqrt 24-5 by linarith) (show 0<Real.sqrt 24+5 by linarith)
    nlinarith only [hsq,hh]
  exact ⟨hH,hExp,hc',abs_le.mpr ⟨by linarith,hs1'⟩⟩

namespace R79Profile32

/-- Actual line bounds for both outer heights, uniformly for all
x in [0,1]. This statement has no supplied Fourier or geometric
pointwise bounds; the arithmetic comparisons use the exact checker. -/
theorem r84_outer_lines :
    (1/4:ℝ)<r64_H31 ∧
    (∀ x∈Icc (0:ℝ) 1, |U x (1/4)|≤300) ∧
    (∀ x∈Icc (0:ℝ) 1, |U x (-(1/4))|≤300) := by
  obtain ⟨hY,hE,hcos,hsin⟩ := r84_geometry32
  obtain ⟨k,g,hd,hp,hex,hreal⟩ := r66_T32_log
  have hr (x y : ℝ) (hy0 : -r64_H31<y) (hy1 : y<r64_H31) :
      (g (r79_line x y)).re=U x y+(2*Real.pi*(k:ℝ))*y := by
    have hh := hreal (r79_line x y) (r79_line_mem x y hy0 hy1)
    rw [r79_line_im] at hh
    exact hh
  have ha0 := Real.sqrt_nonneg (3/2:ℝ)
  have hasq := Real.sq_sqrt (show (0:ℝ)≤3/2 by norm_num)
  have ha : 1≤Real.sqrt (3/2) := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h ha0 (n := 2) (by decide)
    nlinarith only [hasq,hh]
  have ha2 : Real.sqrt (3/2)≤2 := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤2) (n := 2) (by decide)
    nlinarith only [hasq,hh]
  have hb (x y : ℝ) (hx : 0≤x) (hx2 : x≤1/2)
      (hc : (4/10:ℝ)≤Real.cos (r64_L31*y))
      (hs : |Real.sin (r64_L31*y)|≤(92/100:ℝ)) :
      |U x y|≤300 := by
    have hh := r84_axis_height_box 2 (Real.sqrt (3/2)) r64_L31 x y 10 (4/10) (92/100)
      ha ha2 r64_L31_pos hx hx2 (by norm_num) hE (by norm_num) hc
      (by norm_num) (by norm_num) hs
    have hl : (1/50:ℝ)≤(r66_T32 (r79_line x y)).im :=
      (by norm_num : (1/50:ℝ)≤2*(4/10)/(10+1+2*(92/100))).trans hh.1
    have hu : (r66_T32 (r79_line x y)).im≤50 :=
      hh.2.trans (by norm_num : (4:ℝ)/(2-2*(92/100))≤50)
    unfold U
    apply r84_log_from_height _ (1/50) 50 50 300
      (by norm_num) hl hu (by norm_num) (by norm_num)
    linarith [Real.pi_lt_d4,r84_log128]
  have hhalf (y : ℝ) (hy0 : -r64_H31<y) (hy1 : y<r64_H31)
      (hc : (4/10:ℝ)≤Real.cos (r64_L31*y))
      (hs : |Real.sin (r64_L31*y)|≤(92/100:ℝ)) :
      ∀ x∈Icc (0:ℝ) 1, |U x y|≤300 := by
    intro x hx
    by_cases h : x≤1/2
    · exact hb x y hx.1 h hc hs
    · have he := r79_log_reflection_period g U (2*Real.pi*(k:ℝ)) hp hr reflected x y hy0 hy1
      rw [← he]
      exact hb (1-x) y (by linarith [hx.2]) (by linarith) hc hs
  have hcos' : (4/10:ℝ)≤Real.cos (r64_L31*(-(1/4))) := by
    rw [mul_neg,Real.cos_neg]; exact hcos
  have hsin' : |Real.sin (r64_L31*(-(1/4)))|≤(92/100:ℝ) := by
    rw [mul_neg,Real.sin_neg,abs_neg]; exact hsin
  exact ⟨hY,hhalf (1/4) (by linarith) hY hcos hsin,
    hhalf (-(1/4)) (by linarith) (by linarith) hcos' hsin'⟩

/-- Actual modular Fourier boxes, with no supplied line, coefficient,
DFT or inversion hypotheses. The result is a target-log statement;
identifying a general source configuration still requires monodromy. -/
theorem r84_actual_boxes :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip r64_H31) ∧
      (∀ z∈goldberg_horizStrip r64_H31,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip r64_H31,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (r66_T32 z)) ∧
      ((DFT65_32.lowerQ false 0:ℝ)≤r79_A g false 0 ∧ r79_A g false 0≤(DFT65_32.upperQ false 0:ℝ)) ∧
      (∀ s n, 0<n → n≤16 →
        (DFT65_32.lowerQ s n:ℝ)≤r79_A g s n ∧ r79_A g s n≤(DFT65_32.upperQ s n:ℝ)) := by
  obtain ⟨hY,hplus,hminus⟩ := r84_outer_lines
  exact r84_boxes_from_lines hY hplus hminus

end R79Profile32

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r84_axis_im_formula
#print axioms NoWanderingDomains.r84_axis_height_box
#print axioms NoWanderingDomains.r84_log_from_height
#print axioms NoWanderingDomains.r84_geometry21
#print axioms NoWanderingDomains.r84_geometry32
#print axioms NoWanderingDomains.R79Profile21.r84_outer_lines
#print axioms NoWanderingDomains.R79Profile32.r84_outer_lines

#print axioms NoWanderingDomains.R79Profile21.r84_actual_boxes

#print axioms NoWanderingDomains.R79Profile32.r84_actual_boxes
