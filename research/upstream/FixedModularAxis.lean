import ModularPeriodicLog

namespace NoWanderingDomains
open Complex Set Matrix
open scoped MatrixGroups ComplexConjugate
noncomputable section

/-- All three remaining oriented words use this same axis formula. -/
def r64_axis (c a L : ℝ) (w : ℂ) : ℂ :=
  let t := Complex.I * Complex.exp ((L:ℂ)*w)
  (c:ℂ)+(a:ℂ)*(t-1)/(1+t)

def r64_axisT (L : ℝ) (w : ℂ) : ℂ :=
  Complex.I * Complex.exp ((L:ℂ)*w)

theorem r64_axisT_im (L : ℝ) (w : ℂ) :
    (r64_axisT L w).im = Real.exp (L*w.re)*Real.cos (L*w.im) := by
  simp [r64_axisT,Complex.mul_im,Complex.mul_re,Complex.exp_re]
  <;> ring

/-- The axis maps its genuine target strip into the upper half-plane.
In particular its denominator cannot vanish on that strip. -/
theorem r64_axis_positive (c a L : ℝ) (w : ℂ)
    (ha : 0<a) (hL : 0<L)
    (hw : |w.im|<Real.pi/(2*L)) :
    0<(r64_axis c a L w).im := by
  let t := r64_axisT L w
  have hh : |L*w.im|<Real.pi/2 := by
    rw [abs_mul,abs_of_pos hL]
    have h := (lt_div_iff₀ (show 0<2*L by positivity)).1 hw
    linarith only [h]
  have hcos : 0<Real.cos (L*w.im) :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2⟩
  have ht : 0<t.im := by dsimp [t]; rw [r64_axisT_im]; positivity
  have hden : 0<Complex.normSq (1+t) := by
    rw [Complex.normSq_pos]
    intro he
    have him := congrArg Complex.im he
    simp [Complex.add_im] at him
    linarith
  have he : (r64_axis c a L w).im = 2*a*t.im/Complex.normSq (1+t) := by
    change ((c:ℂ)+(a:ℂ)*(t-1)/(1+t)).im=_
    simp only [Complex.add_re,Complex.add_im,Complex.div_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.one_re,Complex.one_im,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
    ring
  rw [he]
  positivity

/-- Reflection of the actual Möbius-axis expression. It does not use
a choice of logarithm or symmetry of the source map. -/
theorem r64_axis_reflect (c a L : ℝ) (w : ℂ)
    (ht : 1+r64_axisT L w≠0) :
    r64_axis c a L (-conj w)=2*(c:ℂ)-conj (r64_axis c a L w) := by
  let t := r64_axisT L w
  have ht0 : t≠0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  have hc0 : conj t≠0 := by simpa using ht0
  have hc : 1+conj t≠0 := by
    intro hz
    apply ht
    have hh := congrArg (fun z : ℂ => conj z) hz
    simpa [t] using hh
  have htr : r64_axisT L (-conj w)=(conj t)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hc0).2
    dsimp [t,r64_axisT]
    have harg : (L:ℂ)*(-conj w) = -conj ((L:ℂ)*w) := by
      simp [map_mul] <;> ring
    have hconj : conj (Complex.I * Complex.exp ((L:ℂ)*w)) =
        -Complex.I * Complex.exp (conj ((L:ℂ)*w)) := by
      rw [map_mul,Complex.conj_I,← Complex.exp_conj]
    rw [harg,Complex.exp_neg,hconj]
    have hne := Complex.exp_ne_zero (conj ((L:ℂ)*w))
    calc
      _ = -(Complex.I*Complex.I)*((Complex.exp (conj ((L:ℂ)*w)))⁻¹ *
          Complex.exp (conj ((L:ℂ)*w))) := by ring
      _ = 1 := by rw [← pow_two,Complex.I_sq,inv_mul_cancel₀ hne]; norm_num
  change (c:ℂ)+(a:ℂ)*(r64_axisT L (-conj w)-1)/
      (1+r64_axisT L (-conj w))=2*(c:ℂ)-conj ((c:ℂ)+(a:ℂ)*(t-1)/(1+t))
  rw [htr]
  have hcform : conj ((c:ℂ)+(a:ℂ)*(t-1)/(1+t)) =
      (c:ℂ)+(a:ℂ)*(conj t-1)/(1+conj t) := by
    simp [map_add,map_sub,map_mul,map_div,Complex.conj_ofReal]
  rw [hcform]
  have hi : 1+(conj t)⁻¹≠0 := by
    intro he
    apply hc
    have hh := congrArg (fun z : ℂ => z*conj t) he
    change (1+(conj t)⁻¹)*conj t=0*conj t at hh
    rw [add_mul,one_mul,inv_mul_cancel₀ hc0,zero_mul,add_comm] at hh
    exact hh
  have hfrac : ((conj t)⁻¹-1)/(1+(conj t)⁻¹) =
      -(conj t-1)/(1+conj t) := by
    have hnum : ((conj t)⁻¹-1)*conj t=1-conj t := by
      rw [sub_mul,inv_mul_cancel₀ hc0,one_mul]
    have hden : (1+(conj t)⁻¹)*conj t=1+conj t := by
      rw [add_mul,one_mul,inv_mul_cancel₀ hc0,add_comm]
    calc
      _ = (((conj t)⁻¹-1)*conj t)/((1+(conj t)⁻¹)*conj t) := by
        rw [mul_div_mul_right _ _ hc0]
      _ = _ := by rw [hnum,hden]; ring
  -- Use the equivalent cross-multiplication directly, avoiding
  -- simplification of inverses underneath the conjugation.
  rw [mul_div_assoc,hfrac]
  ring

/-- Algebraic diagonalization of the deck matrix. The eigenvalues
are k+m*a and k-m*a; their product is one. This single identity
covers W31, W32 and W21. -/
theorem r64_axis_mobius (c a k m t : ℂ)
    (hdet : k^2-m^2*a^2=1)
    (h1 : 1+t≠0)
    (h2 : 1+(k+m*a)^2*t≠0)
    (h3 : m*(c+a*(t-1)/(1+t))+k-m*c≠0) :
    c+a*((k+m*a)^2*t-1)/(1+(k+m*a)^2*t) =
      ((k+m*c)*(c+a*(t-1)/(1+t))-m*(c^2-a^2))/
      (m*(c+a*(t-1)/(1+t))+k-m*c) := by
  have hp : (k+m*a)*(k-m*a)=1 := by linear_combination hdet
  apply (eq_div_iff h3).2
  generalize hD : 1+t = D at h1 ⊢
  generalize hE : 1+(k+m*a)^2*t = E at h2 ⊢
  field_simp [h1,h2]
  rw [← hD,← hE]
  linear_combination (2*a*t*(a*m+k))*hdet


/-- The actual denominator is nonzero throughout the axis strip. -/
theorem r64_axisT_positive (L : ℝ) (w : ℂ) (hL : 0<L)
    (hw : |w.im|<Real.pi/(2*L)) : 0<(r64_axisT L w).im := by
  have hh : |L*w.im|<Real.pi/2 := by
    rw [abs_mul,abs_of_pos hL]
    have h := (lt_div_iff₀ (show 0<2*L by positivity)).1 hw
    linarith only [h]
  have hcos : 0<Real.cos (L*w.im) :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2⟩
  rw [r64_axisT_im]
  positivity

theorem r64_axisT_den (L : ℝ) (w : ℂ) (hL : 0<L)
    (hw : |w.im|<Real.pi/(2*L)) : 1+r64_axisT L w≠0 := by
  intro he
  have hh := congrArg Complex.im he
  have hp := r64_axisT_positive L w hL hw
  simp at hh
  linarith

theorem r64_axis_differentiable (c a L : ℝ) (w : ℂ)
    (hL : 0<L) (hw : |w.im|<Real.pi/(2*L)) :
    DifferentiableAt ℂ (r64_axis c a L) w := by
  have ht : DifferentiableAt ℂ (r64_axisT L) w := by
    unfold r64_axisT
    fun_prop
  have hd : 1+r64_axisT L w≠0 := r64_axisT_den L w hL hw
  change DifferentiableAt ℂ (fun z => (c:ℂ)+(a:ℂ)*
    (r64_axisT L z-1)/(1+r64_axisT L z)) w
  have hc : DifferentiableAt ℂ (fun _ : ℂ => (c:ℂ)) w := differentiableAt_const _
  have ha : DifferentiableAt ℂ (fun _ : ℂ => (a:ℂ)) w := differentiableAt_const _
  have hOne : DifferentiableAt ℂ (fun _ : ℂ => (1:ℂ)) w := differentiableAt_const _
  exact hc.add ((ha.mul (ht.sub hOne)).div (hOne.add ht) hd)

/-- Translation by one period in the actual complex strip is the
diagonal dilation in the axis coordinate. -/
theorem r64_axisT_shift (L : ℝ) (w : ℂ) :
    r64_axisT L (w+1)=(Real.exp L:ℂ)*r64_axisT L w := by
  unfold r64_axisT
  rw [mul_add,mul_one,Complex.exp_add,Complex.ofReal_exp]
  ring

/-- Apply the exact algebraic identity to the actual holomorphic
axis, not an arbitrary pair of points. -/
theorem r64_axis_deck (c a L k m : ℝ) (w : ℂ)
    (ha : 0<a) (hL : 0<L) (hm : 0<m)
    (hdet : k^2-m^2*a^2=1)
    (he : Real.exp L=(k+m*a)^2)
    (hw : |w.im|<Real.pi/(2*L)) :
    r64_axis c a L (w+1) =
      (((k:ℂ)+(m:ℂ)*c)*r64_axis c a L w-(m:ℂ)*((c:ℂ)^2-(a:ℂ)^2))/
      ((m:ℂ)*r64_axis c a L w+(k:ℂ)-(m:ℂ)*c) := by
  have hw' : |(w+1).im|<Real.pi/(2*L) := by simpa using hw
  have h1 := r64_axisT_den L w hL hw
  have h2 := r64_axisT_den L (w+1) hL hw'
  have ht := r64_axisT_shift L w
  rw [he] at ht
  push_cast at ht
  rw [ht] at h2
  have h3 : (m:ℂ)*r64_axis c a L w+(k:ℂ)-(m:ℂ)*c≠0 := by
    intro hz
    have hh := congrArg Complex.im hz
    have hpos := mul_pos hm (r64_axis_positive c a L w ha hL hw)
    have him : (m:ℝ)*(r64_axis c a L w).im=0 := by
      simpa only [Complex.mul_im,Complex.add_im,Complex.sub_im,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_mul,add_zero,sub_zero,zero_add,Complex.zero_im] using hh
    linarith only [him,hpos]
  have hc : (k:ℂ)^2-(m:ℂ)^2*(a:ℂ)^2=1 := by exact_mod_cast hdet
  change (c:ℂ)+(a:ℂ)*(r64_axisT L (w+1)-1)/(1+r64_axisT L (w+1))=_
  rw [ht]
  exact r64_axis_mobius (c:ℂ) (a:ℂ) (k:ℂ) (m:ℂ) (r64_axisT L w)
    hc h1 h2 h3


/-- The concrete matrix of the (3,1) positive monodromy. -/
def r64_W31 : SL(2,ℤ) := ⟨!![11,-6;2,-1],by norm_num [Matrix.det_fin_two]⟩

theorem r64_W31_mem : r64_W31∈CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  decide

def r64_L31 : ℝ := 2*Real.log (5+Real.sqrt 24)
def r64_H31 : ℝ := Real.pi/(2*r64_L31)
def r64_T31 : ℂ → ℂ := r64_axis 3 (Real.sqrt 6) r64_L31

theorem r64_L31_pos : 0<r64_L31 := by
  unfold r64_L31
  have hh : (1:ℝ)<5+Real.sqrt 24 := by linarith [Real.sqrt_nonneg (24:ℝ)]
  exact mul_pos (by norm_num) (Real.log_pos hh)

theorem r64_T31_deck (w : ℂ) (hw : |w.im|<r64_H31) :
    r64_T31 (w+1)=(11*r64_T31 w-6)/(2*r64_T31 w-1) := by
  have ha : 0<Real.sqrt (6:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs : (Real.sqrt (6:ℝ))^2=6 := Real.sq_sqrt (by norm_num)
  have hs24 : Real.sqrt (24:ℝ)=2*Real.sqrt 6 := by
    rw [show (24:ℝ)=4*6 by norm_num,Real.sqrt_mul (by norm_num)]
    rw [← show (2:ℝ)^2=4 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
  have he : Real.exp r64_L31=(5+2*Real.sqrt 6)^2 := by
    unfold r64_L31
    rw [two_mul,Real.exp_add,Real.exp_log (by positivity),hs24]
    ring
  have h := r64_axis_deck 3 (Real.sqrt 6) r64_L31 5 2 w
    ha r64_L31_pos (by norm_num) (by nlinarith only [hs]) he hw
  change r64_T31 (w+1) = _ at h
  have hsc : ((Real.sqrt (6:ℝ):ℝ):ℂ)^2=6 := by exact_mod_cast hs
  norm_num at h
  norm_num [hsc] at h
  convert h using 1 <;> unfold r64_T31 <;> ring

/-- Apply the checked modular periodic-log theorem to the concrete
axis used by the 22 actual samples. The deck relation is derived here
rather than assumed as an input. -/
theorem r64_T31_log :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip r64_H31) ∧
      (∀ z∈goldberg_horizStrip r64_H31,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip r64_H31,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (r64_T31 z)) ∧
      (∀ z∈goldberg_horizStrip r64_H31,
        (g z).re=Real.log ‖modularLambdaH (r64_T31 z)‖+2*Real.pi*(k:ℝ)*z.im) := by
  have hH : 0<r64_H31 := div_pos Real.pi_pos (mul_pos (by norm_num) r64_L31_pos)
  have ha : 0<Real.sqrt (6:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hstrip (z : ℂ) (hz : z∈goldberg_horizStrip r64_H31) : |z.im|<r64_H31 :=
    abs_lt.mpr hz
  have hu (z : ℂ) (hz : z∈goldberg_horizStrip r64_H31) : 0<(r64_T31 z).im :=
    r64_axis_positive 3 (Real.sqrt 6) r64_L31 z ha r64_L31_pos (hstrip z hz)
  have hd : DifferentiableOn ℂ r64_T31 (goldberg_horizStrip r64_H31) := by
    intro z hz
    exact (r64_axis_differentiable 3 (Real.sqrt 6) r64_L31 z r64_L31_pos
      (hstrip z hz)).differentiableWithinAt
  apply r61_modular_periodic_log hH r64_T31 hd hu r64_W31 r64_W31_mem
  intro z hz hz'
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq,eq_intCast]
  norm_num [r64_W31,Matrix.cons_val_zero,Matrix.cons_val_one]
  simpa [sub_eq_add_neg] using (r64_T31_deck z (hstrip z hz)).symm

/-- Reflection of the actual real log-lambda sample function, at any
height in the strip, follows from the axis reflection and actual
modular-lambda reflection. -/
theorem r64_T31_log_even (w : ℂ) (hw : |w.im|<r64_H31) :
    Real.log ‖modularLambdaH (r64_T31 (-conj w))‖ =
      Real.log ‖modularLambdaH (r64_T31 w)‖ := by
  have hp := r64_axis_positive 3 (Real.sqrt 6) r64_L31 w
    (Real.sqrt_pos.2 (by norm_num)) r64_L31_pos hw
  have hr := r64_axis_reflect 3 (Real.sqrt 6) r64_L31 w
    (r64_axisT_den r64_L31 w r64_L31_pos hw)
  change r64_T31 (-conj w)=2*(3:ℂ)-conj (r64_T31 w) at hr
  rw [hr]
  have h := r61_lambda_reflection 3 (r64_T31 w) hp
  norm_num at h ⊢
  rw [h,Complex.norm_conj]


/-- Concrete axes for the two residual profiles. The parameters
coincide with those of the numerical sample definitions. -/
def r66_W21 : SL(2,ℤ) := ⟨!![7,-4;2,-1],by norm_num [Matrix.det_fin_two]⟩
def r66_W32 : SL(2,ℤ) := ⟨!![13,-10;4,-3],by norm_num [Matrix.det_fin_two]⟩
theorem r66_W21_mem : r66_W21∈CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  decide
theorem r66_W32_mem : r66_W32∈CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  decide

def r66_L21 : ℝ := 2*Real.log (3+Real.sqrt 8)
def r66_H21 : ℝ := Real.pi/(2*r66_L21)
def r66_T21 : ℂ → ℂ := r64_axis 2 (Real.sqrt 2) r66_L21
def r66_T32 : ℂ → ℂ := r64_axis 2 (Real.sqrt (3/2)) r64_L31

theorem r66_L21_pos : 0<r66_L21 := by
  unfold r66_L21
  exact mul_pos (by norm_num) (Real.log_pos (by linarith [Real.sqrt_nonneg (8:ℝ)]))

theorem r66_T21_deck (w : ℂ) (hw : |w.im|<r66_H21) :
    r66_T21 (w+1)=(7*r66_T21 w-4)/(2*r66_T21 w-1) := by
  have ha : 0<Real.sqrt (2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hs8 : Real.sqrt (8:ℝ)=2*Real.sqrt 2 := by
    rw [show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num)]
    rw [← show (2:ℝ)^2=4 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
  have he : Real.exp r66_L21=(3+2*Real.sqrt 2)^2 := by
    unfold r66_L21
    rw [two_mul,Real.exp_add,Real.exp_log (by positivity),hs8]
    ring
  have h := r64_axis_deck 2 (Real.sqrt 2) r66_L21 3 2 w
    ha r66_L21_pos (by norm_num) (by nlinarith only [hs]) he hw
  have hsc : ((Real.sqrt (2:ℝ):ℝ):ℂ)^2=2 := by exact_mod_cast hs
  change r66_T21 (w+1)=_ at h
  norm_num [hsc] at h
  convert h using 1 <;> unfold r66_T21 <;> ring

theorem r66_T32_deck (w : ℂ) (hw : |w.im|<r64_H31) :
    r66_T32 (w+1)=(13*r66_T32 w-10)/(4*r66_T32 w-3) := by
  have ha : 0<Real.sqrt (3/2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs : (Real.sqrt (3/2:ℝ))^2=3/2 := Real.sq_sqrt (by norm_num)
  have hs24 : Real.sqrt (24:ℝ)=4*Real.sqrt (3/2) := by
    rw [show (24:ℝ)=16*(3/2) by norm_num,Real.sqrt_mul (by norm_num)]
    rw [← show (4:ℝ)^2=16 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤4)]
  have he : Real.exp r64_L31=(5+4*Real.sqrt (3/2))^2 := by
    unfold r64_L31
    rw [two_mul,Real.exp_add,Real.exp_log (by positivity),hs24]
    ring
  have h := r64_axis_deck 2 (Real.sqrt (3/2)) r64_L31 5 4 w
    ha r64_L31_pos (by norm_num) (by nlinarith only [hs]) he hw
  have hsc : ((Real.sqrt (3/2:ℝ):ℝ):ℂ)^2=3/2 := by
    rw [← Complex.ofReal_pow,hs]
    norm_num
  change r66_T32 (w+1) =
    ((5+4*(2:ℂ))*r66_T32 w-4*((2:ℂ)^2-((Real.sqrt (3/2:ℝ):ℝ):ℂ)^2))/
    (4*r66_T32 w+5-4*2) at h
  rw [hsc] at h
  convert h using 1 <;> ring

theorem r66_T21_log :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip r66_H21) ∧
      (∀ z∈goldberg_horizStrip r66_H21,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip r66_H21,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (r66_T21 z)) ∧
      (∀ z∈goldberg_horizStrip r66_H21,
        (g z).re=Real.log ‖modularLambdaH (r66_T21 z)‖+2*Real.pi*(k:ℝ)*z.im) := by
  have hH : 0<r66_H21 := div_pos Real.pi_pos (mul_pos (by norm_num) r66_L21_pos)
  have ha : 0<Real.sqrt (2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hstrip (z : ℂ) (hz : z∈goldberg_horizStrip r66_H21) : |z.im|<r66_H21 :=
    abs_lt.mpr hz
  have hu (z : ℂ) (hz : z∈goldberg_horizStrip r66_H21) : 0<(r66_T21 z).im :=
    r64_axis_positive 2 (Real.sqrt 2) r66_L21 z ha r66_L21_pos (hstrip z hz)
  have hd : DifferentiableOn ℂ r66_T21 (goldberg_horizStrip r66_H21) := by
    intro z hz
    exact (r64_axis_differentiable 2 (Real.sqrt 2) r66_L21 z r66_L21_pos
      (hstrip z hz)).differentiableWithinAt
  apply r61_modular_periodic_log hH r66_T21 hd hu r66_W21 r66_W21_mem
  intro z hz hz'
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq,eq_intCast]
  norm_num [r66_W21,Matrix.cons_val_zero,Matrix.cons_val_one]
  simpa [sub_eq_add_neg] using (r66_T21_deck z (hstrip z hz)).symm

theorem r66_T21_log_even (w : ℂ) (hw : |w.im|<r66_H21) :
    Real.log ‖modularLambdaH (r66_T21 (-conj w))‖ =
      Real.log ‖modularLambdaH (r66_T21 w)‖ := by
  have hp := r64_axis_positive 2 (Real.sqrt 2) r66_L21 w
    (Real.sqrt_pos.2 (by norm_num)) r66_L21_pos hw
  have hr := r64_axis_reflect 2 (Real.sqrt 2) r66_L21 w
    (r64_axisT_den r66_L21 w r66_L21_pos hw)
  change r66_T21 (-conj w)=2*(2:ℂ)-conj (r66_T21 w) at hr
  rw [hr]
  have h := r61_lambda_reflection 2 (r66_T21 w) hp
  norm_num at h ⊢
  rw [h,Complex.norm_conj]


theorem r66_T32_log :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip r64_H31) ∧
      (∀ z∈goldberg_horizStrip r64_H31,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip r64_H31,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (r66_T32 z)) ∧
      (∀ z∈goldberg_horizStrip r64_H31,
        (g z).re=Real.log ‖modularLambdaH (r66_T32 z)‖+2*Real.pi*(k:ℝ)*z.im) := by
  have hH : 0<r64_H31 := div_pos Real.pi_pos (mul_pos (by norm_num) r64_L31_pos)
  have ha : 0<Real.sqrt ((3/2):ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hstrip (z : ℂ) (hz : z∈goldberg_horizStrip r64_H31) : |z.im|<r64_H31 :=
    abs_lt.mpr hz
  have hu (z : ℂ) (hz : z∈goldberg_horizStrip r64_H31) : 0<(r66_T32 z).im :=
    r64_axis_positive 2 (Real.sqrt (3/2)) r64_L31 z ha r64_L31_pos (hstrip z hz)
  have hd : DifferentiableOn ℂ r66_T32 (goldberg_horizStrip r64_H31) := by
    intro z hz
    exact (r64_axis_differentiable 2 (Real.sqrt (3/2)) r64_L31 z r64_L31_pos
      (hstrip z hz)).differentiableWithinAt
  apply r61_modular_periodic_log hH r66_T32 hd hu r66_W32 r66_W32_mem
  intro z hz hz'
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq,eq_intCast]
  norm_num [r66_W32,Matrix.cons_val_zero,Matrix.cons_val_one]
  simpa [sub_eq_add_neg] using (r66_T32_deck z (hstrip z hz)).symm

theorem r66_T32_log_even (w : ℂ) (hw : |w.im|<r64_H31) :
    Real.log ‖modularLambdaH (r66_T32 (-conj w))‖ =
      Real.log ‖modularLambdaH (r66_T32 w)‖ := by
  have hp := r64_axis_positive 2 (Real.sqrt (3/2)) r64_L31 w
    (Real.sqrt_pos.2 (by norm_num)) r64_L31_pos hw
  have hr := r64_axis_reflect 2 (Real.sqrt (3/2)) r64_L31 w
    (r64_axisT_den r64_L31 w r64_L31_pos hw)
  change r66_T32 (-conj w)=2*(2:ℂ)-conj (r66_T32 w) at hr
  rw [hr]
  have h := r61_lambda_reflection 2 (r66_T32 w) hp
  norm_num at h ⊢
  rw [h,Complex.norm_conj]

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r64_axisT_im
#print axioms NoWanderingDomains.r64_axis_positive
#print axioms NoWanderingDomains.r64_axis_reflect
#print axioms NoWanderingDomains.r64_axis_mobius
#print axioms NoWanderingDomains.r64_axisT_positive
#print axioms NoWanderingDomains.r64_axisT_den
#print axioms NoWanderingDomains.r64_axis_differentiable
#print axioms NoWanderingDomains.r64_axisT_shift
#print axioms NoWanderingDomains.r64_axis_deck
#print axioms NoWanderingDomains.r64_W31_mem
#print axioms NoWanderingDomains.r64_L31_pos
#print axioms NoWanderingDomains.r64_T31_deck
#print axioms NoWanderingDomains.r64_T31_log
#print axioms NoWanderingDomains.r64_T31_log_even

#print axioms NoWanderingDomains.r66_W21_mem
#print axioms NoWanderingDomains.r66_W32_mem
#print axioms NoWanderingDomains.r66_L21_pos
#print axioms NoWanderingDomains.r66_T21_deck
#print axioms NoWanderingDomains.r66_T32_deck
#print axioms NoWanderingDomains.r66_T21_log
#print axioms NoWanderingDomains.r66_T21_log_even
#print axioms NoWanderingDomains.r66_T32_log
#print axioms NoWanderingDomains.r66_T32_log_even
