import Problem1bModular

/- Explicit logarithmic growth of the actual modular function at its
   pole cusp. No series-to-lambda identification or free function is used. -/
namespace NoWanderingDomains
open Complex Metric Set

/-- Two-sided logarithmic cusp bounds, uniform in the real part of the
    transformed upper-half-plane parameter. -/
theorem goldberg_cusp_log_bounds {τ : ℂ} (hτ : 0 < τ.im)
    (hY : 1 ≤ (-1/τ).im) (hsmall : Real.exp (-Real.pi*(-1/τ).im) ≤ 1/512) :
    Real.pi*(-1/τ).im - Real.log 24 ≤
      Real.log ‖goldbergCyclicB (Function.Periodic.qParam 2 (τ+1))‖ ∧
    Real.log ‖goldbergCyclicB (Function.Periodic.qParam 2 (τ+1))‖ ≤
      Real.pi*(-1/τ).im - Real.log 8 := by
  let Y := (-1/τ).im
  let t := Real.exp (-Real.pi*Y)
  let L := modularLambdaH (-1/τ)
  have ht : 0 < t := Real.exp_pos _
  have ⟨hl,hu⟩ := goldberg_lambda_cusp_norm_bounds hY hsmall
  change 8*t ≤ ‖L‖ at hl
  change ‖L‖ ≤ 24*t at hu
  have hL : 0 < ‖L‖ := lt_of_lt_of_le (mul_pos (by norm_num) ht) hl
  have hB : goldbergCyclicB (Function.Periodic.qParam 2 (τ+1)) = L⁻¹ := by
    unfold goldbergCyclicB
    rw [modularLambdaH_cusp_qParam]
    exact goldberg_cusp_inversion hτ
  have hloglo := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 8) ht) hl
  have hloghi := Real.log_le_log hL hu
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) ht.ne'] at hloglo
  rw [Real.log_mul (by norm_num : (24 : ℝ) ≠ 0) ht.ne'] at hloghi
  have hlogt : Real.log t = -Real.pi*Y := Real.log_exp _
  rw [hlogt] at hloglo hloghi
  rw [hB,norm_inv,Real.log_inv]
  change Real.pi*Y-Real.log 24 ≤ -Real.log ‖L‖ ∧
    -Real.log ‖L‖ ≤ Real.pi*Y-Real.log 8
  constructor <;> linarith

theorem goldberg_im_radial_inversion (y : ℝ) (hy : 0 < y) :
    (-1/((y : ℂ)*Complex.I)).im = 1/y := by
  have hny : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have he : (-1:ℂ)/((y:ℂ)*Complex.I) = Complex.I/(y:ℂ) := by
    apply (div_eq_div_iff (mul_ne_zero hny Complex.I_ne_zero) hny).mpr
    calc
      (-1:ℂ)*(y:ℂ) = (y:ℂ)*(Complex.I*Complex.I) := by simp [Complex.I_mul_I]
      _ = Complex.I*((y:ℂ)*Complex.I) := by ring
  rw [he,Complex.div_ofReal_im,Complex.I_im]

theorem goldberg_radial_nome (y : ℝ) :
    Function.Periodic.qParam 2 ((y : ℂ)*Complex.I+1) =
      -(Real.exp (-Real.pi*y) : ℂ) := by
  unfold Function.Periodic.qParam
  push_cast
  have he : 2*(Real.pi:ℂ)*Complex.I*((y:ℂ)*Complex.I+1)/2 =
      (-(Real.pi:ℂ)*(y:ℂ))+(Real.pi:ℂ)*Complex.I := by
    ring_nf
    simp [Complex.I_sq] <;> ring
  have hc : (-(Real.pi:ℂ)*(y:ℂ)) = ((-Real.pi*y:ℝ):ℂ) := by push_cast; ring
  rw [he,hc,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one,← Complex.ofReal_exp]

/-- Sharp radial coefficient bounds for the concrete cyclic cover. -/
theorem goldberg_radial_log_bounds (y : ℝ) (hy : 0 < y)
    (hY : 1 ≤ 1/y) (hs : Real.exp (-Real.pi*(1/y)) ≤ 1/512) :
    Real.pi/y - Real.log 24 ≤
      Real.log ‖goldbergCyclicB (-(Real.exp (-Real.pi*y) : ℂ))‖ ∧
    Real.log ‖goldbergCyclicB (-(Real.exp (-Real.pi*y) : ℂ))‖ ≤
      Real.pi/y - Real.log 8 := by
  have him : 0 < ((y : ℂ)*Complex.I).im := by simpa [Complex.mul_im] using hy
  have hInv := goldberg_im_radial_inversion y hy
  have h := goldberg_cusp_log_bounds him (by rwa [hInv]) (by rwa [hInv])
  rw [hInv,goldberg_radial_nome] at h
  simpa [div_eq_mul_inv] using h

/-- Epsilon-form of the exact leading radial coefficient, proved for the
    genuine modular function rather than an abstract majorant. -/
theorem goldberg_radial_log_limit :
    ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ y : ℝ, 0 < y → y < d →
      |y * Real.log ‖goldbergCyclicB (-(Real.exp (-Real.pi*y) : ℂ))‖ - Real.pi| < e := by
  intro e he
  let C := Real.log 24+Real.log 512+Real.pi+1
  have h24 : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
  have h8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have h512 : 0 ≤ Real.log 512 := Real.log_nonneg (by norm_num)
  have hC : 0 < C := by dsimp [C]; linarith [Real.pi_pos]
  let d := min 1 (min (Real.pi/C) (e/C))
  have hd : 0 < d := lt_min one_pos (lt_min (div_pos Real.pi_pos hC) (div_pos he hC))
  refine ⟨d,hd,?_⟩
  intro y hy hyd
  have hy1 : y < 1 := hyd.trans_le (min_le_left _ _)
  have hyP : y < Real.pi/C := hyd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyE : y < e/C := hyd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hYP : C < Real.pi/y := by
    apply (lt_div_iff₀ hy).mpr
    have hh := (lt_div_iff₀ hC).mp hyP
    simpa [mul_comm] using hh
  have hY : 1 ≤ 1/y := (le_div_iff₀ hy).mpr (by linarith)
  have hs : Real.exp (-Real.pi*(1/y)) ≤ 1/512 := by
    rw [show -Real.pi*(1/y) = -(Real.pi/y) by ring]
    have hle : -(Real.pi/y) ≤ -Real.log 512 := by dsimp [C] at hYP; linarith [Real.pi_pos]
    calc
      Real.exp (-(Real.pi/y)) ≤ Real.exp (-Real.log 512) := Real.exp_le_exp.mpr hle
      _ = 1/512 := by simp [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<512),one_div]
  obtain ⟨hl,hu⟩ := goldberg_radial_log_bounds y hy hY hs
  have hl' := mul_le_mul_of_nonneg_left hl hy.le
  have hu' := mul_le_mul_of_nonneg_left hu hy.le
  have hπ : y*(Real.pi/y)=Real.pi := by field_simp [hy.ne'] <;> ring
  rw [mul_sub,hπ] at hl' hu'
  have hE := (lt_div_iff₀ hC).mp hyE
  have hsmall : y*Real.log 24 < e := by
    have hh : Real.log 24 ≤ C := by dsimp [C]; linarith [Real.pi_pos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh hy.le) hE
  apply abs_lt.mpr
  constructor
  · linarith
  · linarith [mul_nonneg hy.le h8]

/-- Quantitative first-order logarithmic estimate in the cusp coordinate.
    A bounded reciprocal error is enough for the lower-family root count,
    even for tangential approaches to the modular cusp. -/
theorem goldberg_log_reciprocal_error (u : ℂ) (hu : u ≠ 0)
    (hs : ‖u‖ ≤ 1/4) :
    Complex.log (1+u) ≠ 0 ∧
    ‖(Complex.log (1+u))⁻¹-u⁻¹‖ ≤ 2 := by
  let l := Complex.log (1+u)
  have ht : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have ht1 : ‖u‖ < 1 := by linarith
  have he := Complex.norm_log_one_add_sub_self_le ht1
  change ‖l-u‖ ≤ _ at he
  have hden : 0 < 1-‖u‖ := sub_pos.mpr ht1
  have hrec : (1-‖u‖)⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (div_le_iff₀ hden).mpr (by linarith)
  have herror : ‖l-u‖ ≤ ‖u‖^2 := by
    apply he.trans
    have hh := mul_le_mul_of_nonneg_left hrec (sq_nonneg ‖u‖)
    linarith
  have hlower : ‖u‖/2 ≤ ‖l‖ := by
    have hh := norm_sub_norm_le u l
    rw [norm_sub_rev] at hh
    nlinarith [mul_nonneg ht.le (show 0 ≤ 1/2-‖u‖ by linarith)]
  have hl : l ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖l‖)
  refine ⟨hl,?_⟩
  change ‖l⁻¹-u⁻¹‖ ≤ 2
  have hfrac : l⁻¹-u⁻¹ = (u-l)/(l*u) := by
    field_simp [hu,hl] <;> ring
  rw [hfrac,norm_div,norm_mul,norm_sub_rev]
  apply (div_le_iff₀ (mul_pos (norm_pos_iff.mpr hl) ht)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hlower ht.le]

/-- The Cayley map takes the right half-plane into the unit disk. -/
theorem goldberg_cayley_norm_lt (T : ℂ) (hT : 0 < T.re) :
    ‖(T-1)/(T+1)‖ < 1 := by
  have hn : T+1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  rw [norm_div,div_lt_one (norm_pos_iff.mpr hn)]
  have hs : ‖T-1‖^2 < ‖T+1‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply,Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im]
    nlinarith
  nlinarith [norm_nonneg (T-1),norm_nonneg (T+1)]

/-- A uniform bounded error in the transformed imaginary coordinate,
    obtained from the logarithm estimate rather than a Taylor remainder
    of order three. This is precisely the tangential control needed by the
    logarithmically perturbed lower construction. -/
theorem goldberg_cayley_cusp_height (T : ℂ) (hT : 0 < T.re)
    (hsize : 8 ≤ ‖T+1‖) :
    let τ := Function.Periodic.invQParam 2 ((T-1)/(T+1))
    0 < τ.im ∧
      |(-1/τ).im - Real.pi/2*T.re| ≤ 3*Real.pi := by
  let u := (-2:ℂ)/(T+1)
  have hd : T+1 ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖T+1‖)
  have hu : u ≠ 0 := div_ne_zero (by norm_num) hd
  have hs : ‖u‖ ≤ 1/4 := by
    dsimp [u]
    rw [norm_div]
    norm_num
    exact (div_le_iff₀ (norm_pos_iff.mpr hd)).mpr (by linarith)
  have hq : (T-1)/(T+1) = 1+u := by dsimp [u]; field_simp [hd] <;> ring
  have hqne : (T-1)/(T+1) ≠ 0 := by
    intro h
    have he := (div_eq_zero_iff).mp h
    rcases he with he | he
    · have hT1 : T=1 := sub_eq_zero.mp he
      rw [hT1] at hsize
      norm_num at hsize
    · exact hd he
  let τ := Function.Periodic.invQParam 2 ((T-1)/(T+1))
  have hτ : 0 < τ.im :=
    goldberg_invQParam_im_pos hqne (goldberg_cayley_norm_lt T hT)
  have ⟨hl,he⟩ := goldberg_log_reciprocal_error u hu hs
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hτEq : τ = Complex.log (1+u)/((Real.pi:ℂ)*Complex.I) := by
    dsimp [τ,Function.Periodic.invQParam]
    rw [hq]
    field_simp [hπ,Complex.I_ne_zero] <;> ring
  have htransform : -1/τ = -(Real.pi:ℂ)*Complex.I*(Complex.log (1+u))⁻¹ := by
    rw [hτEq]
    field_simp [hπ,Complex.I_ne_zero,hl] <;> ring
  have huEq : -(Real.pi:ℂ)*Complex.I*u⁻¹ =
      (Real.pi:ℂ)*Complex.I*(T+1)/2 := by
    dsimp [u]
    field_simp [hd] <;> ring
  have hdiff : -1/τ-(Real.pi:ℂ)*Complex.I*(T+1)/2 =
      -(Real.pi:ℂ)*Complex.I*((Complex.log (1+u))⁻¹-u⁻¹) := by
    rw [htransform,← huEq]
    ring
  have hnorm : ‖-1/τ-(Real.pi:ℂ)*Complex.I*(T+1)/2‖ ≤ 2*Real.pi := by
    rw [hdiff,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,Complex.norm_I,mul_one]
    linarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le]
  have him := Complex.abs_im_le_norm (-1/τ-(Real.pi:ℂ)*Complex.I*(T+1)/2)
  have himEq : ((Real.pi:ℂ)*Complex.I*(T+1)/2).im = Real.pi/2*(T.re+1) := by
    simp [Complex.mul_im,Complex.mul_re,Complex.div_im,Complex.add_re] <;> ring
  rw [Complex.sub_im,himEq] at him
  change 0 < τ.im ∧ |(-1/τ).im-Real.pi/2*T.re| ≤ 3*Real.pi
  refine ⟨hτ,?_⟩
  have hbound := abs_le.mp (him.trans hnorm)
  apply abs_le.mpr
  constructor <;> linarith [Real.pi_pos]


/-- Shifting by one negates the nome of period two. -/
theorem goldberg_nome_shift (τ : ℂ) :
    Function.Periodic.qParam 2 (τ+1) = -Function.Periodic.qParam 2 τ := by
  unfold Function.Periodic.qParam
  push_cast
  have he : 2*(Real.pi:ℂ)*Complex.I*(τ+1)/2 =
      2*(Real.pi:ℂ)*Complex.I*τ/2+(Real.pi:ℂ)*Complex.I := by ring
  rw [he,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]

/-- Concrete uniform lower and upper cusp bounds, valid throughout a right
    half-plane, not only along radial paths. The bounded error suffices for
    the exact global 1-point count of the lower witness family. -/
theorem goldberg_uniform_cayley_log_growth :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ T : ℂ, R ≤ T.re →
      |Real.log ‖goldbergCyclicB ((1-T)/(1+T))‖ -
        Real.pi^2/2*T.re| ≤ C := by
  let Y : ℝ := max 1 (Real.log 512/Real.pi)
  let R : ℝ := 8+2*(Y+3*Real.pi)/Real.pi
  let C : ℝ := 3*Real.pi^2+Real.log 24+1
  have hY : 0 < Y := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hR : 0 < R := by dsimp [R]; positivity
  have h24 : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
  have h8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hC : 0 < C := by dsimp [C]; nlinarith [sq_nonneg Real.pi]
  refine ⟨R,C,hR,hC,?_⟩
  intro T hT
  have hpos : 0 < T.re := hR.trans_le hT
  have hR8 : 8 ≤ R := by
    dsimp [R]
    have hh : 0 ≤ 2*(Y+3*Real.pi)/Real.pi := by positivity
    linarith
  have hsize : 8 ≤ ‖T+1‖ := by
    have hh := Complex.abs_re_le_norm (T+1)
    rw [Complex.add_re,Complex.one_re,abs_of_nonneg (by linarith : 0≤T.re+1)] at hh
    linarith
  let q := (T-1)/(T+1)
  have hq : q ≠ 0 := by
    dsimp [q]
    apply div_ne_zero
    · intro he
      have hh := congrArg Complex.re (sub_eq_zero.mp he)
      simp at hh
      linarith
    · intro he
      have hh := congrArg Complex.re he
      simp at hh
      linarith
  let τ := Function.Periodic.invQParam 2 q
  obtain ⟨hτ,hE⟩ := goldberg_cayley_cusp_height T hpos hsize
  change 0<τ.im at hτ
  change |(-1/τ).im-Real.pi/2*T.re|≤3*Real.pi at hE
  have hY' : Y ≤ (-1/τ).im := by
    have hh := (abs_le.mp hE).1
    have hRexpr : Real.pi/2*R=4*Real.pi+Y+3*Real.pi := by
      dsimp [R]; field_simp [Real.pi_ne_zero] <;> ring
    have ht := mul_le_mul_of_nonneg_left hT (by positivity : 0≤Real.pi/2)
    rw [hRexpr] at ht
    linarith [Real.pi_pos]
  have hY1 : 1 ≤ (-1/τ).im := (le_max_left _ _).trans hY'
  have hlog : Real.log 512 ≤ Real.pi*(-1/τ).im := by
    have hh : Real.log 512/Real.pi ≤ (-1/τ).im := (le_max_right _ _).trans hY'
    have hh' := (div_le_iff₀ Real.pi_pos).mp hh
    linarith
  have hs : Real.exp (-Real.pi*(-1/τ).im) ≤ 1/512 := by
    calc
      Real.exp (-Real.pi*(-1/τ).im) ≤ Real.exp (-Real.log 512) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = 1/512 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<512),one_div]
  obtain ⟨hl,hu⟩ := goldberg_cusp_log_bounds hτ hY1 hs
  have hnome : Function.Periodic.qParam 2 (τ+1) = (1-T)/(1+T) := by
    rw [goldberg_nome_shift]
    change -Function.Periodic.qParam 2 (Function.Periodic.invQParam 2 q) = _
    rw [Function.Periodic.qParam_right_inv (by norm_num : (2:ℝ)≠0) hq]
    dsimp [q]
    rw [← neg_div,show -(T-1)=1-T by ring,add_comm T 1]
  rw [hnome] at hl hu
  have hErr := abs_le.mp hE
  have hErrL := mul_le_mul_of_nonneg_left hErr.1 Real.pi_pos.le
  have hErrU := mul_le_mul_of_nonneg_left hErr.2 Real.pi_pos.le
  dsimp [C]
  apply abs_le.mpr
  constructor <;> nlinarith

end NoWanderingDomains

#print axioms NoWanderingDomains.goldberg_cusp_log_bounds
#print axioms NoWanderingDomains.goldberg_radial_log_bounds
#print axioms NoWanderingDomains.goldberg_radial_log_limit

#print axioms NoWanderingDomains.goldberg_log_reciprocal_error
#print axioms NoWanderingDomains.goldberg_cayley_norm_lt
#print axioms NoWanderingDomains.goldberg_cayley_cusp_height

#print axioms NoWanderingDomains.goldberg_nome_shift
#print axioms NoWanderingDomains.goldberg_uniform_cayley_log_growth
