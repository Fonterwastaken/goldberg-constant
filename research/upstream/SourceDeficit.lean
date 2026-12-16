import RealFourierHeight
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace NoWanderingDomains
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

/-- Nonzero integer Fourier modes annihilate a constant exactly. -/
theorem r62_phase_integral_zero (n : ℤ) (hn : n≠0) :
    (∫ x in (0:ℝ)..1, r55_phase n x)=0 := by
  let c : ℂ := -(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)
  have hc : c≠0 := by
    dsimp [c]
    exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hn))
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  have he : Complex.exp c=1 := by
    dsimp [c]
    rw [show -(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)=
      ((-n:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast; ring]
    rw [Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
  change (∫ x in (0:ℝ)..1,Complex.exp (c*(x:ℂ)))=0
  rw [integral_exp_mul_complex hc]
  simp [he]

/-- The nonzero modes of a nonnegative function are bounded by its
mean, with no bound on its pointwise supremum. -/
theorem r62_nonnegative_coeff (v : ℝ → ℝ)
    (hv : ∀ x∈Icc (0:ℝ) 1,0≤v x) (n : ℤ) :
    ‖r55_coeff (fun x => (v x:ℂ)) n‖≤∫ x in (0:ℝ)..1,v x := by
  unfold r55_coeff
  refine (intervalIntegral.norm_integral_le_integral_norm
    (f := fun x : ℝ => (v x:ℂ)*r55_phase n x) (by norm_num)).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro x hx
  change ‖(v x:ℂ)*r55_phase n x‖=v x
  rw [norm_mul,r55_phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (hv x (by simpa [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using hx))

/-- If a real function has mean zero and only a one-sided upper
bound, its nonzero modes are still bounded by that upper bound.
This is the actual Fourier deficit estimate, not a uniform
two-sided bound on the boundary values. -/
theorem r62_upper_deficit (v : ℝ → ℝ) (hc : Continuous v)
    (C : ℝ) (hup : ∀ x∈Icc (0:ℝ) 1,v x≤C)
    (hmean : (∫ x in (0:ℝ)..1,v x)=0)
    (n : ℤ) (hn : n≠0) :
    ‖r55_coeff (fun x => (v x:ℂ)) n‖≤C := by
  let d : ℝ → ℝ := fun x => C-v x
  have hd : ∀ x∈Icc (0:ℝ) 1,0≤d x := fun x hx => sub_nonneg.mpr (hup x hx)
  have hm : (∫ x in (0:ℝ)..1,d x)=C := by
    dsimp [d]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),hmean]
    simp
  have hb := r62_nonnegative_coeff d hd n
  rw [hm] at hb
  have hp : Continuous (r55_phase n) := by unfold r55_phase; fun_prop
  have hcv : Continuous (fun x : ℝ => (v x:ℂ)*r55_phase n x) :=
    (Complex.continuous_ofReal.comp hc).mul hp
  have hcc : Continuous (fun x : ℝ => (C:ℂ)*r55_phase n x) := continuous_const.mul hp
  have he : r55_coeff (fun x => (d x:ℂ)) n =
      -r55_coeff (fun x => (v x:ℂ)) n := by
    unfold r55_coeff
    simp only [d,Complex.ofReal_sub,sub_mul]
    rw [intervalIntegral.integral_sub (hcc.intervalIntegrable _ _)
      (hcv.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      r62_phase_integral_zero n hn,mul_zero,zero_sub]
  rwa [he,norm_neg] at hb

/-- Exact two-height solution for complex coefficients (no assumption
that the coefficients are real). q=exp(-2*pi*n*y). Equations are
multiplied by q to avoid division by a small number. -/
theorem r62_complex_height_bounds (q : ℝ) (A B P M : ℂ)
    (hq0 : 0<q) (hq1 : q<1)
    (hp : (q:ℂ)^2*A+B=2*(q:ℂ)*P)
    (hm : A+(q:ℂ)^2*B=2*(q:ℂ)*M) :
    ‖A‖≤2*(q*‖M‖+q^3*‖P‖)/(1-q^4) ∧
    ‖B‖≤2*(q*‖P‖+q^3*‖M‖)/(1-q^4) := by
  have hden : 0<1-q^4 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hq1 hq0.le (n := 4) (by decide))
  have hd : (1:ℂ)-(q:ℂ)^4≠0 := by
    exact_mod_cast hden.ne'
  have heA : A*((1:ℂ)-(q:ℂ)^4)=2*(q:ℂ)*M-2*(q:ℂ)^3*P := by
    linear_combination hm-(q:ℂ)^2*hp
  have heB : B*((1:ℂ)-(q:ℂ)^4)=2*(q:ℂ)*P-2*(q:ℂ)^3*M := by
    linear_combination hp-(q:ℂ)^2*hm
  have hn : ‖(1:ℂ)-(q:ℂ)^4‖=1-q^4 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hden]
  have hscale : ‖(q:ℂ)‖=q := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0]
  have htwo : ‖(2:ℂ)‖=2 := by norm_num
  have hbound (X Y Z : ℂ)
      (he : X*((1:ℂ)-(q:ℂ)^4)=2*(q:ℂ)*Y-2*(q:ℂ)^3*Z) :
      ‖X‖≤2*(q*‖Y‖+q^3*‖Z‖)/(1-q^4) := by
    have hh := congrArg (fun z : ℂ => ‖z‖) he
    rw [norm_mul,hn] at hh
    apply (le_div_iff₀ hden).2
    rw [hh]
    have h := norm_sub_le (2*(q:ℂ)*Y) (2*(q:ℂ)^3*Z)
    simp only [norm_mul,norm_pow,htwo,hscale] at h
    linarith only [h]
  exact ⟨hbound A M P heA,hbound B P M heB⟩

/-- Identify the coefficient on the center line, rather than an
unrelated existential coefficient of the height theorem. -/
theorem r62_center_height {h : ℝ} (hh : 0<h) (u : ℂ → ℂ)
    (hd : DifferentiableOn ℂ u (goldberg_horizStrip h))
    (hp : ∀ z∈goldberg_horizStrip h,u (z+1)=u z)
    (n : ℤ) (y : ℝ) (hy0 : -h<y) (hy1 : y<h) :
    r55_coeff (fun x => u ((x:ℂ)+(y:ℂ)*Complex.I)) n =
      Complex.exp (-(2*(Real.pi:ℂ))*(n:ℂ)*(y:ℂ)) *
        r55_coeff (fun x => u (x:ℂ)) n := by
  obtain ⟨A,hA⟩ := goldberg_fourier_height hh u hd hp n
  have hc : r55_coeff (fun x => u (x:ℂ)) n=A := by
    simpa [r55_coeff,r55_phase] using hA 0 (by linarith) hh
  rw [hc]
  exact hA y hy0 hy1

/-- Continuity of the actual restriction to a line strictly inside
the strip. The maps-to proof is explicit. -/
theorem r62_line_continuous {h : ℝ} (u : ℂ → ℂ)
    (hd : DifferentiableOn ℂ u (goldberg_horizStrip h))
    (y : ℝ) (hy0 : -h<y) (hy1 : y<h) :
    Continuous (fun x : ℝ => u ((x:ℂ)+(y:ℂ)*Complex.I)) := by
  apply continuousOn_univ.mp
  apply hd.continuousOn.comp
  · exact (show Continuous (fun x : ℝ => (x:ℂ)+(y:ℂ)*Complex.I) by fun_prop).continuousOn
  · intro x hx
    change -h<((x:ℂ)+(y:ℂ)*Complex.I).im ∧
      ((x:ℂ)+(y:ℂ)*Complex.I).im<h
    simpa [Complex.add_im,Complex.mul_im] using And.intro hy0 hy1

/-- The two one-sided deficits on actual horizontal lines, together
with their zero means, bound the genuine center coefficients. This
does not suppose that either line extends to the strip boundary. -/
theorem r62_actual_deficit {h : ℝ} (hh : 0<h) (u : ℂ → ℂ)
    (hd : DifferentiableOn ℂ u (goldberg_horizStrip h))
    (hp : ∀ z∈goldberg_horizStrip h,u (z+1)=u z)
    (n : ℤ) (hn : 0<n) (y Cplus Cminus : ℝ) (hy0 : 0<y) (hy1 : y<h)
    (hplus : ∀ x∈Icc (0:ℝ) 1,-Cplus≤(u ((x:ℂ)+(y:ℂ)*Complex.I)).re)
    (hminus : ∀ x∈Icc (0:ℝ) 1,(u ((x:ℂ)+((-y:ℝ):ℂ)*Complex.I)).re≤Cminus)
    (hmplus : (∫ x in (0:ℝ)..1,(u ((x:ℂ)+(y:ℂ)*Complex.I)).re)=0)
    (hmminus : (∫ x in (0:ℝ)..1,(u ((x:ℂ)+((-y:ℝ):ℂ)*Complex.I)).re)=0) :
    let q := Real.exp (-(2*Real.pi)*(n:ℝ)*y)
    let A := r55_coeff (fun x => u (x:ℂ)) n
    let B := r55_coeff (fun x => u (x:ℂ)) (-n)
    ‖A‖≤2*(q*Cminus+q^3*Cplus)/(1-q^4) ∧
    ‖B‖≤2*(q*Cplus+q^3*Cminus)/(1-q^4) := by
  dsimp only
  let q := Real.exp (-(2*Real.pi)*(n:ℝ)*y)
  let A := r55_coeff (fun x => u (x:ℂ)) n
  let B := r55_coeff (fun x => u (x:ℂ)) (-n)
  let fp := fun x : ℝ => u ((x:ℂ)+(y:ℂ)*Complex.I)
  let fm := fun x : ℝ => u ((x:ℂ)+((-y:ℝ):ℂ)*Complex.I)
  let P := r55_coeff (fun x => ((fp x).re:ℂ)) n
  let M := r55_coeff (fun x => ((fm x).re:ℂ)) n
  have hcp : Continuous fp := r62_line_continuous u hd y (by linarith) hy1
  have hcm : Continuous fm := r62_line_continuous u hd (-y) (by linarith) (by linarith)
  have hPr := r62_upper_deficit (fun x => -(fp x).re)
    (Complex.continuous_re.comp hcp).neg Cplus
    (by intro x hx; dsimp [fp]; linarith only [hplus x hx])
    (by rw [intervalIntegral.integral_neg]; simpa [fp] using hmplus)
    n hn.ne'
  have hneg : r55_coeff (fun x => ((-(fp x).re:ℝ):ℂ)) n = -P := by
    dsimp only [P]
    unfold r55_coeff
    simp only [Complex.ofReal_neg,neg_mul,intervalIntegral.integral_neg]
  have hP : ‖P‖≤Cplus := by rwa [hneg,norm_neg] at hPr
  have hM : ‖M‖≤Cminus := r62_upper_deficit (fun x => (fm x).re)
    (Complex.continuous_re.comp hcm) Cminus hminus hmminus n hn.ne'
  have hq0 : 0<q := Real.exp_pos _
  have hnR : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have harg : -(2*Real.pi)*(n:ℝ)*y<0 := by
    have hh := mul_pos (mul_pos (by positivity : 0<2*Real.pi) hnR) hy0
    linarith only [hh]
  have hq1 : q<1 := by dsimp [q]; exact Real.exp_lt_one_iff.mpr harg
  have hqC : (q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hex : Complex.exp (-(2*(Real.pi:ℂ))*(n:ℂ)*(y:ℂ))=(q:ℂ) := by
    dsimp [q]
    rw [Complex.ofReal_exp]
    push_cast
    ring
  have hex' : Complex.exp (-(2*(Real.pi:ℂ))*((-n:ℤ):ℂ)*(y:ℂ))=((q:ℂ)⁻¹) := by
    rw [← hex,← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hem : Complex.exp (-(2*(Real.pi:ℂ))*(n:ℂ)*((-y:ℝ):ℂ))=((q:ℂ)⁻¹) := by
    rw [← hex,← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hem' : Complex.exp (-(2*(Real.pi:ℂ))*((-n:ℤ):ℂ)*((-y:ℝ):ℂ))=(q:ℂ) := by
    rw [← hex]
    congr 1
    push_cast
    ring
  have hp0 := r55_real_coeff fp hcp n
  have hm0 := r55_real_coeff fm hcm n
  change 2*P=r55_coeff (fun x => u ((x:ℂ)+(y:ℂ)*Complex.I)) n+
    conj (r55_coeff (fun x => u ((x:ℂ)+(y:ℂ)*Complex.I)) (-n)) at hp0
  change 2*M=r55_coeff (fun x => u ((x:ℂ)+((-y:ℝ):ℂ)*Complex.I)) n+
    conj (r55_coeff (fun x => u ((x:ℂ)+((-y:ℝ):ℂ)*Complex.I)) (-n)) at hm0
  rw [r62_center_height hh u hd hp n y (by linarith) hy1,
    r62_center_height hh u hd hp (-n) y (by linarith) hy1,hex,hex'] at hp0
  rw [r62_center_height hh u hd hp n (-y) (by linarith) (by linarith),
    r62_center_height hh u hd hp (-n) (-y) (by linarith) (by linarith),hem,hem'] at hm0
  simp only [map_mul,map_inv₀,Complex.conj_ofReal] at hp0 hm0
  change 2*P=(q:ℂ)*A+(q:ℂ)⁻¹*conj B at hp0
  change 2*M=(q:ℂ)⁻¹*A+(q:ℂ)*conj B at hm0
  have hp' : (q:ℂ)^2*A+conj B=2*(q:ℂ)*P := by
    calc
      _ = (q:ℂ)*((q:ℂ)*A+(q:ℂ)⁻¹*conj B) := by field_simp [hqC] <;> ring
      _ = _ := by rw [← hp0]; ring
  have hm' : A+(q:ℂ)^2*conj B=2*(q:ℂ)*M := by
    calc
      _ = (q:ℂ)*((q:ℂ)⁻¹*A+(q:ℂ)*conj B) := by field_simp [hqC] <;> ring
      _ = _ := by rw [← hm0]; ring
  obtain ⟨ha,hb⟩ := r62_complex_height_bounds q A (conj B) P M hq0 hq1 hp' hm'
  have hd0 : 0≤1-q^4 := sub_nonneg.mpr (by
    simpa using pow_le_pow_left₀ hq0.le hq1.le 4)
  have hqp : 0≤q^3 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hM hq0.le
  have h2 := mul_le_mul_of_nonneg_left hP hqp
  have h3 := mul_le_mul_of_nonneg_left hP hq0.le
  have h4 := mul_le_mul_of_nonneg_left hM hqp
  rw [Complex.norm_conj] at hb
  exact ⟨ha.trans (div_le_div_of_nonneg_right (by linarith only [h1,h2]) hd0),
    hb.trans (div_le_div_of_nonneg_right (by linarith only [h3,h4]) hd0)⟩

/-- Passing to the edge of the strip uses continuity only of the
explicit scalar majorant, not of the unknown holomorphic map. -/
theorem r62_deficit_edge (h H t : ℝ) (hh : 0<h)
    (n : ℤ) (hn : 0<n) (a b : ℝ)
    (hb : ∀ y : ℝ, 0<y → y<h →
      let q := Real.exp (-(2*Real.pi)*(n:ℝ)*y)
      a≤4*Real.pi*(q*(H-y+t)+q^3*(H-y-t))/(1-q^4) ∧
      b≤4*Real.pi*(q*(H-y-t)+q^3*(H-y+t))/(1-q^4)) :
    let q := Real.exp (-(2*Real.pi)*(n:ℝ)*h)
    a≤4*Real.pi*(q*(H-h+t)+q^3*(H-h-t))/(1-q^4) ∧
    b≤4*Real.pi*(q*(H-h-t)+q^3*(H-h+t))/(1-q^4) := by
  dsimp only
  let q : ℝ → ℝ := fun y => Real.exp (-(2*Real.pi)*(n:ℝ)*y)
  have hnR : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have harg : -(2*Real.pi)*(n:ℝ)*h<0 := by
    have hh' := mul_pos (mul_pos (by positivity : 0<2*Real.pi) hnR) hh
    linarith only [hh']
  have hq : q h<1 := Real.exp_lt_one_iff.mpr harg
  have hqp : 0<q h := Real.exp_pos _
  have hden : 1-q h^4≠0 := by
    have hp := pow_lt_pow_left₀ hq hqp.le (n := 4) (by decide)
    norm_num at hp
    linarith only [hp]
  have hcl : h∈closure (Ioo (0:ℝ) h) := by
    rw [closure_Ioo hh.ne]
    exact ⟨hh.le,le_rfl⟩
  let fa : ℝ → ℝ := fun y => 4*Real.pi*(q y*(H-y+t)+q y^3*(H-y-t))/(1-q y^4)
  let fb : ℝ → ℝ := fun y => 4*Real.pi*(q y*(H-y-t)+q y^3*(H-y+t))/(1-q y^4)
  have hqc : Continuous q := by unfold q; fun_prop
  have hca : ContinuousAt fa h := by unfold fa; fun_prop
  have hcb : ContinuousAt fb h := by unfold fb; fun_prop
  change a≤fa h ∧ b≤fb h
  constructor
  · exact ContinuousWithinAt.closure_le hcl continuous_const.continuousWithinAt
      hca.continuousWithinAt (fun y hy => (hb y hy.1 hy.2).1)
  · exact ContinuousWithinAt.closure_le hcl continuous_const.continuousWithinAt
      hcb.continuousWithinAt (fun y hy => (hb y hy.1 hy.2).2)

/-- The actual degree-one map of strips yields its normalized
periodic perturbation, its mean shift bound, and the complete
two-sided coefficient majorant on the center circle. -/
theorem r62_normalized_strip_map {h H : ℝ} (hh : 0<h) (F : ℂ → ℂ)
    (hd : DifferentiableOn ℂ F (goldberg_horizStrip h))
    (hper : ∀ z∈goldberg_horizStrip h,F (z+1)=F z+1)
    (hmap : ∀ z∈goldberg_horizStrip h,-H<(F z).im ∧ (F z).im<H) :
    ∃ c : ℂ, ∃ u : ℂ → ℂ,
      (∀ z : ℂ,u z=2*(Real.pi:ℂ)*Complex.I*(F z-z-c)) ∧
      DifferentiableOn ℂ u (goldberg_horizStrip h) ∧
      (∀ z∈goldberg_horizStrip h,u (z+1)=u z) ∧
      (∀ y : ℝ,-h<y → y<h →
        (∫ x in (0:ℝ)..1,u ((x:ℂ)+(y:ℂ)*Complex.I))=0) ∧
      |c.im|≤H-h ∧
      ∀ n : ℤ, 0<n →
        let q := Real.exp (-(2*Real.pi)*(n:ℝ)*h)
        ‖r55_coeff (fun x => u (x:ℂ)) n‖≤
          4*Real.pi*(q*(H-h+c.im)+q^3*(H-h-c.im))/(1-q^4) ∧
        ‖r55_coeff (fun x => u (x:ℂ)) (-n)‖≤
          4*Real.pi*(q*(H-h-c.im)+q^3*(H-h+c.im))/(1-q^4) := by
  let g : ℂ → ℂ := fun z => F z-z
  have hgd : DifferentiableOn ℂ g (goldberg_horizStrip h) := hd.sub differentiableOn_id
  have hgp : ∀ z∈goldberg_horizStrip h,g (z+1)=g z := by
    intro z hz
    simp only [g,hper z hz]
    ring
  obtain ⟨c,hc⟩ := goldberg_periodic_mean hh hgd hgp
  let u : ℂ → ℂ := fun z => (2*(Real.pi:ℂ)*Complex.I)*(g z-c)
  have hud : DifferentiableOn ℂ u (goldberg_horizStrip h) :=
    (differentiableOn_const _).mul (hgd.sub_const c)
  have hup : ∀ z∈goldberg_horizStrip h,u (z+1)=u z := by
    intro z hz
    simp only [u,hgp z hz]
  have hmean (y : ℝ) (hy0 : -h<y) (hy1 : y<h) :
      (∫ x in (0:ℝ)..1,u ((x:ℂ)+(y:ℂ)*Complex.I))=0 := by
    have hgcont := r62_line_continuous g hgd y hy0 hy1
    change (∫ x in (0:ℝ)..1,(2*(Real.pi:ℂ)*Complex.I)*
      (g ((x:ℂ)+(y:ℂ)*Complex.I)-c))=0
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hgcont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),hc y hy0 hy1]
    simp
  have hrealmean (y : ℝ) (hy0 : -h<y) (hy1 : y<h) :
      (∫ x in (0:ℝ)..1,(u ((x:ℂ)+(y:ℂ)*Complex.I)).re)=0 := by
    have hint := (r62_line_continuous u hud y hy0 hy1).intervalIntegrable (μ := volume) 0 1
    have h := Complex.reCLM.intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at h
    simpa [hmean y hy0 hy1] using h
  have hline (x y : ℝ) : ((x:ℂ)+(y:ℂ)*Complex.I).im=y := by simp [Complex.mul_im]
  have hre (x y : ℝ) :
      (u ((x:ℂ)+(y:ℂ)*Complex.I)).re=
        -(2*Real.pi)*((F ((x:ℂ)+(y:ℂ)*Complex.I)).im-y-c.im) := by
    simp [u,g,Complex.mul_re,Complex.mul_im,Complex.sub_im,hline] <;> ring
  have hplus (y : ℝ) (hy0 : 0<y) (hy1 : y<h) (x : ℝ) :
      -2*Real.pi*(H-y-c.im)≤(u ((x:ℂ)+(y:ℂ)*Complex.I)).re := by
    have hz : ((x:ℂ)+(y:ℂ)*Complex.I)∈goldberg_horizStrip h := by
      change -h<((x:ℂ)+(y:ℂ)*Complex.I).im ∧
        ((x:ℂ)+(y:ℂ)*Complex.I).im<h
      rw [hline]
      exact ⟨by linarith,hy1⟩
    rw [hre]
    have hm := mul_le_mul_of_nonneg_left (hmap _ hz).2.le
      (show 0≤2*Real.pi by positivity)
    linarith only [hm]
  have hminus (y : ℝ) (hy0 : 0<y) (hy1 : y<h) (x : ℝ) :
      (u ((x:ℂ)+((-y:ℝ):ℂ)*Complex.I)).re≤2*Real.pi*(H-y+c.im) := by
    have hz : ((x:ℂ)+((-y:ℝ):ℂ)*Complex.I)∈goldberg_horizStrip h := by
      change -h<((x:ℂ)+((-y:ℝ):ℂ)*Complex.I).im ∧
        ((x:ℂ)+((-y:ℝ):ℂ)*Complex.I).im<h
      rw [hline]
      constructor <;> linarith
    rw [hre]
    have hm := mul_le_mul_of_nonneg_left (hmap _ hz).1.le
      (show 0≤2*Real.pi by positivity)
    linarith only [hm]
  have htinside (y : ℝ) (hy0 : 0<y) (hy1 : y<h) : |c.im|≤H-y := by
    have hp : IntervalIntegrable
        (fun x : ℝ => (u ((x:ℂ)+(y:ℂ)*Complex.I)).re) volume 0 1 :=
      (Complex.continuous_re.comp (r62_line_continuous u hud y (by linarith) hy1)).intervalIntegrable _ _
    have hm : IntervalIntegrable
        (fun x : ℝ => (u ((x:ℂ)+((-y:ℝ):ℂ)*Complex.I)).re) volume 0 1 :=
      (Complex.continuous_re.comp (r62_line_continuous u hud (-y) (by linarith) (by linarith))).intervalIntegrable _ _
    have h1 := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
      (continuous_const.intervalIntegrable _ _) hp (fun x _ => hplus y hy0 hy1 x)
    have h2 := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
      hm (continuous_const.intervalIntegrable _ _) (fun x _ => hminus y hy0 hy1 x)
    rw [hrealmean y (by linarith) hy1] at h1
    rw [hrealmean (-y) (by linarith) (by linarith)] at h2
    norm_num at h1 h2
    apply abs_le.mpr
    constructor
    · by_contra! hb
      have hh' := mul_pos (by positivity : 0<2*Real.pi) (show 0< -(H-y+c.im) by linarith)
      linarith only [h2,hh']
    · by_contra! hb
      have hh' := mul_pos (by positivity : 0<2*Real.pi) (show 0< -(H-y-c.im) by linarith)
      linarith only [h1,hh']
  have hcl : h∈closure (Ioo (0:ℝ) h) := by
    rw [closure_Ioo hh.ne]
    exact ⟨hh.le,le_rfl⟩
  have ht : |c.im|≤H-h :=
    ContinuousWithinAt.closure_le hcl continuous_const.continuousWithinAt
      ((continuous_const.sub continuous_id).continuousWithinAt)
      (fun y hy => htinside y hy.1 hy.2)
  refine ⟨c,u,fun z => rfl,hud,hup,hmean,ht,?_⟩
  intro n hn
  apply r62_deficit_edge h H c.im hh n hn
  intro y hy0 hy1
  have hb := r62_actual_deficit hh u hud hup n hn y
    (2*Real.pi*(H-y-c.im)) (2*Real.pi*(H-y+c.im)) hy0 hy1
    (by intro x hx; have hh := hplus y hy0 hy1 x; linarith only [hh])
    (fun x _ => hminus y hy0 hy1 x)
    (hrealmean y (by linarith) hy1)
    (hrealmean (-y) (by linarith) (by linarith))
  convert hb using 1 <;> ring

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r62_phase_integral_zero
#print axioms NoWanderingDomains.r62_nonnegative_coeff
#print axioms NoWanderingDomains.r62_upper_deficit
#print axioms NoWanderingDomains.r62_complex_height_bounds
#print axioms NoWanderingDomains.r62_center_height
#print axioms NoWanderingDomains.r62_line_continuous
#print axioms NoWanderingDomains.r62_actual_deficit
#print axioms NoWanderingDomains.r62_deficit_edge
#print axioms NoWanderingDomains.r62_normalized_strip_map
