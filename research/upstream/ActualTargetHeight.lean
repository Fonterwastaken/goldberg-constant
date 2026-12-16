import SourceDeficit

namespace NoWanderingDomains
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

/-- Adding a constant affects only the zero mode of the actual
interval Fourier coefficient, not any of its nonzero modes. -/
theorem r70_coeff_add_constant (f : ℝ → ℂ) (hf : Continuous f)
    (c : ℂ) (n : ℤ) (hn : n≠0) :
    r55_coeff (fun x => f x+c) n=r55_coeff f n := by
  have hp : Continuous (r55_phase n) := by unfold r55_phase; fun_prop
  have h1 : IntervalIntegrable (fun x => f x*r55_phase n x) volume 0 1 :=
    (hf.mul hp).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => c*r55_phase n x) volume 0 1 :=
    (continuous_const.mul hp).intervalIntegrable _ _
  unfold r55_coeff
  simp only [add_mul]
  rw [intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul,
    r62_phase_integral_zero n hn,mul_zero,add_zero]

/-- Local rather than globally assumed uniform bound for an actual
interval Fourier integral. -/
theorem r70_coeff_sup_on (f : ℝ → ℂ) (n : ℤ) (C : ℝ)
    (hb : ∀ x∈Icc (0:ℝ) 1,‖f x‖≤C) :
    ‖r55_coeff f n‖≤C := by
  unfold r55_coeff
  have h : ∀ x∈Set.uIoc (0:ℝ) 1, ‖f x*r55_phase n x‖≤C := by
    intro x hx
    rw [norm_mul,r55_phase_norm,mul_one]
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hx
    exact hb x (Ioc_subset_Icc_self hx)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const h
  norm_num at he
  exact he

/-- Recover the two-height equations from actual holomorphic
periodicity, without assuming any convergence, real symmetry,
or coefficient identity. This is the general equation underlying
both the target envelope and source-deficit bounds. -/
theorem r70_height_equations {h : ℝ} (hh : 0<h) (u : ℂ → ℂ)
    (hd : DifferentiableOn ℂ u (goldberg_horizStrip h))
    (hp : ∀ z∈goldberg_horizStrip h,u (z+1)=u z)
    (n : ℤ) (hn : 0<n) (y : ℝ) (hy0 : 0<y) (hy1 : y<h) :
    let q := Real.exp (-(2*Real.pi)*(n:ℝ)*y)
    let A := r55_coeff (fun x => u (x:ℂ)) n
    let B := r55_coeff (fun x => u (x:ℂ)) (-n)
    let P := r55_coeff (fun x => ((u ((x:ℂ)+(y:ℂ)*Complex.I)).re:ℂ)) n
    let M := r55_coeff (fun x => ((u ((x:ℂ)+((-y:ℝ):ℂ)*Complex.I)).re:ℂ)) n
    (q:ℂ)^2*A+conj B=2*(q:ℂ)*P ∧
    A+(q:ℂ)^2*conj B=2*(q:ℂ)*M := by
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
  exact ⟨hp',hm'⟩

/-- When the real part of a periodic logarithm differs from the
actual sampled real logarithm only by a height-dependent constant,
the actual nonzero Fourier integrals satisfy the same equations.
The constant is never added to the DFT error budget. -/
theorem r70_target_height {h : ℝ} (hh : 0<h) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hp : ∀ z∈goldberg_horizStrip h,g (z+1)=g z)
    (U : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (hrel : ∀ x y : ℝ, -h<y → y<h →
      (g ((x:ℂ)+(y:ℂ)*Complex.I)).re=U x y+c y)
    (n : ℤ) (hn : 0<n) (y : ℝ) (hy0 : 0<y) (hy1 : y<h) :
    let q := Real.exp (-(2*Real.pi)*(n:ℝ)*y)
    let A := r55_coeff (fun x => g (x:ℂ)) n
    let B := r55_coeff (fun x => g (x:ℂ)) (-n)
    let P := r55_coeff (fun x => (U x y:ℂ)) n
    let M := r55_coeff (fun x => (U x (-y):ℂ)) n
    (q:ℂ)^2*A+conj B=2*(q:ℂ)*P ∧
    A+(q:ℂ)^2*conj B=2*(q:ℂ)*M := by
  have hline (z : ℝ) (hz0 : -h<z) (hz1 : z<h) :
      r55_coeff (fun x : ℝ => ((g ((x:ℂ)+(z:ℂ)*Complex.I)).re:ℂ)) n =
        r55_coeff (fun x => (U x z:ℂ)) n := by
    have hc : Continuous (fun x => (U x z:ℂ)) := by
      have he : (fun x => (U x z:ℂ)) =
          fun x : ℝ => ((g ((x:ℂ)+(z:ℂ)*Complex.I)).re:ℂ)-(c z:ℂ) := by
        funext x
        rw [hrel x z hz0 hz1,Complex.ofReal_add]
        ring
      rw [he]
      exact (Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp (r62_line_continuous g hd z hz0 hz1))).sub
          continuous_const
    have he : (fun x : ℝ => ((g ((x:ℂ)+(z:ℂ)*Complex.I)).re:ℂ)) =
        fun x => (U x z:ℂ)+(c z:ℂ) := by
      funext x
      rw [hrel x z hz0 hz1,Complex.ofReal_add]
    rw [he,r70_coeff_add_constant _ hc _ n hn.ne']
  have he := r70_height_equations hh g hd hp n hn y hy0 hy1
  dsimp only at he ⊢
  rw [hline y (by linarith) hy1,hline (-y) (by linarith) (by linarith)] at he
  exact he

/-- Turn actual two-height Fourier integrals into the explicit
coefficient envelope 2 C q/(1-q²), using only a uniform real-log
bound on those two lines. -/
theorem r70_target_decay {h : ℝ} (hh : 0<h) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hp : ∀ z∈goldberg_horizStrip h,g (z+1)=g z)
    (U : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (hrel : ∀ x y : ℝ, -h<y → y<h →
      (g ((x:ℂ)+(y:ℂ)*Complex.I)).re=U x y+c y)
    (n : ℤ) (hn : 0<n) (y C : ℝ) (hy0 : 0<y) (hy1 : y<h)
    (hC : 0≤C)
    (hplus : ∀ x∈Icc (0:ℝ) 1, |U x y|≤C)
    (hminus : ∀ x∈Icc (0:ℝ) 1, |U x (-y)|≤C) :
    let q := Real.exp (-(2*Real.pi)*(n:ℝ)*y)
    ‖r55_coeff (fun x => g (x:ℂ)) n‖≤2*C*q/(1-q^2) ∧
    ‖r55_coeff (fun x => g (x:ℂ)) (-n)‖≤2*C*q/(1-q^2) := by
  dsimp only
  let q := Real.exp (-(2*Real.pi)*(n:ℝ)*y)
  let A := r55_coeff (fun x => g (x:ℂ)) n
  let B := r55_coeff (fun x => g (x:ℂ)) (-n)
  let P := r55_coeff (fun x => (U x y:ℂ)) n
  let M := r55_coeff (fun x => (U x (-y):ℂ)) n
  have hP : ‖P‖≤C := r70_coeff_sup_on _ n C (by
    intro x hx; rw [Complex.norm_real,Real.norm_eq_abs]; exact hplus x hx)
  have hM : ‖M‖≤C := r70_coeff_sup_on _ n C (by
    intro x hx; rw [Complex.norm_real,Real.norm_eq_abs]; exact hminus x hx)
  have hq0 : 0<q := Real.exp_pos _
  have hnR : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have harg : -(2*Real.pi)*(n:ℝ)*y<0 := by
    have hh' := mul_pos (mul_pos (by positivity : 0<2*Real.pi) hnR) hy0
    linarith only [hh']
  have hq1 : q<1 := by dsimp [q]; exact Real.exp_lt_one_iff.mpr harg
  have he := r70_target_height hh g hd hp U c hrel n hn y hy0 hy1
  change (q:ℂ)^2*A+conj B=2*(q:ℂ)*P ∧ A+(q:ℂ)^2*conj B=2*(q:ℂ)*M at he
  obtain ⟨ha,hb⟩ := r62_complex_height_bounds q A (conj B) P M hq0 hq1 he.1 he.2
  rw [Complex.norm_conj] at hb
  have hden : 0<1-q^4 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hq1 hq0.le (n := 4) (by decide))
  have hden2 : 0<1-q^2 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hq1 hq0.le (n := 2) (by decide))
  have heq : 2*(q*C+q^3*C)/(1-q^4)=2*C*q/(1-q^2) := by
    apply (div_eq_div_iff hden.ne' hden2.ne').2
    ring
  have hbound (X Y : ℂ) (hx : ‖X‖≤C) (hy : ‖Y‖≤C) :
      2*(q*‖X‖+q^3*‖Y‖)/(1-q^4)≤2*C*q/(1-q^2) := by
    rw [← heq]
    apply div_le_div_of_nonneg_right _ hden.le
    have h1 := mul_le_mul_of_nonneg_left hx hq0.le
    have h2 := mul_le_mul_of_nonneg_left hy (show 0≤q^3 by positivity)
    linarith only [h1,h2]
  exact ⟨ha.trans (hbound M P hM hP),hb.trans (hbound P M hP hM)⟩

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r70_coeff_add_constant
#print axioms NoWanderingDomains.r70_coeff_sup_on
#print axioms NoWanderingDomains.r70_height_equations
#print axioms NoWanderingDomains.r70_target_height
#print axioms NoWanderingDomains.r70_target_decay
