import ActualTargetHeight
import ActualAliasError

namespace NoWanderingDomains
open Complex Set MeasureTheory
open scoped ComplexConjugate BigOperators
noncomputable section

/-- Reflection of the actual Fourier phase, including integer modes. -/
theorem r77_phase_reflect (n : ℤ) (x : ℝ) :
    r55_phase n (1-x)=r55_phase (-n) x := by
  unfold r55_phase
  have he : -(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*((1-x:ℝ):ℂ)=
      ((-n:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) +
      -((-n:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(x:ℂ) := by push_cast; ring
  rw [he,Complex.exp_add,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,_root_.one_zpow,one_mul]

/-- Reflection of the actual integrand proves realness of its
Fourier coefficients, without imposing symmetry on the log branch. -/
theorem r77_even_real_coeff (U : ℝ → ℝ)
    (hs : ∀ x : ℝ,U (1-x)=U x) (n : ℤ) :
    (r55_coeff (fun x => (U x:ℂ)) n).im=0 := by
  let f : ℝ → ℂ := fun x => (U x:ℂ)*r55_phase n x
  have hr : (∫ x in (0:ℝ)..1,f (1-x)) = ∫ x in (0:ℝ)..1,f x := by
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num
  have h1 : r55_coeff (fun x => (U x:ℂ)) (-n)=r55_coeff (fun x => (U x:ℂ)) n := by
    unfold r55_coeff
    rw [← hr]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [f]
    rw [hs,r77_phase_reflect]
  have h2 : conj (r55_coeff (fun x => (U x:ℂ)) (-n)) =
      r55_coeff (fun x => (U x:ℂ)) n := by
    unfold r55_coeff
    rw [← intervalIntegral.intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro x hx
    change conj ((U x:ℂ)*r55_phase (-n) x)=(U x:ℂ)*r55_phase n x
    rw [map_mul,Complex.conj_ofReal,r55_phase_conj]
  rw [h1] at h2
  have h3 := congrArg Complex.im h2
  rw [Complex.conj_im] at h3
  linarith

/-- Invert the two actual complex height equations. The imaginary
parts vanish because the two real-log coefficients are real. -/
theorem r77_inverse_height (q : ℝ) (A B P M : ℂ)
    (hq0 : 0<q) (hq1 : q<1) (hP : P.im=0) (hM : M.im=0)
    (hp : (q:ℂ)^2*A+conj B=2*(q:ℂ)*P)
    (hm : A+(q:ℂ)^2*conj B=2*(q:ℂ)*M) :
    A.im=0 ∧ B.im=0 ∧
    A.re=2*(q*M.re-q^3*P.re)/(1-q^4) ∧
    B.re=2*(q*P.re-q^3*M.re)/(1-q^4) := by
  have hpR := congrArg Complex.re hp
  have hmR := congrArg Complex.re hm
  have hpI := congrArg Complex.im hp
  have hmI := congrArg Complex.im hm
  rw [← Complex.ofReal_pow] at hpR hmR hpI hmI
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,sub_zero,add_zero,zero_add,
    hP,hM,neg_zero] at hpR hmR hpI hmI
  have hden : 0<1-q^4 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hq1 hq0.le (n := 4) (by decide))
  have hAI : (1-q^4)*A.im=0 := by linear_combination hmI-q^2*hpI
  have ha := (mul_eq_zero.mp hAI).resolve_left hden.ne'
  have hb : B.im=0 := by rw [ha] at hpI; linarith only [hpI]
  refine ⟨ha,hb,?_,?_⟩
  · apply (eq_div_iff hden.ne').2
    linear_combination hmR-q^2*hpR
  · apply (eq_div_iff hden.ne').2
    linear_combination hpR-q^2*hmR

/-- The nonzero target coefficients are precisely the real
two-height inverse of the actual Fourier integrals. -/
theorem r77_actual_inverse {h : ℝ} (hh : 0<h) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hp : ∀ z∈goldberg_horizStrip h,g (z+1)=g z)
    (U : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (hrel : ∀ x y : ℝ, -h<y → y<h →
      (g ((x:ℂ)+(y:ℂ)*Complex.I)).re=U x y+c y)
    (hs : ∀ x y : ℝ, -h<y → y<h → U (1-x) y=U x y)
    (n : ℤ) (hn : 0<n) (y : ℝ) (hy0 : 0<y) (hy1 : y<h) :
    let q := Real.exp (-(2*Real.pi)*(n:ℝ)*y)
    let A := r55_coeff (fun x => g (x:ℂ)) n
    let B := r55_coeff (fun x => g (x:ℂ)) (-n)
    let P := r55_coeff (fun x => (U x y:ℂ)) n
    let M := r55_coeff (fun x => (U x (-y):ℂ)) n
    A.im=0 ∧ B.im=0 ∧
    A.re=2*(q*M.re-q^3*P.re)/(1-q^4) ∧
    B.re=2*(q*P.re-q^3*M.re)/(1-q^4) := by
  dsimp only
  let q := Real.exp (-(2*Real.pi)*(n:ℝ)*y)
  have hnR : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hq0 : 0<q := Real.exp_pos _
  have hq1 : q<1 := by
    dsimp [q]
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hnR) hy0
  have hP := r77_even_real_coeff (fun x => U x y) (fun x => hs x y (by linarith) hy1) n
  have hM := r77_even_real_coeff (fun x => U x (-y)) (fun x => hs x (-y) (by linarith) (by linarith)) n
  have he := r70_target_height hh g hd hp U c hrel n hn y hy0 hy1
  exact r77_inverse_height q _ _ _ _ hq0 hq1 hP hM he.1 he.2

/-- The constant mode is the average of the two actual logarithm
means. No choice of branch or unknown winding is required. -/
theorem r77_actual_zero_mode {h : ℝ} (hh : 0<h) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hp : ∀ z∈goldberg_horizStrip h,g (z+1)=g z)
    (U : ℝ → ℝ → ℝ) (k y : ℝ)
    (hrel : ∀ x y : ℝ, -h<y → y<h →
      (g ((x:ℂ)+(y:ℂ)*Complex.I)).re=U x y+k*y)
    (hy0 : 0<y) (hy1 : y<h) :
    (r55_coeff (fun x => g (x:ℂ)) 0).re =
      ((r55_coeff (fun x => (U x y:ℂ)) 0).re+
        (r55_coeff (fun x => (U x (-y):ℂ)) 0).re)/2 := by
  obtain ⟨a,ha⟩ := goldberg_periodic_mean hh hd hp
  have hline (z : ℝ) (hz0 : -h<z) (hz1 : z<h) :
      a.re=(r55_coeff (fun x => (U x z:ℂ)) 0).re+k*z := by
    let f : ℝ → ℂ := fun x => g ((x:ℂ)+(z:ℂ)*Complex.I)
    have hfc : Continuous f := r62_line_continuous g hd z hz0 hz1
    have hf : IntervalIntegrable f volume (0:ℝ) 1 := hfc.intervalIntegrable _ _
    have hre := Complex.reCLM.intervalIntegral_comp_comm hf
    simp only [Complex.reCLM_apply] at hre
    have he : (∫ x in (0:ℝ)..1,(f x).re)=a.re := by
      exact hre.symm.trans (congrArg Complex.re (ha z hz0 hz1))
    have hU : Continuous (fun x => U x z) := by
      have hEq : (fun x => U x z)=fun x => (f x).re-k*z := by
        funext x
        dsimp [f]
        rw [hrel x z hz0 hz1]
        ring
      rw [hEq]
      exact (Complex.continuous_re.comp hfc).sub continuous_const
    have heq : (∫ x in (0:ℝ)..1,(f x).re)=
        (∫ x in (0:ℝ)..1,U x z)+k*z := by
      calc
        _ = ∫ x in (0:ℝ)..1,U x z+k*z := by
          apply intervalIntegral.integral_congr
          intro x hx
          exact hrel x z hz0 hz1
        _ = _ := by
          rw [intervalIntegral.integral_add (hU.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _)]
          norm_num
    have hb : (r55_coeff (fun x => (U x z:ℂ)) 0).re =
        ∫ x in (0:ℝ)..1,U x z := by
      simp only [r55_coeff,r55_phase,Int.cast_zero,neg_zero,zero_mul,
        Complex.exp_zero,mul_one,intervalIntegral.integral_ofReal,Complex.ofReal_re]
    rw [hb]
    linarith only [he,heq]
  have h0 : r55_coeff (fun x => g (x:ℂ)) 0=a := by
    simpa [r55_coeff,r55_phase] using ha 0 (by linarith) hh
  rw [h0]
  have hp' := hline y (by linarith) hy1
  have hm' := hline (-y) (by linarith) (by linarith)
  linarith only [hp',hm']

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r77_phase_reflect
#print axioms NoWanderingDomains.r77_even_real_coeff
#print axioms NoWanderingDomains.r77_inverse_height
#print axioms NoWanderingDomains.r77_actual_inverse
#print axioms NoWanderingDomains.r77_actual_zero_mode
