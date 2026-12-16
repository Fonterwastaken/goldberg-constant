import Problem1bGlobalGrowth
import Problem1bCuspGrowth

/- Phase selection from modular heights, without the infinite product:
   away from the pole cusp q=-1 the coefficient is at most pi^2/4.
   This is strictly sufficient for the extremal boundary profile. -/
namespace NoWanderingDomains
open Complex Metric Set Filter
open scoped MatrixGroups Modular Topology

theorem goldberg_phase_strip_bound (κ : ℝ) (hκ : 0 < κ) :
    ∃ Y C : ℝ, 0 < Y ∧ 0 ≤ C ∧ ∀ τ : UpperHalfPlane,
      |τ.re| ≤ 1-κ → τ.im < Y →
      Real.log ‖1-modularLambdaH (τ:ℂ)‖ ≤ Real.pi/(4*τ.im)+C := by
  obtain ⟨C,hC,hfd⟩ := upperHeight_fd_bound
  let A := max 1 (Real.log 512/Real.pi)
  have hA : 0<A := one_pos.trans_le (le_max_left _ _)
  let Y := min (1/2:ℝ) (min (κ/2) (1/(4*A)))
  have hY : 0<Y := lt_min (by norm_num) (lt_min (half_pos hκ) (by positivity))
  refine ⟨Y,C,hY,hC,?_⟩
  intro τ hx hy
  let y := τ.im
  let x := τ.re
  have hy0 : 0<y := τ.im_pos
  have hy2 : y<1/2 := hy.trans_le (min_le_left _ _)
  have hyκ : y<κ/2 := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyA : y<1/(4*A) := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨γ,hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  let c : ℤ := γ 1 0
  let d : ℤ := γ 1 1
  have hheight : (γ • τ).im = y/(((c:ℝ)*x+(d:ℝ))^2+(c:ℝ)^2*y^2) := by
    rw [ModularGroup.im_smul_eq_div_normSq,ModularGroup.denom_apply]
    have he : Complex.normSq ((γ 1 0)*(τ:ℂ)+(γ 1 1)) =
      ((γ 1 0)*τ.re+(γ 1 1))^2+(γ 1 0)^2*τ.im^2 := by
      simp [Complex.normSq_apply]; ring
    rw [he]
  have htarget (hb : (γ • τ).im ≤ 1/(4*y)) :
      Real.log ‖1-modularLambdaH (τ:ℂ)‖ ≤ Real.pi/(4*τ.im)+C := by
    have hh := hfd (γ • τ) hγ
    rw [upperHeight_invariant] at hh
    have hl := lambdaHeight_ge (modularLambdaH (τ:ℂ))
    change Real.log ‖1-modularLambdaH (τ:ℂ)‖ ≤ upperHeight τ at hl
    have hmul := mul_le_mul_of_nonneg_left hb Real.pi_pos.le
    change Real.log ‖1-modularLambdaH (τ:ℂ)‖ ≤ Real.pi/(4*y)+C
    rw [show Real.pi/(4*y)=Real.pi*(1/(4*y)) by ring]
    linarith
  by_cases hc : c=0
  · have hh := goldberg_height_distortion γ τ
    have hd : d≠0 := by
      intro hd
      change γ 1 0=0 at hc
      change γ 1 1=0 at hd
      exact zero_ne_one (by simpa only [Matrix.det_fin_two,hc,hd,mul_zero,sub_zero] using γ.det_coe)
    have hd2 : (1:ℝ)≤(d:ℝ)^2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hd)
    apply htarget
    rw [hheight,hc]
    push_cast
    simp only [zero_mul,zero_add,zero_pow (by decide : (2:ℕ)≠0),add_zero]
    have hden : 0<(d:ℝ)^2 := by linarith
    have hb : y/(d:ℝ)^2≤y := (div_le_iff₀ hden).mpr (by nlinarith [mul_nonneg hy0.le (sub_nonneg.mpr hd2)])
    have hyb : y≤1/(4*y) := (le_div_iff₀ (by positivity : 0<4*y)).mpr
      (by nlinarith [mul_nonneg hy0.le (show 0≤1/2-y by linarith)])
    exact hb.trans hyb
  have hcn : 1≤|c| := Int.one_le_abs hc
  by_cases hcl : 2≤|c|
  · have hc2 : (4:ℝ)≤(c:ℝ)^2 := by
      have hh : (2:ℝ)≤|(c:ℝ)| := by exact_mod_cast hcl
      have he := sq_abs (c:ℝ)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤|(c:ℝ)|+2 by positivity)]
    have hden : 4*y^2≤((c:ℝ)*x+(d:ℝ))^2+(c:ℝ)^2*y^2 := by
      nlinarith [sq_nonneg ((c:ℝ)*x+(d:ℝ)),mul_nonneg (sub_nonneg.mpr hc2) (sq_nonneg y)]
    have hp : 0<4*y^2 := by positivity
    apply htarget
    rw [hheight]
    calc
      y/(((c:ℝ)*x+(d:ℝ))^2+(c:ℝ)^2*y^2)≤y/(4*y^2) :=
        div_le_div_of_nonneg_left hy0.le hp hden
      _ = 1/(4*y) := by field_simp [hy0.ne'] <;> ring
  have hcu : |c|=1 := by omega
  have hca : |(c:ℝ)|=1 := by exact_mod_cast hcu
  have hc2 : (c:ℝ)^2=1 := by rw [← sq_abs,hca]; norm_num
  by_cases hd : d=0
  · have hden : ((c:ℝ)*x+(d:ℝ))^2+(c:ℝ)^2*y^2=x^2+y^2 := by
      rw [hd]; push_cast; simp only [add_zero,mul_pow,hc2,one_mul]
    have hval : (γ • τ).im = y/(x^2+y^2) := by rw [hheight,hden]
    by_cases hsmall : (γ • τ).im ≤ 1/(4*y)
    · exact htarget hsmall
    have hYlarge : A ≤ (γ • τ).im := by
      have hh := (lt_div_iff₀ (by positivity : 0<4*A)).mp hyA
      have hh' : A < 1/(4*y) := (lt_div_iff₀ (by positivity : 0<4*y)).mpr (by nlinarith only [hh])
      exact (hh'.trans (lt_of_not_ge hsmall)).le
    have hS : (-1/(τ:ℂ)).im=(γ • τ).im := by
      rw [hval]
      simp only [Complex.div_im,Complex.neg_re,Complex.one_re,Complex.neg_im,Complex.one_im,
        neg_zero,zero_mul,neg_one_mul,zero_sub,neg_neg,Complex.normSq_apply]
      dsimp [x,y]
      ring
    have hyS : 1≤(-1/(τ:ℂ)).im := (le_max_left _ _).trans (hYlarge.trans_eq hS.symm)
    have hlog : Real.log 512≤Real.pi*(-1/(τ:ℂ)).im := by
      have hh : Real.log 512/Real.pi ≤ (-1/(τ:ℂ)).im :=
        (le_max_right _ _).trans (hYlarge.trans_eq hS.symm)
      exact (div_le_iff₀ Real.pi_pos).mp hh |>.trans_eq (mul_comm _ _)
    have hsmall' : Real.exp (-Real.pi*(-1/(τ:ℂ)).im)≤1/512 := by
      calc
        Real.exp (-Real.pi*(-1/(τ:ℂ)).im)≤Real.exp (-Real.log 512) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = 1/512 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<512),one_div]
    have ⟨_,hb⟩ := goldberg_lambda_cusp_norm_bounds hyS hsmall'
    have hB : ‖1-modularLambdaH (τ:ℂ)‖≤1 := by
      rw [← goldberg_lambda_S_formula τ.im_pos]
      linarith
    have hh := Real.log_nonpos (norm_nonneg _) hB
    exact hh.trans (add_nonneg (by positivity) hC)
  · have hda : (1:ℝ)≤|(d:ℝ)| := by exact_mod_cast Int.one_le_abs hd
    have hcx : |(c:ℝ)*x|≤1-κ := by rw [abs_mul,hca,one_mul]; exact hx
    have hab : κ≤|(c:ℝ)*x+(d:ℝ)| := by
      have hh := abs_sub_abs_le_abs_sub (d:ℝ) (-((c:ℝ)*x))
      rw [abs_neg,sub_neg_eq_add,add_comm] at hh
      linarith
    have hsq : κ^2≤((c:ℝ)*x+(d:ℝ))^2 := by
      have hh := pow_le_pow_left₀ hκ.le hab 2
      simpa only [sq_abs] using hh
    have hyκ2 : 4*y^2≤κ^2 := by
      nlinarith [mul_nonneg (show 0≤κ-2*y by linarith) (show 0≤κ+2*y by positivity)]
    have hden : 4*y^2≤((c:ℝ)*x+(d:ℝ))^2+(c:ℝ)^2*y^2 := by
      linarith [mul_nonneg (sq_nonneg (c:ℝ)) (sq_nonneg y)]
    apply htarget
    rw [hheight]
    calc
      y/(((c:ℝ)*x+(d:ℝ))^2+(c:ℝ)^2*y^2)≤y/(4*y^2) :=
        div_le_div_of_nonneg_left hy0.le (by positivity) hden
      _ = 1/(4*y) := by field_simp [hy0.ne'] <;> ring

end NoWanderingDomains

#print axioms NoWanderingDomains.goldberg_phase_strip_bound
