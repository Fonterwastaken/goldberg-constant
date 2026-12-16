import Problem1bDiscriminantCusp
import Problem1bSeriesProduct

namespace Goldberg1bSeries
open Complex Set Metric Filter NoWanderingDomains
open scoped Topology BigOperators
set_option maxHeartbeats 1500000

noncomputable def eulerProduct (q : ℂ) : ℂ := ∏' n : ℕ, (1-q^(n+1))
noncomputable def oddMinus (q : ℂ) : ℂ := ∏' n : ℕ, (1-q^(2*n+1))
noncomputable def oddPlus (q : ℂ) : ℂ := ∏' n : ℕ, (1+q^(2*n+1))
noncomputable def evenMinus (q : ℂ) : ℂ := ∏' n : ℕ, (1-q^(2*n+2))

theorem summable_shifted_powers (q : ℂ) (hq : ‖q‖<1) (m k : ℕ) (hm : 1≤m) :
    Summable (fun n : ℕ => ‖q^(m*n+k)‖) := by
  apply (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)

theorem one_sub_power_ne (q : ℂ) (hq : ‖q‖<1) (m : ℕ) (hm : 0<m) :
    1-q^m≠0 := by
  intro he
  have hh : q^m=1 := by linear_combination -he
  have hp : ‖q^m‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hm.ne'
  rw [hh,norm_one] at hp
  exact lt_irrefl _ hp

theorem product_even_odd (q : ℂ) (hq : ‖q‖<1) :
    eulerProduct q=oddMinus q*evenMinus q := by
  have hm : Multipliable (fun n : ℕ => 1-q^(2*n+1)) := by
    simpa [sub_eq_add_neg] using (multipliable_one_add_of_summable
      (f:=fun n : ℕ => -q^(2*n+1)) (by simpa only [norm_neg] using summable_shifted_powers q hq 2 1 (by norm_num)))
  have he : Multipliable (fun n : ℕ => 1-q^(2*n+2)) := by
    simpa [sub_eq_add_neg] using (multipliable_one_add_of_summable
      (f:=fun n : ℕ => -q^(2*n+2)) (by simpa only [norm_neg] using summable_shifted_powers q hq 2 2 (by norm_num)))
  exact (tprod_even_mul_odd (f:=fun n : ℕ => 1-q^(n+1)) hm he).symm

theorem evenMinus_ne (q : ℂ) (hq : ‖q‖<1) : evenMinus q≠0 := by
  unfold evenMinus
  simpa only [sub_eq_add_neg] using
    (tprod_one_add_ne_zero_of_summable (f:=fun n : ℕ => -q^(2*n+2))
      (fun n => by simpa only [← sub_eq_add_neg] using one_sub_power_ne q hq _ (by omega))
      (by simpa only [norm_neg] using summable_shifted_powers q hq 2 2 (by norm_num)))

theorem euler_ratio (q : ℂ) (hq : ‖q‖<1) :
    eulerProduct q/eulerProduct (-q)=oddMinus q/oddPlus q := by
  rw [product_even_odd q hq,product_even_odd (-q) (by simpa using hq)]
  have he : evenMinus (-q)=evenMinus q := by
    unfold evenMinus
    apply tprod_congr
    intro n
    rw [Even.neg_pow (show Even (2*n+2) from ⟨n+1,by omega⟩)]
  have ho : oddMinus (-q)=oddPlus q := by
    unfold oddMinus oddPlus
    apply tprod_congr
    intro n
    rw [Odd.neg_pow (show Odd (2*n+1) from ⟨n,rfl⟩)]
    ring
  rw [he,ho]
  exact mul_div_mul_right _ _ (evenMinus_ne q hq)

theorem delta_euler (τ : UpperHalfPlane) :
    ModularForm.discriminant τ=Function.Periodic.qParam 1 (τ:ℂ)*
      (eulerProduct (Function.Periodic.qParam 1 (τ:ℂ)))^24 := by
  let q := Function.Periodic.qParam 1 (τ:ℂ)
  have hq : ‖q‖<1 := by
    unfold q
    rw [Function.Periodic.norm_qParam]
    apply Real.exp_lt_one_iff.mpr
    simp
    nlinarith [Real.pi_pos,τ.im_pos]
  have hm : Multipliable (fun n : ℕ => 1-q^(n+1)) := by
    simpa [sub_eq_add_neg] using (multipliable_one_add_of_summable
      (f:=fun n : ℕ => -q^(n+1)) (by simpa [norm_neg] using summable_shifted_powers q hq 1 1 (by norm_num)))
  rw [ModularForm.discriminant_eq_q_prod]
  change q*(∏' n : ℕ,(1-ModularForm.eta_q n (τ:ℂ))^24)=_
  have h (n : ℕ) : ModularForm.eta_q n (τ:ℂ)=q^(n+1) := by
    rw [ModularForm.eta_q_eq_pow]
    simp [q,Function.Periodic.qParam]
  simp_rw [h]
  rw [hm.tprod_pow]
  rfl

theorem Bseries_cube (q : ℂ) (hq : ‖q‖<1) :
    Bseries q^3=goldbergCyclicB q^3 := by
  by_cases hn : q=0
  · subst q
    simp [Bseries,goldberg_cyclicB_zero]
  let τ : UpperHalfPlane := ⟨Function.Periodic.invQParam 2 q,goldberg_invQParam_im_pos hn hq⟩
  have hnome : Function.Periodic.qParam 2 (τ:ℂ)=q :=
    Function.Periodic.qParam_right_inv (by norm_num : (2:ℝ)≠0) hn
  obtain ⟨ha,hb,hc⟩ := discriminant_theta_identity (τ:ℂ) τ.im_pos
  have hA : deltaA (τ:ℂ)=q*(eulerProduct q)^24 := by
    change ModularForm.discriminant (halfτ τ)=_
    rw [delta_euler,delta_nome_half,hnome]
  have hB : deltaB (τ:ℂ)=q*(eulerProduct (-q))^24 := by
    change -ModularForm.discriminant (shiftHalfτ τ)=_
    rw [delta_euler,delta_nome_shift,hnome]
    ring
  have hE : eulerProduct (-q)≠0 := by
    have hh := deltaComplex_ne (((τ:ℂ)+1)/2) (shiftHalfτ τ).im_pos
    intro h
    apply hh
    have hh' : -deltaComplex (((τ:ℂ)+1)/2)=q*(eulerProduct (-q))^24 := hB
    rw [h,zero_pow (by decide : (24:ℕ)≠0),mul_zero,neg_eq_zero] at hh'
    exact hh'
  have hcub := theta_ratio_cube (τ:ℂ) τ.im_pos
  rw [← ha,← hb,hA,hB,mul_div_mul_left _ _ hn,← div_pow,euler_ratio q hq] at hcub
  rw [Bseries_product q hq,← pow_mul]
  have hmod : goldbergCyclicB q=1-modularLambdaH (τ:ℂ) := by
    unfold goldbergCyclicB
    rw [goldberg_cusp_eq_lambda hn]
  rw [hmod]
  exact hcub

/-- Uniform convergence of the exponent on every compact subdisk. -/
theorem Bseries_continuousOn : ContinuousOn Bseries (ball (0:ℂ) 1) := by
  intro q hq
  let r := (1+‖q‖)/2
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r<1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hq]
  have hqr : ‖q‖<r := by dsimp [r]; linarith [mem_ball_zero_iff.mp hq]
  let F (k : ℕ) (z : ℂ) := z^(2*k+1)/(((2*k+1:ℕ):ℂ)*(1-z^(2*(2*k+1))))
  have hcont : ContinuousOn (fun z => ∑' k : ℕ,F k z) (ball (0:ℂ) r) := by
    apply continuousOn_tsum (u:=fun k : ℕ => (1-r^2)⁻¹*r^k)
    · intro k
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro z hz
      have hzn : ‖z‖<1 := (mem_ball_zero_iff.mp hz).trans hr1
      exact mul_ne_zero (by exact_mod_cast (show 2*k+1≠0 by omega))
        (one_sub_power_ne z hzn _ (by omega))
    · exact (summable_geometric_of_lt_one hr.le hr1).mul_left _
    · intro k z hz
      have hzn := mem_ball_zero_iff.mp hz
      have hp : ‖z^ (2*(2*k+1))‖≤r^2 := by
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) hzn.le _).trans
          (pow_le_pow_of_le_one hr.le hr1.le (by omega))
      have hd : 1-r^2≤‖1-z^(2*(2*k+1))‖ := by
        have hh := norm_sub_norm_le (1:ℂ) (z^(2*(2*k+1)))
        rw [norm_one] at hh
        linarith
      have hdpos : 0<1-r^2 := by nlinarith
      have hd' : 0<‖1-z^(2*(2*k+1))‖ := hdpos.trans_le hd
      have hn : ‖z^(2*k+1)‖≤r^k := by
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) hzn.le _).trans
          (pow_le_pow_of_le_one hr.le hr1.le (by omega))
      have hnat : 1≤((2*k+1:ℕ):ℝ) := by exact_mod_cast (show 1≤2*k+1 by omega)
      have hd'' : 1-r^2≤((2*k+1:ℕ):ℝ)*‖1-z^(2*(2*k+1))‖ := by
        exact hd.trans (by simpa using mul_le_mul_of_nonneg_right hnat hd'.le)
      change ‖z^(2*k+1)/(((2*k+1:ℕ):ℂ)*(1-z^(2*(2*k+1))))‖≤_
      rw [norm_div,norm_mul,Complex.norm_natCast,inv_mul_eq_div]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) hdpos hd'').trans
        (div_le_div_of_nonneg_right hn hdpos.le)
  have hB : ContinuousOn Bseries (ball (0:ℂ) r) := by
    exact Complex.continuous_exp.continuousOn.comp
      (continuousOn_const.mul hcont) (mapsTo_univ _ _)
  exact (hB.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hqr))).continuousWithinAt

/-- A continuous cube root on the disk is fixed by its value at zero.
    The gap follows from the factorization of x³−1. -/
theorem cube_root_separation (v : ℂ) (hv : v^3=1) (hne : v≠1) : 1≤‖v-1‖ := by
  have hn : ‖v‖=1 := by
    have hh := congrArg norm hv
    rw [norm_pow,norm_one] at hh
    have hpos : 0<‖v‖^2+‖v‖+1 := by positivity
    have he : (‖v‖-1)*(‖v‖^2+‖v‖+1)=0 := by nlinarith only [hh]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hpos.ne')
  have hf : (v-1)*(v^2+v+1)=0 := by linear_combination hv
  have hq : v^2+v+1=0 := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hne)
  have he : (v-1)*(v+2)=(-3:ℂ) := by linear_combination hq
  have hh := congrArg norm he
  rw [norm_mul,norm_neg,show ‖(3:ℂ)‖=3 by norm_num] at hh
  have hbound := norm_add_le v (2:ℂ)
  rw [hn,show ‖(2:ℂ)‖=2 by norm_num] at hbound
  nlinarith [mul_le_mul_of_nonneg_left hbound (norm_nonneg (v-1))]

theorem Bseries_eq_concrete (q : ℂ) (hq : ‖q‖<1) :
    Bseries q=goldbergCyclicB q := by
  let U := ball (0:ℂ) 1
  let R (z : ℂ) := Bseries z/goldbergCyclicB z
  have hcont : ContinuousOn R U := Bseries_continuousOn.div goldberg_cyclicB_holomorphic.continuousOn
    (fun z hz => goldberg_cyclicB_nonzero (mem_ball_zero_iff.mp hz))
  have hroot (z : ℂ) (hz : z∈U) : R z^3=1 := by
    unfold R
    rw [div_pow,Bseries_cube z (mem_ball_zero_iff.mp hz),
      div_self (pow_ne_zero _ (goldberg_cyclicB_nonzero (mem_ball_zero_iff.mp hz)))]
  have h0 : R 0=1 := by simp [R,Bseries,goldberg_cyclicB_zero]
  have hqU : q∈U := mem_ball_zero_iff.mpr hq
  have hzero : (0:ℂ)∈U := mem_ball_self one_pos
  by_contra hbad
  have hRne : R q≠1 := by
    intro he
    exact hbad ((div_eq_one_iff_eq (goldberg_cyclicB_nonzero hq)).mp he)
  let d (z : ℂ) := ‖R z-1‖
  have hdcont : ContinuousOn d U := (hcont.sub continuousOn_const).norm
  have hconn := (convex_ball (0:ℂ) 1).isPreconnected.image d hdcont
  have hd0 : 0∈d '' U := ⟨0,hzero,by simp [d,h0]⟩
  have hdq : d q∈d '' U := mem_image_of_mem d hqU
  have hdq1 : 1≤d q := cube_root_separation (R q) (hroot q hqU) hRne
  have hhalf : (1/2:ℝ)∈d '' U :=
    hconn.ordConnected.out hd0 hdq ⟨by norm_num,by linarith⟩
  obtain ⟨z,hz,hzhalf⟩ := hhalf
  have hne : R z≠1 := by intro he; simp [d,he] at hzhalf
  have hh := cube_root_separation (R z) (hroot z hz) hne
  change 1≤d z at hh
  linarith

end Goldberg1bSeries

#print axioms Goldberg1bSeries.euler_ratio
#print axioms Goldberg1bSeries.delta_euler
#print axioms Goldberg1bSeries.Bseries_cube
#print axioms Goldberg1bSeries.Bseries_continuousOn
#print axioms Goldberg1bSeries.Bseries_eq_concrete
