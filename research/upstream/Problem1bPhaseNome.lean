import Problem1bPhaseStrip

namespace NoWanderingDomains
open Complex Metric Set Filter
open scoped Topology

theorem goldberg_invQParam_re (q : ℂ) :
    (Function.Periodic.invQParam 2 q).re=q.arg/Real.pi := by
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : (2:ℂ)/(2*(Real.pi:ℂ)*Complex.I)= -Complex.I/(Real.pi:ℂ) := by
    field_simp [hp,Complex.I_ne_zero] <;> simp [Complex.I_sq]
  unfold Function.Periodic.invQParam
  change ((2:ℂ)/(2*(Real.pi:ℂ)*Complex.I)*Complex.log q).re=_
  rw [h,div_mul_eq_mul_div,Complex.div_ofReal_re]
  simp [Complex.mul_re,Complex.log_im]

/-- The strict non-pole growth bound in actual nome coordinates. -/
theorem goldberg_phase_q_bound (κ : ℝ) (hκ : 0 < κ) :
    ∃ t C : ℝ, 0 < t ∧ t < 1 ∧ 0 ≤ C ∧ ∀ q : ℂ,
      t < ‖q‖ → ‖q‖ < 1 → |q.arg| ≤ (1-κ)*Real.pi →
      (1-‖q‖)*Real.log ‖goldbergCyclicB q‖ ≤ Real.pi^2/4+(1-‖q‖)*C := by
  obtain ⟨Y,C,hY,hC,h⟩ := goldberg_phase_strip_bound κ hκ
  let t := Real.exp (-Real.pi*Y)
  have ht : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hY)
  refine ⟨t,C,ht,ht1,hC,?_⟩
  intro q hq hq1 harg
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (ht.trans hq).ne'
  let τ : UpperHalfPlane := ⟨Function.Periodic.invQParam 2 q,goldberg_invQParam_im_pos hq0 hq1⟩
  have hτ : (τ:ℂ)=Function.Periodic.invQParam 2 q := rfl
  have him : 0 < τ.im := τ.im_pos
  have hre : τ.re=q.arg/Real.pi := goldberg_invQParam_re q
  have hstrip : |τ.re|≤1-κ := by
    rw [hre,abs_div,abs_of_pos Real.pi_pos]
    exact (div_le_iff₀ Real.pi_pos).mpr harg
  have hlog : Real.log ‖q‖= -Real.pi*τ.im := by
    have hh := Function.Periodic.im_invQParam (h := 2) q
    change τ.im = _ at hh
    field_simp [Real.pi_ne_zero] at hh
    linarith
  have hy : τ.im < Y := by
    have hh := Real.log_lt_log ht hq
    change Real.log (Real.exp (-Real.pi*Y)) < _ at hh
    rw [Real.log_exp,hlog] at hh
    by_contra! hbad
    nlinarith only [hh,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hbad)]
  have he : goldbergCyclicB q=1-modularLambdaH (τ:ℂ) := by
    unfold goldbergCyclicB
    rw [hτ,goldberg_cusp_eq_lambda hq0]
  have hb := h τ hstrip hy
  rw [← he] at hb
  have hδ : 0 < 1-‖q‖ := sub_pos.mpr hq1
  have hδ' : 1-‖q‖≤Real.pi*τ.im := by
    have hh := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hq0)
    rw [hlog] at hh
    linarith
  have hc : (1-‖q‖)*(Real.pi/(4*τ.im))≤Real.pi^2/4 := by
    have hh := mul_le_mul_of_nonneg_right hδ' (show 0≤Real.pi/(4*τ.im) by positivity)
    have heq : Real.pi*τ.im*(Real.pi/(4*τ.im))=Real.pi^2/4 := by
      field_simp [him.ne'] <;> ring
    rwa [heq] at hh
  have hh := mul_le_mul_of_nonneg_left hb hδ.le
  linarith only [hh,hc]

/-- Along any approach to a different unit-circle point the coefficient
    cannot exceed π²/4, in an eventual epsilon formulation. -/
theorem goldberg_nonpole_eventual {q : ℕ → ℂ} {ζ : ℂ}
    (hζ : ‖ζ‖=1) (hne : ζ ≠ -1)
    (hlim : Tendsto q atTop (𝓝 ζ)) (hq : ∀ᶠ n in atTop, ‖q n‖ < 1)
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ n in atTop,
      (1-‖q n‖)*Real.log ‖goldbergCyclicB (q n)‖ ≤ Real.pi^2/4+e := by
  have hslit : ζ∈Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra! hbad
    have hreal : ζ=(ζ.re:ℂ) := by apply Complex.ext <;> simp [hbad.2]
    have hn : |ζ.re|=1 := by
      calc
        |ζ.re| = ‖(ζ.re:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]
        _ = ‖ζ‖ := congrArg norm hreal.symm
        _ = 1 := hζ
    rw [abs_of_nonpos hbad.1] at hn
    apply hne
    calc
      ζ = (ζ.re:ℂ) := hreal
      _ = -1 := by rw [show ζ.re= -1 by linarith]; norm_num
  have harglt : |ζ.arg| < Real.pi := by
    apply abs_lt.mpr
    refine ⟨(Complex.arg_mem_Ioc ζ).1,?_⟩
    exact (Complex.arg_lt_pi_iff).mpr ((Complex.mem_slitPlane_iff.mp hslit).imp le_of_lt id)
  let κ := (Real.pi-|ζ.arg|)/(2*Real.pi)
  have hκ : 0 < κ := div_pos (sub_pos.mpr harglt) (by positivity)
  have hgap : |ζ.arg| < (1-κ)*Real.pi := by
    have heq : κ*(2*Real.pi)=Real.pi-|ζ.arg| := by
      dsimp [κ]; field_simp [Real.pi_ne_zero]
    nlinarith only [heq,harglt]
  obtain ⟨t,C,ht,ht1,hC,hb⟩ := goldberg_phase_q_bound κ hκ
  have hnorm := hlim.norm
  rw [hζ] at hnorm
  have ht' := (tendsto_order.mp hnorm).1 t ht1
  have ha := ((Complex.continuousAt_arg hslit).tendsto.comp hlim).abs
  have hag := (tendsto_order.mp ha).2 _ hgap
  have hCzero : Tendsto (fun n => (1-‖q n‖)*C) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub hnorm).mul (tendsto_const_nhds (x:=C))
  have herr := (tendsto_order.mp hCzero).2 e he
  filter_upwards [hq,ht',hag,herr] with n hn htn han hen
  exact (hb (q n) htn hn han.le).trans (by linarith)

end NoWanderingDomains

#print axioms NoWanderingDomains.goldberg_invQParam_re
#print axioms NoWanderingDomains.goldberg_phase_q_bound
#print axioms NoWanderingDomains.goldberg_nonpole_eventual
