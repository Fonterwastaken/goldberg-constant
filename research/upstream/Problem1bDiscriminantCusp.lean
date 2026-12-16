import Problem1bDiscriminantOrbit

namespace NoWanderingDomains
open Complex Set Metric Filter UpperHalfPlane ModularForm
open scoped MatrixGroups Modular Topology
set_option maxHeartbeats 1500000

theorem goldberg_im_tendsto : Tendsto (fun τ : UpperHalfPlane => τ.im) atImInfty atTop := by
  rw [Filter.tendsto_atTop]
  intro A
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨{τ : UpperHalfPlane | A≤τ.im},?_,fun _ h => h⟩
  rw [atImInfty_mem]
  exact ⟨A,fun _ h => h⟩

theorem goldberg_cusp_eventually (Y : ℝ) : ∀ᶠ τ : UpperHalfPlane in atImInfty, Y≤τ.im :=
  Filter.tendsto_atTop.mp goldberg_im_tendsto Y

noncomputable def theta2Norm (z : ℂ) : ℂ :=
  theta2 z/(2*Complex.exp (Real.pi*Complex.I*z/4))

theorem theta2Norm_bound (z : ℂ) (hz : 1≤z.im) :
    ‖theta2Norm z-1‖≤4*Real.exp (-2*Real.pi*z.im) := by
  let a := Complex.exp (Real.pi*Complex.I*z/4)
  have han : a≠0 := Complex.exp_ne_zero _
  have hn : (2:ℂ)*a≠0 := mul_ne_zero (by norm_num) han
  have he : theta2Norm z-1=(theta2 z-2*a)/(2*a) := by
    unfold theta2Norm
    change theta2 z/(2*a)-1=_
    field_simp [hn] <;> ring
  have hnorm : ‖a‖=Real.exp (-(Real.pi*z.im/4)) := by
    dsimp [a]
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.normSq_apply] <;> ring
  rw [he,norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,hnorm]
  apply (div_le_iff₀ (mul_pos (by norm_num) (Real.exp_pos _))).mpr
  have h := theta2_norm_sub_lead_le_of_im_ge_one hz
  change ‖theta2 z-2*a‖≤_ at h
  have heq : 4*Real.exp (-2*Real.pi*z.im)*(2*Real.exp (-(Real.pi*z.im/4)))=
      8*Real.exp (-(9*Real.pi*z.im/4)) := by
    rw [show (4:ℝ)*Real.exp (-2*Real.pi*z.im)*(2*Real.exp (-(Real.pi*z.im/4)))=
      8*(Real.exp (-2*Real.pi*z.im)*Real.exp (-(Real.pi*z.im/4))) by ring,← Real.exp_add]
    congr 2
    ring
  rwa [heq]

theorem goldberg_exp_decay (c : ℝ) (hc : 0<c) :
    Tendsto (fun τ : UpperHalfPlane => Real.exp (-c*τ.im)) atImInfty (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (goldberg_im_tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))

theorem theta2Norm_tendsto :
    Tendsto (fun τ : UpperHalfPlane => theta2Norm (τ:ℂ)) atImInfty (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
  have h := (goldberg_exp_decay (2*Real.pi) (by positivity)).const_mul 4
  simp only [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ h
  filter_upwards [goldberg_cusp_eventually 1] with τ hτ
  exact theta2Norm_bound _ hτ

theorem theta3_tendsto :
    Tendsto (fun τ : UpperHalfPlane => theta3 (τ:ℂ)) atImInfty (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
  have h := (goldberg_exp_decay Real.pi Real.pi_pos).const_mul 4
  simp only [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ h
  filter_upwards [goldberg_cusp_eventually 1] with τ hτ
  exact theta3_sub_one_norm_le_exp_of_im_ge_one hτ

theorem theta4_tendsto :
    Tendsto (fun τ : UpperHalfPlane => theta4 (τ:ℂ)) atImInfty (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
  have h := (goldberg_exp_decay Real.pi Real.pi_pos).const_mul 4
  simp only [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ h
  filter_upwards [goldberg_cusp_eventually 1] with τ hτ
  have hh := theta3_sub_one_norm_le_exp_of_im_ge_one (τ:=(τ:ℂ)+1) (by simpa using hτ)
  simpa [theta3_add_one] using hh

noncomputable def halfτ (τ : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(τ:ℂ)/2,by rw [show ((τ:ℂ)/2)= (τ:ℂ)/(2:ℝ) by norm_num,Complex.div_ofReal_im]; positivity⟩
noncomputable def shiftHalfτ (τ : UpperHalfPlane) : UpperHalfPlane :=
  ⟨((τ:ℂ)+1)/2,by
    rw [show (((τ:ℂ)+1)/2)=((τ:ℂ)+1)/(2:ℝ) by norm_num,Complex.div_ofReal_im]
    simp; positivity⟩
noncomputable def twiceτ (τ : UpperHalfPlane) : UpperHalfPlane :=
  ⟨2*(τ:ℂ),by simp [Complex.mul_im]; positivity⟩

theorem halfτ_im (τ : UpperHalfPlane) : (halfτ τ).im=τ.im/2 := by
  change ((τ:ℂ)/2).im=_
  rw [show ((τ:ℂ)/2)= (τ:ℂ)/(2:ℝ) by norm_num,Complex.div_ofReal_im]
theorem shiftHalfτ_im (τ : UpperHalfPlane) : (shiftHalfτ τ).im=τ.im/2 := by
  change (((τ:ℂ)+1)/2).im=_
  rw [show (((τ:ℂ)+1)/2)=((τ:ℂ)+1)/(2:ℝ) by norm_num,Complex.div_ofReal_im]
  simp
theorem twiceτ_im (τ : UpperHalfPlane) : (twiceτ τ).im=2*τ.im := by
  change (2*(τ:ℂ)).im=_
  simp [Complex.mul_im]

theorem cusp_map_of_im (F : UpperHalfPlane → UpperHalfPlane) (a : ℝ) (ha : 0<a)
    (h : ∀ τ, (F τ).im=a*τ.im) : Tendsto F atImInfty atImInfty := by
  rw [Filter.tendsto_def]
  intro s hs
  rw [atImInfty_mem] at hs ⊢
  obtain ⟨Y,hY⟩ := hs
  refine ⟨Y/a,fun τ hτ => hY _ ?_⟩
  rw [h]
  have hh := (div_le_iff₀ ha).mp hτ
  simpa [mul_comm] using hh

theorem halfτ_tendsto : Tendsto halfτ atImInfty atImInfty :=
  cusp_map_of_im halfτ (1/2) (by norm_num) (fun τ => by rw [halfτ_im]; ring)
theorem shiftHalfτ_tendsto : Tendsto shiftHalfτ atImInfty atImInfty :=
  cusp_map_of_im shiftHalfτ (1/2) (by norm_num) (fun τ => by rw [shiftHalfτ_im]; ring)
theorem twiceτ_tendsto : Tendsto twiceτ atImInfty atImInfty :=
  cusp_map_of_im twiceτ 2 (by norm_num) twiceτ_im

theorem delta_normalized_tendsto :
    Tendsto (fun τ : UpperHalfPlane => ModularForm.discriminant τ/
      Function.Periodic.qParam 1 (τ:ℂ)) atImInfty (𝓝 1) := by
  apply ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.congr
  intro τ
  rw [ModularForm.discriminant_eq_q_prod]
  exact (mul_div_cancel_left₀ _ (Function.Periodic.qParam_ne_zero (h:=1))).symm

theorem delta_nome_half (τ : UpperHalfPlane) :
    Function.Periodic.qParam 1 (halfτ τ:ℂ)=Function.Periodic.qParam 2 (τ:ℂ) := by
  unfold halfτ Function.Periodic.qParam
  congr 1
  push_cast
  ring
theorem delta_nome_shift (τ : UpperHalfPlane) :
    Function.Periodic.qParam 1 (shiftHalfτ τ:ℂ)= -Function.Periodic.qParam 2 (τ:ℂ) := by
  unfold shiftHalfτ Function.Periodic.qParam
  rw [show (2:ℂ)*Real.pi*Complex.I*((τ:ℂ)+1)/2/1=
    (2:ℂ)*Real.pi*Complex.I*(τ:ℂ)/2+Real.pi*Complex.I by ring,
    Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
theorem delta_nome_twice (τ : UpperHalfPlane) :
    Function.Periodic.qParam 1 (twiceτ τ:ℂ)=Function.Periodic.qParam 2 (τ:ℂ)^4 := by
  unfold twiceτ Function.Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem theta_root_pow4 (τ : UpperHalfPlane) :
    Complex.exp (Real.pi*Complex.I*(τ:ℂ)/4)^4=Function.Periodic.qParam 2 (τ:ℂ) := by
  rw [← Complex.exp_nat_mul]
  unfold Function.Periodic.qParam
  congr 1
  push_cast
  ring

theorem normalized_theta_monomials (τ : UpperHalfPlane) :
    thetaA (τ:ℂ)/Function.Periodic.qParam 2 (τ:ℂ)=
      theta2Norm (τ:ℂ)^4*theta3 (τ:ℂ)^4*theta4 (τ:ℂ)^16 ∧
    thetaB (τ:ℂ)/Function.Periodic.qParam 2 (τ:ℂ)=
      theta2Norm (τ:ℂ)^4*theta4 (τ:ℂ)^4*theta3 (τ:ℂ)^16 ∧
    thetaC (τ:ℂ)/(2^12*Function.Periodic.qParam 2 (τ:ℂ)^4)=
      theta2Norm (τ:ℂ)^16*theta3 (τ:ℂ)^4*theta4 (τ:ℂ)^4 := by
  let a := Complex.exp (Real.pi*Complex.I*(τ:ℂ)/4)
  have ha : a≠0 := Complex.exp_ne_zero _
  have he : a^4=Function.Periodic.qParam 2 (τ:ℂ) := theta_root_pow4 τ
  rw [← he]
  unfold thetaA thetaB thetaC theta2Norm
  change _ ∧ _ ∧ _
  constructor
  · field_simp [ha] <;> ring
  constructor <;> field_simp [ha] <;> ring

/-- Uniform cusp limits for the three actual ratios. -/
theorem deltaRatio_tendsto (i : Fin 3) :
    Tendsto (fun τ : UpperHalfPlane => deltaRatio i (τ:ℂ)) atImInfty (𝓝 1) := by
  have hA := delta_normalized_tendsto.comp halfτ_tendsto
  have hB := delta_normalized_tendsto.comp shiftHalfτ_tendsto
  have hC := delta_normalized_tendsto.comp twiceτ_tendsto
  have hta := ((theta2Norm_tendsto.pow 4).mul (theta3_tendsto.pow 4)).mul (theta4_tendsto.pow 16)
  have htb := ((theta2Norm_tendsto.pow 4).mul (theta4_tendsto.pow 4)).mul (theta3_tendsto.pow 16)
  have htc := ((theta2Norm_tendsto.pow 16).mul (theta3_tendsto.pow 4)).mul (theta4_tendsto.pow 4)
  simp only [one_pow,mul_one] at hta htb htc
  have hn (τ : UpperHalfPlane) : Function.Periodic.qParam 2 (τ:ℂ)≠0 :=
    Function.Periodic.qParam_ne_zero (h:=2)
  fin_cases i
  · apply (hA.div hta one_ne_zero).congr
    intro τ
    have h := (normalized_theta_monomials τ).1
    change ModularForm.discriminant (halfτ τ)/Function.Periodic.qParam 1 (halfτ τ:ℂ)/
      (theta2Norm (τ:ℂ)^4*theta3 (τ:ℂ)^4*theta4 (τ:ℂ)^16)=_
    rw [delta_nome_half,← h,← deltaComplex_eq]
    change deltaA (τ:ℂ)/Function.Periodic.qParam 2 (τ:ℂ)/
      (thetaA (τ:ℂ)/Function.Periodic.qParam 2 (τ:ℂ))=_
    simp [deltaRatio,div_div_div_cancel_right₀ _ _ (hn τ)]
  · apply (hB.div htb one_ne_zero).congr
    intro τ
    have h := (normalized_theta_monomials τ).2.1
    change ModularForm.discriminant (shiftHalfτ τ)/Function.Periodic.qParam 1 (shiftHalfτ τ:ℂ)/
      (theta2Norm (τ:ℂ)^4*theta4 (τ:ℂ)^4*theta3 (τ:ℂ)^16)=_
    rw [delta_nome_shift,← h,← deltaComplex_eq]
    change deltaComplex (((τ:ℂ)+1)/2)/(-Function.Periodic.qParam 2 (τ:ℂ))/
      (thetaB (τ:ℂ)/Function.Periodic.qParam 2 (τ:ℂ))=_
    unfold deltaRatio deltaB
    norm_num
    field_simp [hn τ,(theta_monomials_ne _ τ.im_pos).2.1] <;> ring
  · apply (hC.div htc one_ne_zero).congr
    intro τ
    have h := (normalized_theta_monomials τ).2.2
    change ModularForm.discriminant (twiceτ τ)/Function.Periodic.qParam 1 (twiceτ τ:ℂ)/
      (theta2Norm (τ:ℂ)^16*theta3 (τ:ℂ)^4*theta4 (τ:ℂ)^4)=_
    rw [delta_nome_twice,← h,← deltaComplex_eq]
    unfold deltaRatio deltaC
    norm_num
    field_simp [hn τ,(theta_monomials_ne _ τ.im_pos).2.2] <;> ring

theorem ratioHeight_tail :
    ∀ e : ℝ, 0<e → ∃ Y : ℝ, ∀ τ : UpperHalfPlane, Y<τ.im → ratioHeight τ<e := by
  intro e he
  have h (i : Fin 3) : Tendsto (fun τ : UpperHalfPlane => ‖deltaRatio i (τ:ℂ)-1‖) atImInfty (𝓝 0) := by
    simpa using ((deltaRatio_tendsto i).sub (tendsto_const_nhds (x:=(1:ℂ)))).norm
  have hh : ∀ᶠ τ in atImInfty, ratioHeight τ<e := by
    filter_upwards [(tendsto_order.mp (h 0)).2 e he,(tendsto_order.mp (h 1)).2 e he,
      (tendsto_order.mp (h 2)).2 e he] with τ ha hb hc
    exact max_lt (max_lt ha hb) hc
  change {τ : UpperHalfPlane | ratioHeight τ<e}∈atImInfty at hh
  rw [atImInfty_mem] at hh
  obtain ⟨Y,hY⟩ := hh
  exact ⟨Y,fun τ hτ => hY τ hτ.le⟩

theorem discriminant_theta_identity (z : ℂ) (hz : 0<z.im) :
    deltaA z=thetaA z ∧ deltaB z=thetaB z ∧ deltaC z=thetaC z :=
  discriminant_theta_identity_of_tail ratioHeight_tail z hz

end NoWanderingDomains

#print axioms NoWanderingDomains.theta2Norm_tendsto
#print axioms NoWanderingDomains.delta_normalized_tendsto
#print axioms NoWanderingDomains.deltaRatio_tendsto
#print axioms NoWanderingDomains.ratioHeight_tail
#print axioms NoWanderingDomains.discriminant_theta_identity
