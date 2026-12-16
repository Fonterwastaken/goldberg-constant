import Problem1bDiscriminantTransforms

namespace NoWanderingDomains
open Complex Set Metric Filter UpperHalfPlane ModularForm
open scoped MatrixGroups Modular Topology
set_option maxHeartbeats 1500000

noncomputable def deltaRatio (i : Fin 3) (z : ℂ) : ℂ :=
  if i=0 then deltaA z/thetaA z else if i=1 then deltaB z/thetaB z else deltaC z/thetaC z

theorem deltaRatio_hol (i : Fin 3) :
    DifferentiableOn ℂ (deltaRatio i) {z : ℂ | 0<z.im} := by
  intro z hz
  change 0 < z.im at hz
  have hh : 0<(z/2).im := by
    rw [show (z/2:ℂ)=z/(2:ℝ) by norm_num,Complex.div_ofReal_im]; positivity
  have hu : 0<((z+1)/2).im := by
    rw [show ((z+1)/2:ℂ)=(z+1)/(2:ℝ) by norm_num,Complex.div_ofReal_im]
    simp; positivity
  have ht : 0<(2*z).im := by simp [Complex.mul_im]; positivity
  have h2 := theta2_differentiableAt hz
  have h3 := theta3_differentiableAt hz
  have h4 := theta4_differentiableAt hz
  have hne := theta_monomials_ne z hz
  have ha : DifferentiableAt ℂ deltaA z :=
    (deltaComplex_hol _ hh).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w/2) z)
  have hb : DifferentiableAt ℂ deltaB z :=
    ((deltaComplex_hol _ hu).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (w+1)/2) z)).neg
  have hc : DifferentiableAt ℂ deltaC z :=
    ((deltaComplex_hol _ ht).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => 2*w) z)).const_mul _
  have hta : DifferentiableAt ℂ thetaA z := (((h2.pow 4).mul (h3.pow 4)).mul (h4.pow 16)).div_const _
  have htb : DifferentiableAt ℂ thetaB z := (((h2.pow 4).mul (h4.pow 4)).mul (h3.pow 16)).div_const _
  have htc : DifferentiableAt ℂ thetaC z := (((h2.pow 16).mul (h3.pow 4)).mul (h4.pow 4)).div_const _
  fin_cases i
  · have hd : DifferentiableAt ℂ (fun w : ℂ => deltaA w / thetaA w) z := ha.div hta hne.1
    have he : deltaRatio 0 = (fun w : ℂ => deltaA w / thetaA w) := by funext w; simp [deltaRatio]
    rw [he]
    exact hd.differentiableWithinAt
  · have hd : DifferentiableAt ℂ (fun w : ℂ => deltaB w / thetaB w) z := hb.div htb hne.2.1
    have he : deltaRatio 1 = (fun w : ℂ => deltaB w / thetaB w) := by funext w; simp [deltaRatio]
    rw [he]
    exact hd.differentiableWithinAt
  · have hd : DifferentiableAt ℂ (fun w : ℂ => deltaC w / thetaC w) z := hc.div htc hne.2.2
    have he : deltaRatio 2 = (fun w : ℂ => deltaC w / thetaC w) := by funext w; simp [deltaRatio]
    rw [he]
    exact hd.differentiableWithinAt

theorem deltaRatio_T (z : ℂ) (hz : 0<z.im) :
    deltaRatio 0 (z+1)=deltaRatio 1 z ∧ deltaRatio 1 (z+1)=deltaRatio 0 z ∧
      deltaRatio 2 (z+1)=deltaRatio 2 z := by
  obtain ⟨ha,hb,hc⟩ := delta_monomials_T z hz
  obtain ⟨hta,htb,htc⟩ := theta_monomials_T z
  simp [deltaRatio,ha,hb,hc,hta,htb,htc]

theorem deltaRatio_S (z : ℂ) (hz : 0<z.im) :
    deltaRatio 0 (-1/z)=deltaRatio 2 z ∧ deltaRatio 1 (-1/z)=deltaRatio 1 z ∧
      deltaRatio 2 (-1/z)=deltaRatio 0 z := by
  obtain ⟨ha,hb,hc⟩ := delta_monomials_S z hz
  obtain ⟨hta,htb,htc⟩ := theta_monomials_S z hz
  have hn : z^12≠0 := pow_ne_zero _ (fun h => by simp [h] at hz)
  simp [deltaRatio,ha,hb,hc,hta,htb,htc,mul_div_mul_left _ _ hn]

noncomputable def ratioHeight (τ : UpperHalfPlane) : ℝ :=
  max (max ‖deltaRatio 0 (τ:ℂ)-1‖ ‖deltaRatio 1 (τ:ℂ)-1‖) ‖deltaRatio 2 (τ:ℂ)-1‖

theorem ratioHeight_invariant (γ : SL(2,ℤ)) (τ : UpperHalfPlane) :
    ratioHeight (γ • τ)=ratioHeight τ := by
  have hm : γ ∈ Subgroup.closure ({ModularGroup.S,ModularGroup.T} : Set (SL(2,ℤ))) := by
    simp [SpecialLinearGroup.SL2Z_generators]
  have hi : ∀ τ : UpperHalfPlane, ratioHeight (γ • τ)=ratioHeight τ := by
    induction hm using Subgroup.closure_induction with
    | one => intro z; rw [one_smul]
    | mem g hg =>
      intro z
      simp only [mem_insert_iff,mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · have h : ((ModularGroup.S • z : UpperHalfPlane):ℂ)= -1/(z:ℂ) := by
          rw [sl2z_smul_coe]; simp [ModularGroup.coe_S]
        obtain ⟨ha,hb,hc⟩ := deltaRatio_S _ z.im_pos
        unfold ratioHeight
        rw [h,ha,hb,hc]
        ac_rfl
      · have h : ((ModularGroup.T • z : UpperHalfPlane):ℂ)= (z:ℂ)+1 := by
          rw [sl2z_smul_coe]; simp [ModularGroup.coe_T]
        obtain ⟨ha,hb,hc⟩ := deltaRatio_T _ z.im_pos
        unfold ratioHeight
        rw [h,ha,hb,hc]
        ac_rfl
    | mul g h _ _ ig ih =>
      intro z; rw [mul_smul,ig,ih]
    | inv g _ ig =>
      intro z
      have hh := ig (g⁻¹ • z)
      rw [← mul_smul,mul_inv_cancel,one_smul] at hh
      exact hh.symm
  exact hi τ

/-- Only the independently stated uniform cusp normalization remains
    to obtain the exact discriminant quotient identity. -/
theorem discriminant_theta_identity_of_tail
    (hTail : ∀ e : ℝ, 0<e → ∃ Y : ℝ, ∀ τ : UpperHalfPlane, Y<τ.im → ratioHeight τ<e) :
    ∀ z : ℂ, 0<z.im → deltaA z=thetaA z ∧ deltaB z=thetaB z ∧ deltaC z=thetaC z := by
  have h := finite_modular_orbit_unique deltaRatio deltaRatio_hol ratioHeight_invariant hTail
  intro z hz
  have hn := theta_monomials_ne z hz
  have ha := h 0 z hz
  have hb := h 1 z hz
  have hc := h 2 z hz
  have ha' : deltaA z/thetaA z=1 := by simpa [deltaRatio] using ha
  have hb' : deltaB z/thetaB z=1 := by simpa [deltaRatio] using hb
  have hc' : deltaC z/thetaC z=1 := by simpa [deltaRatio] using hc
  exact ⟨(div_eq_one_iff_eq hn.1).mp ha',(div_eq_one_iff_eq hn.2.1).mp hb',
    (div_eq_one_iff_eq hn.2.2).mp hc'⟩

end NoWanderingDomains

#print axioms NoWanderingDomains.deltaRatio_hol
#print axioms NoWanderingDomains.deltaRatio_T
#print axioms NoWanderingDomains.deltaRatio_S
#print axioms NoWanderingDomains.ratioHeight_invariant
#print axioms NoWanderingDomains.discriminant_theta_identity_of_tail
