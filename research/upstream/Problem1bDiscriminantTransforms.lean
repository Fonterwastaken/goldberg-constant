import Problem1bDiscriminantCore

namespace NoWanderingDomains
open Complex Set Metric Filter UpperHalfPlane ModularForm
open scoped MatrixGroups Modular Topology
set_option maxHeartbeats 1500000

noncomputable def deltaComplex (z : ℂ) : ℂ := (ModularForm.eta z)^24

theorem deltaComplex_eq (z : UpperHalfPlane) :
    deltaComplex (z:ℂ)=ModularForm.discriminant z := rfl

theorem deltaComplex_ne (z : ℂ) (hz : 0<z.im) : deltaComplex z≠0 :=
  ModularForm.discriminant_ne_zero ⟨z,hz⟩

theorem deltaComplex_hol (z : ℂ) (hz : 0<z.im) :
    DifferentiableAt ℂ deltaComplex z :=
  (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 24

theorem deltaComplex_T (z : ℂ) (hz : 0<z.im) :
    deltaComplex (z+1)=deltaComplex z := by
  let τ : UpperHalfPlane := ⟨z,hz⟩
  have hh := congrFun ModularForm.discriminant_T_invariant τ
  rw [ModularForm.SL_slash_apply,ModularGroup.denom_apply] at hh
  simp [ModularGroup.coe_T] at hh
  have h : ((ModularGroup.T • τ : UpperHalfPlane):ℂ)=z+1 := by
    rw [sl2z_smul_coe]
    simp [ModularGroup.coe_T,τ]
  rw [← deltaComplex_eq,← deltaComplex_eq] at hh
  change deltaComplex ((ModularGroup.T • τ : UpperHalfPlane):ℂ) = deltaComplex z at hh
  rwa [h] at hh

theorem deltaComplex_S (z : ℂ) (hz : 0<z.im) :
    deltaComplex (-1/z)=z^12*deltaComplex z := by
  let τ : UpperHalfPlane := ⟨z,hz⟩
  have hh := congrFun ModularForm.discriminant_S_invariant τ
  rw [ModularForm.SL_slash_apply,ModularGroup.denom_S] at hh
  have h : ((ModularGroup.S • τ : UpperHalfPlane):ℂ)= -1/z := by
    rw [sl2z_smul_coe]
    simp [ModularGroup.coe_S,τ]
  rw [← deltaComplex_eq,← deltaComplex_eq,h] at hh
  change deltaComplex (-1/z)*z^(-(12:ℤ))=deltaComplex z at hh
  have hn : z≠0 := τ.ne_zero
  change deltaComplex (-1/z)*(z^12)⁻¹=deltaComplex z at hh
  calc
    deltaComplex (-1/z) = (deltaComplex (-1/z)*(z^12)⁻¹)*z^12 := by
      rw [mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hn),mul_one]
    _ = _ := by rw [hh]; ring

theorem upper_neg_inv (z : ℂ) (hz : 0<z.im) : 0<(-1/z).im := by
  let τ : UpperHalfPlane := ⟨z,hz⟩
  have h : ((ModularGroup.S • τ : UpperHalfPlane):ℂ)= -1/z := by
    rw [sl2z_smul_coe]
    simp [ModularGroup.coe_S,τ]
  rw [← h]
  exact (ModularGroup.S • τ).im_pos

theorem deltaComplex_sub_one (z : ℂ) (hz : 0<z.im) :
    deltaComplex (z-1)=deltaComplex z := by
  have hh := deltaComplex_T (z-1) (by simpa using hz)
  rw [sub_add_cancel] at hh
  exact hh.symm

theorem deltaComplex_sub_two (z : ℂ) (hz : 0<z.im) :
    deltaComplex (z-2)=deltaComplex z := by
  rw [show z-2=z-1-1 by ring,deltaComplex_sub_one _ (by simpa using hz),
    deltaComplex_sub_one _ hz]

/-- The non-generator translate needed by the middle discriminant.
    Derive it by S,T^{-2},S rather than introducing a new matrix API. -/
theorem deltaComplex_middle (u : ℂ) (hu : 0<u.im) :
    deltaComplex ((u-1)/(2*u-1))=(2*u-1)^12*deltaComplex u := by
  let v := u-1
  have hv : 0<v.im := by simpa [v] using hu
  have hvn : v≠0 := fun h => by simp [h] at hv
  have hS := upper_neg_inv v hv
  let w := -1/v-2
  have hw : 0<w.im := by simpa [w] using hS
  have hwn : w≠0 := fun h => by simp [h] at hw
  have hwv : w*v= -(2*u-1) := by
    dsimp [w,v] at *
    field_simp [hvn] <;> ring
  have hden : 2*u-1≠0 := by
    intro he
    have hh := congrArg Complex.im he
    simp [Complex.mul_im] at hh
    linarith
  have he : -1/w=(u-1)/(2*u-1) := by
    apply (eq_div_iff hden).mpr
    apply mul_right_cancel₀ hwn
    rw [show (-1/w)*(2*u-1)*w=(-1/w*w)*(2*u-1) by ring,
      div_mul_cancel₀ _ hwn]
    change (-1)*(2*u-1)=v*w
    rw [mul_comm v w,hwv]
    ring
  rw [← he,deltaComplex_S w hw]
  change w^12*deltaComplex (-1/v-2)=_
  rw [deltaComplex_sub_two _ hS,deltaComplex_S v hv]
  change w^12*(v^12*deltaComplex (u-1))=_
  rw [deltaComplex_sub_one _ hu,← mul_assoc,← mul_pow,hwv]
  rw [Even.neg_pow (by decide : Even (12:ℕ))]

noncomputable def deltaA (z : ℂ) : ℂ := deltaComplex (z/2)
noncomputable def deltaB (z : ℂ) : ℂ := -deltaComplex ((z+1)/2)
noncomputable def deltaC (z : ℂ) : ℂ := 2^12*deltaComplex (2*z)

theorem delta_monomials_T (z : ℂ) (hz : 0<z.im) :
    deltaA (z+1) = -deltaB z ∧ deltaB (z+1)= -deltaA z ∧ deltaC (z+1)=deltaC z := by
  have hhalf : 0<(z/2).im := by rw [show (z/2:ℂ)=z/(2:ℝ) by norm_num,Complex.div_ofReal_im]; positivity
  have htwice : 0<(2*z).im := by simp [Complex.mul_im]; positivity
  constructor
  · simp [deltaA,deltaB]
  constructor
  · unfold deltaB deltaA
    rw [show (z+1+1)/2=z/2+1 by ring,deltaComplex_T _ hhalf]
  · unfold deltaC
    rw [show 2*(z+1)=2*z+1+1 by ring,deltaComplex_T _ (by simpa using htwice),deltaComplex_T _ htwice]

theorem delta_monomials_S (z : ℂ) (hz : 0<z.im) :
    deltaA (-1/z)=z^12*deltaC z ∧ deltaB (-1/z)=z^12*deltaB z ∧ deltaC (-1/z)=z^12*deltaA z := by
  have hn : z≠0 := fun h => by simp [h] at hz
  have hhalf : 0<(z/2).im := by rw [show (z/2:ℂ)=z/(2:ℝ) by norm_num,Complex.div_ofReal_im]; positivity
  have htwice : 0<(2*z).im := by simp [Complex.mul_im]; positivity
  have hu : 0<((z+1)/2).im := by
    rw [show ((z+1)/2:ℂ)=(z+1)/(2:ℝ) by norm_num,Complex.div_ofReal_im]
    simp; positivity
  constructor
  · unfold deltaA deltaC
    rw [show -1/z/2= -1/(2*z) by field_simp [hn] <;> ring,deltaComplex_S _ htwice,mul_pow]
    ring
  constructor
  · unfold deltaB
    have he : (-1/z+1)/2=(((z+1)/2)-1)/(2*((z+1)/2)-1) := by
      field_simp [hn] <;> ring
    rw [he,deltaComplex_middle _ hu]
    rw [show 2*((z+1)/2)-1=z by ring]
    ring
  · unfold deltaC deltaA
    rw [show 2*(-1/z)= -1/(z/2) by field_simp [hn] <;> ring,deltaComplex_S _ hhalf,div_pow]
    ring

end NoWanderingDomains

#print axioms NoWanderingDomains.deltaComplex_T
#print axioms NoWanderingDomains.deltaComplex_S
#print axioms NoWanderingDomains.deltaComplex_middle
#print axioms NoWanderingDomains.delta_monomials_T
#print axioms NoWanderingDomains.delta_monomials_S
