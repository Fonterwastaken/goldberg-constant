import Problem1bModular
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/- Global radial growth via the permutation-invariant logarithmic height of
   lambda. This avoids formalizing Jacobi's infinite product. -/
namespace NoWanderingDomains
open Complex Metric Set Filter
open scoped MatrixGroups Modular Topology

noncomputable def lambdaHeight (u : ℂ) : ℝ :=
  max (max |Real.log ‖u‖| |Real.log ‖1-u‖|)
    |Real.log ‖u‖ - Real.log ‖1-u‖|

theorem lambdaHeight_ge (u : ℂ) : Real.log ‖1-u‖ ≤ lambdaHeight u := by
  exact (le_abs_self _).trans ((le_max_right _ _).trans (le_max_left _ _))

theorem lambdaHeight_S (u : ℂ) : lambdaHeight (1-u) = lambdaHeight u := by
  unfold lambdaHeight
  rw [show (1:ℂ)-(1-u)=u by ring, abs_sub_comm (Real.log ‖1-u‖)]
  rw [max_comm |Real.log ‖1-u‖| |Real.log ‖u‖|]

theorem lambdaHeight_T (u : ℂ) (h0 : u ≠ 0) (h1 : u ≠ 1) :
    lambdaHeight (u/(u-1)) = lambdaHeight u := by
  have hd : u-1 ≠ 0 := sub_ne_zero.mpr h1
  have hd' : 1-u ≠ 0 := sub_ne_zero.mpr h1.symm
  have hnorm : ‖u-1‖ = ‖1-u‖ := norm_sub_rev _ _
  have ha : Real.log ‖u/(u-1)‖ = Real.log ‖u‖ - Real.log ‖1-u‖ := by
    rw [norm_div,hnorm,Real.log_div (norm_ne_zero_iff.mpr h0) (norm_ne_zero_iff.mpr hd')]
  have hfrac : (1:ℂ)-u/(u-1) = -(u-1)⁻¹ := by field_simp [hd] <;> ring
  have hb : Real.log ‖1-u/(u-1)‖ = -Real.log ‖1-u‖ := by
    rw [hfrac,norm_neg,norm_inv,hnorm,Real.log_inv]
  unfold lambdaHeight
  rw [ha,hb,abs_neg,show Real.log ‖u‖ - Real.log ‖1-u‖ - -Real.log ‖1-u‖ =
    Real.log ‖u‖ by ring]
  ac_rfl

theorem goldberg_lambda_S_formula {τ : ℂ} (hτ : 0 < τ.im) :
    modularLambdaH (-1/τ) = 1-modularLambdaH τ := by
  rw [modularLambdaH_S_smul hτ]
  unfold modularLambdaH
  rw [div_pow]
  have h3 := theta3_ne_zero hτ
  have hj := jacobi_identity hτ
  field_simp [h3] <;> linear_combination hj

theorem goldberg_lambda_T_formula {τ : ℂ} (hτ : 0 < τ.im) :
    modularLambdaH (τ+1) = modularLambdaH τ/(modularLambdaH τ-1) := by
  rw [modularLambdaH_T_smul]
  have h3 := theta3_ne_zero hτ
  have h4 := theta4_ne_zero hτ
  have h1 := sub_ne_zero.mpr (modularLambdaH_ne_one hτ)
  have he : modularLambdaH τ-1 = -(theta4 τ^4/theta3 τ^4) := by
    unfold modularLambdaH
    field_simp [h3] <;> linear_combination (jacobi_identity hτ)
  rw [he]
  unfold modularLambdaH
  field_simp [h3,h4] <;> ring

noncomputable def upperHeight (τ : UpperHalfPlane) : ℝ :=
  lambdaHeight (modularLambdaH (τ : ℂ))

theorem upperHeight_invariant (γ : SL(2,ℤ)) (τ : UpperHalfPlane) :
    upperHeight (γ • τ) = upperHeight τ := by
  have hm : γ ∈ Subgroup.closure ({ModularGroup.S,ModularGroup.T} : Set (SL(2,ℤ))) := by
    simp [Matrix.SpecialLinearGroup.SL2Z_generators]
  have hi : ∀ τ : UpperHalfPlane, upperHeight (γ • τ) = upperHeight τ := by
    induction hm using Subgroup.closure_induction with
    | one => intro z; rw [one_smul]
    | mem g hg =>
      intro z
      simp only [mem_insert_iff,mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · unfold upperHeight
        have h : ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = -1/(z:ℂ) := by
          rw [sl2z_smul_coe]
          simp [ModularGroup.coe_S]
        rw [h,goldberg_lambda_S_formula z.im_pos,lambdaHeight_S]
      · unfold upperHeight
        have h : ((ModularGroup.T • z : UpperHalfPlane) : ℂ) = (z:ℂ)+1 := by
          rw [sl2z_smul_coe]
          simp [ModularGroup.coe_T]
        rw [h,goldberg_lambda_T_formula z.im_pos]
        exact lambdaHeight_T _ (modularLambdaH_ne_zero z.im_pos) (modularLambdaH_ne_one z.im_pos)
    | mul g h _ _ ig ih =>
      intro z
      rw [mul_smul,ig,ih]
    | inv g _ ig =>
      intro z
      have hh := ig (g⁻¹ • z)
      rw [← mul_smul,mul_inv_cancel,one_smul] at hh
      exact hh.symm
  exact hi τ

theorem upperHeight_continuous : Continuous upperHeight := by
  have hl : Continuous (fun τ : UpperHalfPlane => modularLambdaH (τ:ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro τ
    exact (modularLambdaH_differentiableAt_of_im_pos τ.im_pos).continuousAt.comp
      UpperHalfPlane.continuous_coe.continuousAt
  have h0 : ∀ τ : UpperHalfPlane, ‖modularLambdaH (τ:ℂ)‖ ≠ 0 :=
    fun τ => norm_ne_zero_iff.mpr (modularLambdaH_ne_zero τ.im_pos)
  have h1 : ∀ τ : UpperHalfPlane, ‖1-modularLambdaH (τ:ℂ)‖ ≠ 0 :=
    fun τ => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (modularLambdaH_ne_one τ.im_pos).symm)
  have ha : Continuous (fun τ : UpperHalfPlane => Real.log ‖modularLambdaH (τ:ℂ)‖) :=
    hl.norm.log h0
  have hb : Continuous (fun τ : UpperHalfPlane => Real.log ‖1-modularLambdaH (τ:ℂ)‖) :=
    (continuous_const.sub hl).norm.log h1
  exact (ha.abs.max hb.abs).max (ha.sub hb).abs

theorem upperHeight_cusp (τ : UpperHalfPlane) (hy : 1 ≤ τ.im)
    (hs : Real.exp (-Real.pi*τ.im) ≤ 1/512) :
    upperHeight τ ≤ Real.pi*τ.im + Real.log 2 := by
  let L := modularLambdaH (τ:ℂ)
  let t := Real.exp (-Real.pi*τ.im)
  have ht : 0 < t := Real.exp_pos _
  have ⟨hl,hu⟩ := goldberg_lambda_cusp_norm_bounds hy hs
  change 8*t ≤ ‖L‖ at hl
  change ‖L‖ ≤ 24*t at hu
  change t ≤ 1/512 at hs
  have hL : 0 < ‖L‖ := lt_of_lt_of_le (mul_pos (by norm_num) ht) hl
  have hLhalf : ‖L‖ ≤ 1/2 := by linarith
  have hA0 : Real.log ‖L‖ ≤ 0 := Real.log_nonpos hL.le (by linarith)
  have hAl := Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<8) ht) hl
  rw [Real.log_mul (by norm_num : (8:ℝ)≠0) ht.ne'] at hAl
  have htlog : Real.log t = -Real.pi*τ.im := Real.log_exp _
  rw [htlog] at hAl
  have hA : |Real.log ‖L‖| ≤ Real.pi*τ.im := by
    rw [abs_of_nonpos hA0]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤8)]
  have hBlo : 1/2 ≤ ‖1-L‖ := by
    have hh := norm_sub_norm_le (1:ℂ) L
    rw [norm_one] at hh
    linarith
  have hBhi : ‖1-L‖ ≤ 2 := by
    have hh := norm_sub_le (1:ℂ) L
    rw [norm_one] at hh
    linarith
  have hBl := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hBlo
  have hBu := Real.log_le_log (by linarith : 0<‖1-L‖) hBhi
  rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),Real.log_one,zero_sub] at hBl
  have hB : |Real.log ‖1-L‖| ≤ Real.log 2 := abs_le.mpr ⟨hBl,hBu⟩
  have hπ : 0 ≤ Real.pi*τ.im := mul_nonneg Real.pi_pos.le τ.im_pos.le
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  change max (max |Real.log ‖L‖| |Real.log ‖1-L‖|)
    |Real.log ‖L‖-Real.log ‖1-L‖| ≤ _
  apply max_le
  · exact max_le (by linarith) (by linarith)
  · exact (abs_sub _ _).trans (add_le_add hA hB)

/-- A sharp affine bound on the height on the ordinary SL2Z fundamental
    domain. The additive constant is existential, not a numerical estimate. -/
theorem upperHeight_fd_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ ModularGroup.fd,
      upperHeight τ ≤ Real.pi*τ.im+C := by
  let Y : ℝ := max 1 (Real.log 512/Real.pi)
  obtain ⟨D,hD⟩ := (ModularGroup.isCompact_truncatedFundamentalDomain Y).exists_bound_of_continuousOn
    upperHeight_continuous.continuousOn
  let C := max (max D 0) (Real.log 2)
  have hC : 0 ≤ C := (le_max_right D 0).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro τ hτ
  by_cases h : τ.im ≤ Y
  · have hh := hD τ ⟨hτ,h⟩
    have hDC : D ≤ C := (le_max_left D 0).trans (le_max_left _ _)
    linarith [le_abs_self (upperHeight τ),mul_nonneg Real.pi_pos.le τ.im_pos.le, show ‖upperHeight τ‖=|upperHeight τ| from Real.norm_eq_abs _]
  · have hY : Y ≤ τ.im := le_of_lt (lt_of_not_ge h)
    have hy : 1 ≤ τ.im := (le_max_left _ _).trans hY
    have hlog : Real.log 512 ≤ Real.pi*τ.im := by
      have hh' := (div_le_iff₀ Real.pi_pos).mp ((le_max_right (1:ℝ) _).trans hY)
      linarith
    have hs : Real.exp (-Real.pi*τ.im) ≤ 1/512 := by
      calc
        Real.exp (-Real.pi*τ.im) ≤ Real.exp (-Real.log 512) := Real.exp_le_exp.mpr (by linarith)
        _ = 1/512 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<512),one_div]
    exact (upperHeight_cusp τ hy hs).trans (by have hc : Real.log 2 ≤ C := le_max_right _ _; linarith)

/-- The exact coefficient 1 in the height distortion is elementary. -/
theorem goldberg_height_distortion (γ : SL(2,ℤ)) (τ : UpperHalfPlane) :
    (γ • τ).im ≤ max τ.im (1/τ.im) := by
  rw [ModularGroup.im_smul_eq_div_normSq,ModularGroup.denom_apply]
  by_cases h : γ 1 0 = 0
  · have hd : γ 1 1 ≠ 0 := fun h' => zero_ne_one <| by
      simpa only [Matrix.det_fin_two,h,h',mul_zero,sub_zero] using γ.det_coe
    have hd2 : (1:ℝ) ≤ γ 1 1 ^ 2 := mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hd)
    refine le_trans ?_ (le_max_left _ _)
    rw [show Complex.normSq ((γ 1 0)*(τ:ℂ)+(γ 1 1))=(γ 1 1)^2 by simp [h,sq]]
    simpa [field] using inv_le_one_of_one_le₀ hd2
  · refine le_trans ?_ (le_max_right _ _)
    rw [show 1/τ.im = τ.im/τ.im^2 by field_simp [τ.im_ne_zero]]
    gcongr
    rw [show Complex.normSq ((γ 1 0)*(τ:ℂ)+(γ 1 1)) =
      ((γ 1 0)*τ.re+(γ 1 1))^2+(γ 1 0)^2*τ.im^2 by simp [Complex.normSq_apply]; ring]
    have hc2 : (1:ℝ) ≤ γ 1 0 ^ 2 := mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs h)
    nlinarith [mul_nonneg (sub_nonneg.mpr hc2) (sq_nonneg τ.im)]

theorem goldberg_global_height :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : UpperHalfPlane,
      upperHeight τ ≤ Real.pi * max τ.im (1/τ.im)+C := by
  obtain ⟨C,hC,hfd⟩ := upperHeight_fd_bound
  refine ⟨C,hC,?_⟩
  intro τ
  obtain ⟨γ,hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  rw [← upperHeight_invariant γ τ]
  exact (hfd (γ • τ) hγ).trans
    (by linarith [mul_le_mul_of_nonneg_left (goldberg_height_distortion γ τ) Real.pi_pos.le])

/-- Global logarithmic growth of the concrete q-disk function B.
    The leading constant is exactly pi². -/
theorem goldberg_global_q_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ, ‖q‖ < 1 →
      Real.log ‖goldbergCyclicB q‖ ≤ Real.pi^2/(1-‖q‖)+C := by
  obtain ⟨C,hC,hH⟩ := goldberg_global_height
  let t₀ := Real.exp (-Real.pi/2)
  have ht₀ : 0 < t₀ := Real.exp_pos _
  have ht₁ : t₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hsub : closedBall (0 : ℂ) t₀ ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball ht₁
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : ℂ) t₀).exists_bound_of_continuousOn
    (goldberg_cyclicB_holomorphic.continuousOn.mono hsub)
  let C' := C+Real.log (max D 1)
  have hC' : 0 ≤ C' := add_nonneg hC (Real.log_nonneg (le_max_right _ _))
  refine ⟨C',hC',?_⟩
  intro q hq
  have hqδ : 0 < 1-‖q‖ := sub_pos.mpr hq
  have hB : 0 < ‖goldbergCyclicB q‖ := norm_pos_iff.mpr (goldberg_cyclicB_nonzero hq)
  by_cases ht : ‖q‖ ≤ t₀
  · have hm : q ∈ closedBall (0 : ℂ) t₀ := by rwa [mem_closedBall,dist_zero_right]
    have hb := Real.log_le_log hB ((hD q hm).trans (le_max_left D 1))
    have hπ : 0 ≤ Real.pi^2/(1-‖q‖) := by positivity
    dsimp [C']
    linarith
  · have hq0 : q ≠ 0 := by intro h; subst q; exact ht (by simpa using ht₀.le)
    let τ : UpperHalfPlane := ⟨Function.Periodic.invQParam 2 q,
      goldberg_invQParam_im_pos hq0 hq⟩
    have hτ : (τ:ℂ) = Function.Periodic.invQParam 2 q := rfl
    have him : 0 < τ.im := τ.im_pos
    have hqEq : ‖q‖ = Real.exp (-Real.pi*τ.im) := by
      have hh := Function.Periodic.norm_qParam (h := 2) (τ:ℂ)
      rw [hτ,Function.Periodic.qParam_right_inv (by norm_num : (2:ℝ)≠0) hq0] at hh
      rw [show τ.im = (Function.Periodic.invQParam 2 q).im from rfl]
      convert hh using 1 <;> ring
    have hy : τ.im < 1/2 := by
      have h := lt_of_not_ge ht
      rw [hqEq] at h
      change Real.exp (-Real.pi/2) < Real.exp (-Real.pi*τ.im) at h
      have hh := Real.exp_lt_exp.mp h
      by_contra! hn
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hn)]
    have hy' : τ.im ≤ 1/τ.im := by
      apply (le_div_iff₀ him).mpr
      nlinarith [mul_nonneg him.le (show 0 ≤ 1-τ.im by linarith)]
    have hlog : Real.log ‖q‖ = -Real.pi*τ.im := by rw [hqEq,Real.log_exp]
    have hδ : 1-‖q‖ ≤ Real.pi*τ.im := by
      have hh := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hq0)
      rw [hlog] at hh
      linarith
    have hconst : Real.pi*(1/τ.im) ≤ Real.pi^2/(1-‖q‖) := by
      apply (le_div_iff₀ hqδ).mpr
      have hh := mul_le_mul_of_nonneg_left hδ (div_nonneg Real.pi_pos.le him.le)
      have he : (Real.pi/τ.im)*(Real.pi*τ.im)=Real.pi^2 := by field_simp [him.ne'] <;> ring
      rw [he] at hh
      simpa [div_eq_mul_inv] using hh
    have he : goldbergCyclicB q = 1-modularLambdaH (τ:ℂ) := by
      unfold goldbergCyclicB
      rw [hτ,goldberg_cusp_eq_lambda hq0]
    have hheight := hH τ
    rw [max_eq_right hy'] at hheight
    have hle : Real.log ‖goldbergCyclicB q‖ ≤ upperHeight τ := by
      rw [he]
      exact lambdaHeight_ge _
    have hlogD : 0 ≤ Real.log (max D 1) := Real.log_nonneg (le_max_right _ _)
    dsimp [C']
    linarith

end NoWanderingDomains

#print axioms NoWanderingDomains.lambdaHeight_S
#print axioms NoWanderingDomains.lambdaHeight_T
#print axioms NoWanderingDomains.upperHeight_invariant
#print axioms NoWanderingDomains.upperHeight_fd_bound
#print axioms NoWanderingDomains.goldberg_height_distortion
#print axioms NoWanderingDomains.goldberg_global_height

#print axioms NoWanderingDomains.goldberg_global_q_bound
