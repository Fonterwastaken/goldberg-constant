import Problem1bModular
import Problem1bGlobalGrowth

/- Alternative classical bridge: three ratios of discriminant translates
   and theta monomials, permuted by S and T. This module contains the
   actual theta algebra and the compact maximum-principle endpoint. -/
namespace NoWanderingDomains
open Set Metric Complex Filter
open scoped MatrixGroups Modular Topology

noncomputable def thetaA (τ : ℂ) : ℂ :=
  theta2 τ^4*theta3 τ^4*theta4 τ^16/16
noncomputable def thetaB (τ : ℂ) : ℂ :=
  theta2 τ^4*theta4 τ^4*theta3 τ^16/16
noncomputable def thetaC (τ : ℂ) : ℂ :=
  theta2 τ^16*theta3 τ^4*theta4 τ^4/16

theorem theta_monomials_ne (τ : ℂ) (hτ : 0<τ.im) :
    thetaA τ≠0 ∧ thetaB τ≠0 ∧ thetaC τ≠0 := by
  simp [thetaA,thetaB,thetaC,theta2_ne_zero hτ,theta3_ne_zero hτ,theta4_ne_zero hτ]

theorem theta_monomials_T (τ : ℂ) :
    thetaA (τ+1) = -thetaB τ ∧ thetaB (τ+1) = -thetaA τ ∧ thetaC (τ+1)=thetaC τ := by
  have h4 : Complex.exp ((Real.pi:ℂ)*Complex.I/4)^4=(-1:ℂ) := by
    rw [← Complex.exp_nat_mul,show ((4:ℕ):ℂ)*((Real.pi:ℂ)*Complex.I/4)=(Real.pi:ℂ)*Complex.I by ring,
      Complex.exp_pi_mul_I]
  have h16 : Complex.exp ((Real.pi:ℂ)*Complex.I/4)^16=1 := by
    rw [show (16:ℕ)=4*4 by decide,pow_mul,h4]
    norm_num
  simp only [thetaA,thetaB,thetaC,theta2_add_one,theta3_add_one,theta4_add_one,mul_pow,h4,h16]
  constructor
  · ring
  · constructor <;> ring

theorem theta_monomials_S (τ : ℂ) (hτ : 0<τ.im) :
    thetaA (-1/τ)=τ^12*thetaC τ ∧ thetaB (-1/τ)=τ^12*thetaB τ ∧ thetaC (-1/τ)=τ^12*thetaA τ := by
  have hn : τ≠0 := fun h => by simp [h] at hτ
  have hbase : -Complex.I*τ≠0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hn
  let k := (-Complex.I*τ)^(1/2:ℂ)
  have hk2 : k^2= -Complex.I*τ := by
    dsimp [k]; rw [sq,← Complex.cpow_add _ _ hbase]; norm_num
  have hk4 : k^4= -τ^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hk2,mul_pow,neg_sq,Complex.I_sq]
    ring
  have hk16 : k^16=τ^8 := by
    rw [show (16:ℕ)=4*4 by decide,pow_mul,hk4]
    ring
  simp only [thetaA,thetaB,thetaC,theta2_S_smul hτ,theta3_S_smul hτ,theta4_S_smul hτ,mul_pow]
  change ((k^4*theta4 τ^4)*(k^4*theta3 τ^4)*(k^16*theta2 τ^16)/16=τ^12*(theta2 τ^16*theta3 τ^4*theta4 τ^4/16)) ∧ _
  constructor
  · rw [hk4,hk16]; ring
  · change ((k^4*theta4 τ^4)*(k^4*theta2 τ^4)*(k^16*theta3 τ^16)/16=τ^12*(theta2 τ^4*theta4 τ^4*theta3 τ^16/16)) ∧
      ((k^16*theta4 τ^16)*(k^4*theta3 τ^4)*(k^4*theta2 τ^4)/16=τ^12*(theta2 τ^4*theta3 τ^4*theta4 τ^16/16))
    rw [hk4,hk16]
    constructor <;> ring

theorem theta_ratio_cube (τ : ℂ) (hτ : 0<τ.im) :
    thetaA τ/thetaB τ=(1-modularLambdaH τ)^3 := by
  have h2 := theta2_ne_zero hτ
  have h3 := theta3_ne_zero hτ
  have h4 := theta4_ne_zero hτ
  have hj := jacobi_identity hτ
  have he : 1-modularLambdaH τ=theta4 τ^4/theta3 τ^4 := by
    unfold modularLambdaH
    apply (eq_div_iff (pow_ne_zero _ h3)).mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero _ h3)]
    linear_combination -hj
  rw [he]
  unfold thetaA thetaB
  field_simp [h2,h3,h4] <;> ring

/-- Maximum modulus applied to a finite modular orbit of holomorphic
    ratios, all normalized to one at the cusp. This is the endpoint of
    the alternative discriminant proof. -/
theorem finite_modular_orbit_unique (R : Fin 3 → ℂ → ℂ)
    (hHol : ∀ i, DifferentiableOn ℂ (R i) {z : ℂ | 0<z.im})
    (hInv : ∀ γ : SL(2,ℤ), ∀ τ : UpperHalfPlane,
      max (max ‖R 0 (γ • τ : UpperHalfPlane)-1‖ ‖R 1 (γ • τ : UpperHalfPlane)-1‖)
        ‖R 2 (γ • τ : UpperHalfPlane)-1‖ =
      max (max ‖R 0 (τ:ℂ)-1‖ ‖R 1 (τ:ℂ)-1‖) ‖R 2 (τ:ℂ)-1‖)
    (hTail : ∀ e : ℝ, 0<e → ∃ Y : ℝ, ∀ τ : UpperHalfPlane, Y<τ.im →
      max (max ‖R 0 (τ:ℂ)-1‖ ‖R 1 (τ:ℂ)-1‖) ‖R 2 (τ:ℂ)-1‖<e) :
    ∀ i τ, 0<τ.im → R i τ=1 := by
  let V (τ : UpperHalfPlane) :=
    max (max ‖R 0 (τ:ℂ)-1‖ ‖R 1 (τ:ℂ)-1‖) ‖R 2 (τ:ℂ)-1‖
  have hle (i : Fin 3) (τ : UpperHalfPlane) : ‖R i (τ:ℂ)-1‖≤V τ := by
    fin_cases i <;> dsimp [V]
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hcont (i : Fin 3) : Continuous (fun τ : UpperHalfPlane => ‖R i (τ:ℂ)-1‖) := by
    apply Continuous.norm
    apply Continuous.sub _ continuous_const
    rw [continuous_iff_continuousAt]
    intro τ
    exact ((hHol i).differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)).continuousAt.comp
      UpperHalfPlane.continuous_coe.continuousAt
  have hVc : Continuous V := ((hcont 0).max (hcont 1)).max (hcont 2)
  intro i z hz
  by_contra hbad
  let τ : UpperHalfPlane := ⟨z,hz⟩
  have hV : 0<V τ := (norm_pos_iff.mpr (sub_ne_zero.mpr hbad)).trans_le (hle i τ)
  obtain ⟨γ,hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  let σ := γ • τ
  have hσ : V σ=V τ := hInv γ τ
  obtain ⟨Y,hY⟩ := hTail (V τ/2) (half_pos hV)
  let Y' := max Y σ.im
  let K := ModularGroup.fd ∩ {u : UpperHalfPlane | u.im≤Y'}
  have hK : IsCompact K := ModularGroup.isCompact_truncatedFundamentalDomain Y'
  have hσK : σ∈K := by
    refine ⟨hγ,?_⟩
    change σ.im≤max Y σ.im
    exact le_max_right _ _
  obtain ⟨u,hu,humax⟩ := hK.exists_isMaxOn ⟨σ,hσK⟩ hVc.continuousOn
  have hlarge0 := humax hσK
  rw [hσ] at hlarge0
  have hpos : 0<V u := hV.trans_le hlarge0
  have hglobal (v : UpperHalfPlane) : V v≤V u := by
    obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd v
    let w := g • v
    have hw : V w=V v := hInv g v
    by_cases h : w.im≤Y'
    · rw [← hw]; exact humax ⟨hg,h⟩
    · have hsmall := hY w ((le_max_left _ _).trans_lt (lt_of_not_ge h))
      change V w<V τ/2 at hsmall
      rw [← hw]
      have hlarge := humax hσK
      rw [hσ] at hlarge
      linarith
  have hreal : ∃ j : Fin 3, V u=‖R j (u:ℂ)-1‖ := by
    dsimp [V]
    by_cases h : max ‖R 0 (u:ℂ)-1‖ ‖R 1 (u:ℂ)-1‖≤‖R 2 (u:ℂ)-1‖
    · exact ⟨2,max_eq_right h⟩
    · rw [max_eq_left (le_of_not_ge h)]
      by_cases h' : ‖R 0 (u:ℂ)-1‖≤‖R 1 (u:ℂ)-1‖
      · exact ⟨1,max_eq_right h'⟩
      · exact ⟨0,max_eq_left (le_of_not_ge h')⟩
  obtain ⟨j,hj⟩ := hreal
  have hmax : IsMaxOn (norm ∘ fun z => R j z-1) {z : ℂ | 0<z.im} (u:ℂ) := by
    intro w hw
    exact (hle j ⟨w,hw⟩).trans ((hglobal ⟨w,hw⟩).trans_eq hj)
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected (isOpen_lt continuous_const Complex.continuous_im)
    ((hHol j).sub_const 1) u.im_pos hmax
  let w : UpperHalfPlane := ⟨((max Y 1+1:ℝ):ℂ)*Complex.I,by
    simp [Complex.mul_im]; linarith [le_max_right Y 1]⟩
  have hwY : Y<w.im := by dsimp [w]; simp [Complex.mul_im]; linarith [le_max_left Y 1]
  have hh := heq (show (w:ℂ)∈{z : ℂ | 0<z.im} from w.im_pos)
  change R j (w:ℂ)-1=R j (u:ℂ)-1 at hh
  have hnorm := congrArg norm hh
  have hsmall := hY w hwY
  change V w<V τ/2 at hsmall
  have hb := hle j w
  rw [hnorm,← hj] at hb
  have hlarge := humax hσK
  rw [hσ] at hlarge
  linarith

end NoWanderingDomains

#print axioms NoWanderingDomains.theta_monomials_ne
#print axioms NoWanderingDomains.theta_monomials_T
#print axioms NoWanderingDomains.theta_monomials_S
#print axioms NoWanderingDomains.theta_ratio_cube
#print axioms NoWanderingDomains.finite_modular_orbit_unique
