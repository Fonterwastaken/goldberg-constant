import ThetaPairing
import NoWanderingDomains.Hyperbolic.ModularFunction.GammaTwoInvariance

namespace NoWanderingDomains
open Complex Set Matrix
open scoped MatrixGroups
noncomputable section

/-- The complementary theta quotient follows from the actual
upstream Jacobi identity, not from an assumed product expansion. -/
theorem goldberg_lambda_complement (τ : ℂ) (hτ : 0<τ.im) :
    1-modularLambdaH τ = (theta4 τ)^4/(theta3 τ)^4 := by
  have hj := jacobi_identity hτ
  have hn := pow_ne_zero 4 (theta3_ne_zero hτ)
  unfold modularLambdaH
  apply (eq_div_iff hn).2
  calc
    (1-(theta2 τ)^4/(theta3 τ)^4)*(theta3 τ)^4 =
        (theta3 τ)^4-(theta2 τ)^4 := by
      rw [sub_mul,one_mul,div_mul_cancel₀ _ hn]
    _ = _ := by linear_combination -hj

theorem goldberg_q_shift (τ : ℂ) :
    goldbergQ (τ+1) = -goldbergQ τ := by
  unfold goldbergQ
  rw [mul_add,mul_one,Complex.exp_add,Complex.exp_pi_mul_I]
  ring

theorem goldberg_lambda_complement_paired (τ : ℂ) (hτ : 0<τ.im) :
    1-modularLambdaH τ = (goldbergS3 (τ+1))^4/(goldbergS3 τ)^4 := by
  have hτ' : 0<(τ+1).im := by simpa using hτ
  rw [goldberg_lambda_complement τ hτ,theta4,
    ← show theta3 (τ+1)=jacobiTheta (τ+1) from rfl,
    goldberg_theta3_pair (τ+1) hτ',goldberg_theta3_pair τ hτ]

/-- The six cross-ratio transformations form a set preserved by both
modular generators. -/
def goldbergOrbit (z : ℂ) : Set ℂ :=
  {z,1-z,1/z,1/(1-z),z/(z-1),(z-1)/z}

theorem goldberg_orbit_S (z : ℂ) (hz : z≠0) (h1 : z≠1) :
    goldbergOrbit (1-z) = goldbergOrbit z := by
  have hz1 : z-1≠0 := sub_ne_zero.mpr h1
  have h1z : 1-z≠0 := sub_ne_zero.mpr (Ne.symm h1)
  have he1 : 1-(1-z)=z := by ring
  have he2 : (1-z)/(1-z-1)=(z-1)/z := by
    have he : 1-z-1 = -z := by ring
    rw [he]; field_simp [hz] <;> ring
  have he3 : (1-z-1)/(1-z)=z/(z-1) := by
    field_simp [h1z,hz1] <;> ring
  ext w
  simp only [goldbergOrbit,Set.mem_insert_iff,Set.mem_singleton_iff,he1,he2,he3]
  tauto

theorem goldberg_orbit_T (z : ℂ) (hz : z≠0) (h1 : z≠1) :
    goldbergOrbit (z/(z-1)) = goldbergOrbit z := by
  have hz1 : z-1≠0 := sub_ne_zero.mpr h1
  have h1z : 1-z≠0 := sub_ne_zero.mpr (Ne.symm h1)
  have he1 : 1-z/(z-1)=1/(1-z) := by field_simp [hz1,h1z] <;> ring
  have he2 : 1/(z/(z-1))=(z-1)/z := by field_simp [hz,hz1] <;> ring
  have he3 : z/(z-1)-1=1/(z-1) := by field_simp [hz1] <;> ring
  have he4 : (z/(z-1))/(z/(z-1)-1)=z := by rw [he3]; field_simp [hz1] <;> ring
  have he5 : (z/(z-1)-1)/(z/(z-1))=1/z := by rw [he3]; field_simp [hz,hz1] <;> ring
  have he6 : 1/(1/(1-z))=1-z := by field_simp [h1z] <;> ring
  ext w
  simp only [goldbergOrbit,Set.mem_insert_iff,Set.mem_singleton_iff,he1,he2,he4,he5,he6]
  tauto

theorem goldberg_lambda_S (τ : ℂ) (hτ : 0<τ.im) :
    modularLambdaH (-1/τ)=1-modularLambdaH τ := by
  rw [modularLambdaH_S_smul hτ,div_pow,goldberg_lambda_complement τ hτ]

theorem goldberg_lambda_T (τ : ℂ) (hτ : 0<τ.im) :
    modularLambdaH (τ+1)=modularLambdaH τ/(modularLambdaH τ-1) := by
  have hj := jacobi_identity hτ
  have h3 := pow_ne_zero 4 (theta3_ne_zero hτ)
  have h4 := pow_ne_zero 4 (theta4_ne_zero hτ)
  have he : (theta2 τ)^4-(theta3 τ)^4 = -(theta4 τ)^4 := by linear_combination hj
  rw [modularLambdaH_T_smul]
  unfold modularLambdaH
  have hsub : (theta2 τ)^4/(theta3 τ)^4-1 = -(theta4 τ)^4/(theta3 τ)^4 := by
    apply (eq_div_iff h3).2
    rw [sub_mul,one_mul,div_mul_cancel₀ _ h3]
    exact he
  rw [hsub]
  apply (eq_div_iff (div_ne_zero (neg_ne_zero.mpr h4) h3)).2
  rw [neg_div,neg_mul_neg,← mul_div_assoc,div_mul_cancel₀ _ h4]

/-- The actual lambda values along every SL(2,Z) orbit have the same
six cross-ratio values. Uses the pinned upstream S/T generator theorem. -/
theorem goldberg_modular_orbit_invariant (γ : SL(2,ℤ)) :
    ∀ τ : UpperHalfPlane,
      goldbergOrbit (modularLambdaH ((γ • τ : UpperHalfPlane):ℂ)) =
        goldbergOrbit (modularLambdaH (τ:ℂ)) := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2,ℤ)) := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hmem using Subgroup.closure_induction with
  | one => intro τ; rw [one_smul]
  | mem g hg =>
    intro τ
    have hz := modularLambdaH_ne_zero τ.2
    have h1 := modularLambdaH_ne_one τ.2
    rcases hg with h | h
    · subst h
      rw [UpperHalfPlane.modular_S_smul]
      change goldbergOrbit (modularLambdaH ((-(τ:ℂ))⁻¹)) = _
      rw [show (-(τ:ℂ))⁻¹ = -1/(τ:ℂ) from by field_simp,
        goldberg_lambda_S (τ:ℂ) τ.2]
      exact goldberg_orbit_S _ hz h1
    · subst h
      rw [UpperHalfPlane.modular_T_smul,UpperHalfPlane.coe_vadd]
      rw [show (((1:ℝ):ℂ)+(τ:ℂ))=(τ:ℂ)+1 from by push_cast; ring,
        goldberg_lambda_T (τ:ℂ) τ.2]
      exact goldberg_orbit_T _ hz h1
  | mul g h _ _ ig ih =>
    intro τ
    rw [mul_smul]
    exact (ig (h • τ)).trans (ih τ)
  | inv g _ ig =>
    intro τ
    have h_id : g • (g⁻¹ • τ : UpperHalfPlane)=τ := by
      rw [← mul_smul,mul_inv_cancel,one_smul]
    have h := ig (g⁻¹ • τ)
    rw [h_id] at h
    exact h.symm

/-- Reduce the actual lambda to one of the six transforms at a point
in the usual fundamental domain. No choice of a particular modular
matrix or branch is required. -/
theorem goldberg_modular_orbit_fd (τ : UpperHalfPlane) :
    ∃ γ : SL(2,ℤ),
      1≤Complex.normSq ((γ • τ : UpperHalfPlane):ℂ) ∧
      |(γ • τ : UpperHalfPlane).re|≤1/2 ∧
      modularLambdaH (τ:ℂ)∈goldbergOrbit
        (modularLambdaH ((γ • τ : UpperHalfPlane):ℂ)) := by
  obtain ⟨γ,hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨γ,hγ.1,hγ.2,?_⟩
  rw [goldberg_modular_orbit_invariant γ τ]
  simp [goldbergOrbit]

end
end NoWanderingDomains

#print axioms NoWanderingDomains.goldberg_lambda_complement
#print axioms NoWanderingDomains.goldberg_q_shift
#print axioms NoWanderingDomains.goldberg_lambda_complement_paired
#print axioms NoWanderingDomains.goldberg_orbit_S
#print axioms NoWanderingDomains.goldberg_orbit_T
#print axioms NoWanderingDomains.goldberg_lambda_S
#print axioms NoWanderingDomains.goldberg_lambda_T
#print axioms NoWanderingDomains.goldberg_modular_orbit_invariant
#print axioms NoWanderingDomains.goldberg_modular_orbit_fd
