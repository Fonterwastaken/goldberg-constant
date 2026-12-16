import PeriodicLog
import ThetaPairing
import NoWanderingDomains.Hyperbolic.ModularFunction.GammaTwoInvariance

namespace NoWanderingDomains
open Complex Set Matrix
open scoped MatrixGroups ComplexConjugate
noncomputable section

/-- Reflection of the actual modular lambda across any integer
vertical axis. Follows from its genuine q-series, not from a
chosen branch of log lambda. -/
theorem r61_lambda_reflection (n : ℤ) (τ : ℂ) (hτ : 0<τ.im) :
    modularLambdaH (2*(n:ℂ)-conj τ)=conj (modularLambdaH τ) := by
  have ht : 0<(2*(n:ℂ)-conj τ).im := by
    simpa [Complex.mul_im,Complex.sub_im] using hτ
  have hq : goldbergQ (2*(n:ℂ)-conj τ)=conj (goldbergQ τ) := by
    unfold goldbergQ
    rw [← Complex.exp_conj]
    have he : (Real.pi:ℂ)*Complex.I*(2*(n:ℂ)-conj τ) =
        (n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)+conj ((Real.pi:ℂ)*Complex.I*τ) := by
      simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
      ring
    rw [he,Complex.exp_add,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,_root_.one_zpow,one_mul]
  rw [goldberg_lambda_paired _ ht,goldberg_lambda_paired _ hτ]
  have h16 : conj (16:ℂ)=16 := by apply Complex.ext <;> norm_num
  have h2 : conj (2:ℂ)=2 := by apply Complex.ext <;> norm_num
  simp [goldbergS2,goldbergS3,hq,Complex.conj_tsum,h16,h2]

/-- Apply the periodic logarithm theorem to a genuine modular
function composed with a holomorphic axis/strip lift. The deck
relation is still an explicit geometric hypothesis. -/
theorem r61_modular_periodic_log {h : ℝ} (hh : 0<h)
    (T : ℂ → ℂ)
    (hd : DifferentiableOn ℂ T (goldberg_horizStrip h))
    (hu : ∀ z∈goldberg_horizStrip h,0<(T z).im)
    (γ : SL(2,ℤ)) (hγ : γ∈CongruenceSubgroup.Gamma 2)
    (hper : ∀ z (hz : z∈goldberg_horizStrip h)
      (hz' : z+1∈goldberg_horizStrip h),
      γ • (⟨T z,hu z hz⟩ : UpperHalfPlane) = ⟨T (z+1),hu (z+1) hz'⟩) :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip h) ∧
      (∀ z∈goldberg_horizStrip h,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip h,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (T z)) ∧
      (∀ z∈goldberg_horizStrip h,
        (g z).re=Real.log ‖modularLambdaH (T z)‖+2*Real.pi*(k:ℝ)*z.im) := by
  have hfd : DifferentiableOn ℂ (fun z => modularLambdaH (T z)) (goldberg_horizStrip h) := by
    intro z hz
    exact ((modularLambdaH_differentiableAt_of_im_pos (hu z hz)).comp z
      (hd.differentiableAt ((goldberg_horizStrip_open h).mem_nhds hz))).differentiableWithinAt
  apply r61_periodic_log hh (fun z => modularLambdaH (T z)) hfd
  · exact fun z hz => modularLambdaH_ne_zero (hu z hz)
  · intro z hz
    have hz' : z+1∈goldberg_horizStrip h := by
      change -h<z.im ∧ z.im<h at hz
      change -h<(z+1).im ∧ (z+1).im<h
      simpa using hz
    have he := modularLambdaH_gamma2_invariant γ hγ (⟨T z,hu z hz⟩ : UpperHalfPlane)
    rw [hper z hz hz'] at he
    exact he

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r61_lambda_reflection
#print axioms NoWanderingDomains.r61_modular_periodic_log
