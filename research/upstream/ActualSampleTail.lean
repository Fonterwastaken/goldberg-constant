import ThetaPairing
import NoWanderingDomains.Hyperbolic.ModularFunction.JacobiIdentity
import Goldberg.R55SampleTail

namespace NoWanderingDomains
open Complex Goldberg
open scoped BigOperators
noncomputable section

/-- Identify the actual paired theta2 with the normalized series
in the entire sample regime (not merely the fundamental domain). -/
theorem r55_actual_S2 (τ : ℂ) (hq : ‖goldbergQ τ‖ ≤ 3/10) :
    goldbergS2 τ=r49S2 (goldbergQ τ) := by
  let q := goldbergQ τ
  have hs0 := (geometric_power_tail q (3/10) 1 2 2
    (fun n => (n+1)*(n+2)) (by norm_num) (by norm_num) hq
    (by norm_num) (by decide) (by intro n; nlinarith [Nat.zero_le n])).1
  have hs : Summable (fun n : ℕ => q^((n+1)*(n+2))) := by
    apply Summable.of_norm
    simpa using hs0
  have h := tsum_eq_zero_add' (f := fun n : ℕ => q^(n*(n+1))) hs
  simpa [goldbergS2,r49S2,q] using h

theorem r55_actual_S3 (τ : ℂ) :
    goldbergS3 τ=r49S3 (goldbergQ τ) := by
  unfold goldbergS3 r49S3
  rw [tsum_mul_left]

/-- The actual sample logarithm, exactly as evaluated in R50.
Nonvanishing of both paired factors is derived from the genuine
theta functions. -/
theorem r55_actual_log (τ : ℂ) (hτ : 0<τ.im) :
    Real.log ‖modularLambdaH τ‖ =
      Real.log 16-Real.pi*τ.im+
        2*Real.log (‖goldbergS2 τ‖^2)-2*Real.log (‖goldbergS3 τ‖^2) := by
  have h3 : goldbergS3 τ≠0 := by
    rw [← goldberg_theta3_pair τ hτ]
    exact theta3_ne_zero hτ
  have h2 : goldbergS2 τ≠0 := by
    intro hz
    have hh := goldberg_theta2_pair τ hτ
    rw [hz,mul_zero] at hh
    apply theta2_ne_zero hτ
    unfold theta2
    rw [hh,mul_zero]
  have hq : goldbergQ τ≠0 := Complex.exp_ne_zero _
  have hnq : ‖goldbergQ τ‖≠0 := norm_ne_zero_iff.mpr hq
  have hn2 : ‖goldbergS2 τ‖≠0 := norm_ne_zero_iff.mpr h2
  have hn3 : ‖goldbergS3 τ‖≠0 := norm_ne_zero_iff.mpr h3
  rw [goldberg_lambda_paired τ hτ,norm_div,norm_mul,norm_mul,norm_pow,norm_pow]
  norm_num
  rw [Real.log_div (mul_ne_zero (mul_ne_zero (by norm_num) hnq) (pow_ne_zero _ hn2)) (pow_ne_zero _ hn3),
    Real.log_mul (mul_ne_zero (by norm_num) hnq) (pow_ne_zero _ hn2),
    Real.log_mul (by norm_num) hnq]
  simp only [Real.log_pow]
  have he : Real.log ‖goldbergQ τ‖ = -Real.pi*τ.im := by
    unfold goldbergQ
    rw [Complex.norm_exp,Real.log_exp]
    simp [Complex.mul_re,Complex.mul_im]
  rw [he]
  ring

/-- Actual theta values have the polynomial coordinate enclosures.
Only the sample q bound remains to instantiate this theorem. -/
theorem r55_actual_sample_tails (τ : ℂ) (hq : ‖goldbergQ τ‖ ≤ 3/10) :
    ‖goldbergS2 τ-r55P2 (goldbergQ τ)‖ ≤ (3/10:ℝ)^20/(1-(3/10:ℝ)^10) ∧
    ‖goldbergS3 τ-r55P3 (goldbergQ τ)‖ ≤ 2*(3/10:ℝ)^16/(1-(3/10:ℝ)^9) := by
  rw [r55_actual_S2 τ hq,r55_actual_S3 τ]
  exact ⟨r55_S2_truncation _ hq,r55_S3_truncation _ hq⟩

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r55_actual_S2
#print axioms NoWanderingDomains.r55_actual_S3
#print axioms NoWanderingDomains.r55_actual_log
#print axioms NoWanderingDomains.r55_actual_sample_tails
