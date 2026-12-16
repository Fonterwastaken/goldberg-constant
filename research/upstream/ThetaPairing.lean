import NoWanderingDomains.Hyperbolic.ModularFunction.ThetaTransformations

namespace NoWanderingDomains
open Complex
noncomputable section

def goldbergQ (τ : ℂ) : ℂ := Complex.exp ((Real.pi:ℂ)*Complex.I*τ)

def goldbergS2 (τ : ℂ) : ℂ := ∑' n : ℕ, (goldbergQ τ)^(n*(n+1))

def goldbergS3 (τ : ℂ) : ℂ := 1+2*∑' n : ℕ, (goldbergQ τ)^((n+1)^2)

/-- The q-series used by the numerical evaluator is exactly theta3,
by Mathlib's existing positive-index summation identity. -/
theorem goldberg_theta3_pair (τ : ℂ) (hτ : 0<τ.im) :
    theta3 τ=goldbergS3 τ := by
  rw [theta3,jacobiTheta_eq_tsum_nat hτ]
  unfold goldbergS3
  apply congrArg (fun z : ℂ => 1+2*z)
  apply tsum_congr
  intro n
  unfold goldbergQ
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Pair n and -(n+1) in the two-variable theta series. The
absolute convergence hypothesis follows from Im tau > 0. -/
theorem goldberg_theta2_pair (τ : ℂ) (hτ : 0<τ.im) :
    jacobiTheta₂ (τ/2) τ=2*goldbergS2 τ := by
  have hh := (hasSum_jacobiTheta₂_term (τ/2) hτ).nat_add_neg_add_one
  have hp (n : ℕ) :
      jacobiTheta₂_term (n:ℤ) (τ/2) τ+
      jacobiTheta₂_term (-((n:ℤ)+1)) (τ/2) τ =
      2*(goldbergQ τ)^(n*(n+1)) := by
    unfold jacobiTheta₂_term goldbergQ
    rw [← Complex.exp_nat_mul]
    have h1 : (2*(Real.pi:ℂ)*Complex.I*(↑(n:ℤ):ℂ)*(τ/2)+
        (Real.pi:ℂ)*Complex.I*(↑(n:ℤ):ℂ)^2*τ) =
        ((n*(n+1):ℕ):ℂ)*((Real.pi:ℂ)*Complex.I*τ) := by
      push_cast; ring
    have h2 : (2*(Real.pi:ℂ)*Complex.I*(↑(-((n:ℤ)+1)):ℂ)*(τ/2)+
        (Real.pi:ℂ)*Complex.I*(↑(-((n:ℤ)+1)):ℂ)^2*τ) =
        ((n*(n+1):ℕ):ℂ)*((Real.pi:ℂ)*Complex.I*τ) := by
      push_cast; ring
    rw [h1,h2]
    ring
  change HasSum (fun n : ℕ => jacobiTheta₂_term (n:ℤ) (τ/2) τ+
    jacobiTheta₂_term (-((n:ℤ)+1)) (τ/2) τ) (jacobiTheta₂ (τ/2) τ) at hh
  simp_rw [hp] at hh
  have hs := hh.tsum_eq
  rw [tsum_mul_left] at hs
  exact hs.symm

/-- Exact modular lambda identity underlying every theta-based
sample. No approximate product formula is used. -/
theorem goldberg_lambda_paired (τ : ℂ) (hτ : 0<τ.im) :
    modularLambdaH τ = 16*goldbergQ τ*(goldbergS2 τ)^4/(goldbergS3 τ)^4 := by
  unfold modularLambdaH theta2
  rw [goldberg_theta2_pair τ hτ,goldberg_theta3_pair τ hτ]
  have hp : Complex.exp ((Real.pi:ℂ)*Complex.I*τ/4)^4=goldbergQ τ := by
    unfold goldbergQ
    rw [← Complex.exp_nat_mul]
    congr 1
    norm_num <;> ring
  rw [mul_pow,mul_pow,hp]
  norm_num <;> ring

end
end NoWanderingDomains
#print axioms NoWanderingDomains.goldberg_theta3_pair
#print axioms NoWanderingDomains.goldberg_theta2_pair
#print axioms NoWanderingDomains.goldberg_lambda_paired
