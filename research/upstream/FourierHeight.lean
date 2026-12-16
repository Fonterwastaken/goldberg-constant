import StripWidth

namespace NoWanderingDomains
open Complex Set MeasureTheory

/-- Horizontal Fourier coefficients of a holomorphic periodic strip
function at different heights are related by exact exponential scaling.
No Laurent expansion or uniform-convergence assumption is required. -/
theorem goldberg_fourier_height {h : ℝ} (hh : 0<h) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hp : ∀ z ∈ goldberg_horizStrip h, g (z+1)=g z) (n : ℤ) :
    ∃ A : ℂ, ∀ y : ℝ, -h<y → y<h →
      (∫ x in (0:ℝ)..1, g ((x:ℂ)+(y:ℂ)*Complex.I) *
        Complex.exp (-(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(x:ℂ))) =
      Complex.exp (-(2*(Real.pi:ℂ))*(n:ℂ)*(y:ℂ))*A := by
  let c : ℂ := -(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)
  let G : ℂ → ℂ := fun z => g z * Complex.exp (c*z)
  have hc : Complex.exp c=1 := by
    dsimp [c]
    rw [show -(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) =
      ((-n:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast; ring]
    rw [Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
  have hGd : DifferentiableOn ℂ G (goldberg_horizStrip h) :=
    hd.mul (Complex.differentiable_exp.comp
      ((differentiable_const (c:ℂ)).mul differentiable_id)).differentiableOn
  have hGp : ∀ z ∈ goldberg_horizStrip h, G (z+1)=G z := by
    intro z hz
    dsimp [G]
    rw [hp z hz,mul_add,mul_one,Complex.exp_add,hc,mul_one]
  obtain ⟨A,hA⟩ := goldberg_periodic_mean hh hGd hGp
  refine ⟨A,?_⟩
  intro y hlo hhi
  have he (x : ℝ) :
      G ((x:ℂ)+(y:ℂ)*Complex.I) =
        (g ((x:ℂ)+(y:ℂ)*Complex.I)*Complex.exp (c*(x:ℂ))) *
          Complex.exp (2*(Real.pi:ℂ)*(n:ℂ)*(y:ℂ)) := by
    dsimp [G]
    rw [mul_add,Complex.exp_add,← mul_assoc]
    have hcy : c*((y:ℂ)*Complex.I)=2*(Real.pi:ℂ)*(n:ℂ)*(y:ℂ) := by
      dsimp [c]
      calc
        _ = -(2*(Real.pi:ℂ)*(n:ℂ)*(y:ℂ))*Complex.I^2 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hcy]
  have hmean := hA y hlo hhi
  simp_rw [he] at hmean
  rw [intervalIntegral.integral_mul_const] at hmean
  change (∫ x in (0:ℝ)..1, g ((x:ℂ)+(y:ℂ)*Complex.I)*Complex.exp (c*(x:ℂ))) =
    Complex.exp (-(2*(Real.pi:ℂ))*(n:ℂ)*(y:ℂ))*A
  rw [← hmean]
  have hcancel : Complex.exp (-(2*(Real.pi:ℂ))*(n:ℂ)*(y:ℂ)) *
      Complex.exp (2*(Real.pi:ℂ)*(n:ℂ)*(y:ℂ))=1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 1 <;> ring
  calc
    _ = (∫ x in (0:ℝ)..1, g ((x:ℂ)+(y:ℂ)*Complex.I)*Complex.exp (c*(x:ℂ)))*1 := by ring
    _ = _ := by rw [← hcancel]; ring

end NoWanderingDomains
#print axioms NoWanderingDomains.goldberg_fourier_height
