import FourierHeight

namespace NoWanderingDomains
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

def r55_phase (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (-(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(x:ℂ))

def r55_coeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in (0:ℝ)..1, f x*r55_phase n x

theorem r55_phase_norm (n : ℤ) (x : ℝ) : ‖r55_phase n x‖=1 := by
  unfold r55_phase
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem r55_phase_conj (n : ℤ) (x : ℝ) :
    conj (r55_phase (-n) x)=r55_phase n x := by
  unfold r55_phase
  rw [← Complex.exp_conj]
  congr 1
  have htwo : conj (2:ℂ)=2 := by
    apply Complex.ext <;> norm_num
  push_cast
  simp [htwo] <;> ring

/-- No Fourier series convergence premise: take the Fourier
coefficient of the real part directly in the defining integral. -/
theorem r55_real_coeff (f : ℝ → ℂ) (hf : Continuous f) (n : ℤ) :
    2*r55_coeff (fun x => ((f x).re:ℂ)) n =
      r55_coeff f n+conj (r55_coeff f (-n)) := by
  have hphase (j : ℤ) : Continuous (r55_phase j) := by
    unfold r55_phase
    fun_prop
  have h1 : IntervalIntegrable (fun x => f x*r55_phase n x) volume 0 1 :=
    (hf.mul (hphase n)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => conj (f x*r55_phase (-n) x)) volume 0 1 :=
    (Complex.continuous_conj.comp (hf.mul (hphase (-n)))).intervalIntegrable _ _
  unfold r55_coeff
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.intervalIntegral_conj,
    ← intervalIntegral.integral_add h1 h2]
  apply intervalIntegral.integral_congr
  intro x hx
  have he : (2:ℂ)*((f x).re:ℂ)=f x+conj (f x) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  change (2:ℂ)*(((f x).re:ℂ)*r55_phase n x) =
    f x*r55_phase n x+conj (f x*r55_phase (-n) x)
  rw [← mul_assoc,he,map_mul,r55_phase_conj,add_mul]

/-- Uniform errors give actual coefficient errors by the elementary
integral bound. No convolution or absolute-summability premise. -/
theorem r55_coeff_sup (f : ℝ → ℂ) (n : ℤ) (C : ℝ)
    (h : ∀ x : ℝ, ‖f x‖≤C) : ‖r55_coeff f n‖≤C := by
  unfold r55_coeff
  have hb : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖f x*r55_phase n x‖≤C := by
    intro x hx
    rw [norm_mul,r55_phase_norm,mul_one]
    exact h x
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
  norm_num at hh
  exact hh

/-- The two-height identity for actual real-part Fourier integrals
of a periodic holomorphic function. The coefficient function A
is selected from the already established strip-height theorem. -/
theorem r55_real_height {h : ℝ} (hh : 0<h) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hp : ∀ z ∈ goldberg_horizStrip h, g (z+1)=g z) :
    ∃ A : ℤ → ℂ, ∀ (n : ℤ) (y : ℝ), -h<y → y<h →
      2*r55_coeff (fun x => ((g ((x:ℂ)+(y:ℂ)*Complex.I)).re:ℂ)) n =
        Complex.exp (-(2*(Real.pi:ℂ))*(n:ℂ)*(y:ℂ))*A n+
        conj (Complex.exp (-(2*(Real.pi:ℂ))*((-n:ℤ):ℂ)*(y:ℂ))*A (-n)) := by
  choose A hA using fun n : ℤ => goldberg_fourier_height hh g hd hp n
  refine ⟨A,?_⟩
  intro n y hlo hhi
  let f : ℝ → ℂ := fun x => g ((x:ℂ)+(y:ℂ)*Complex.I)
  have hline : Continuous (fun x : ℝ => (x:ℂ)+(y:ℂ)*Complex.I) := by fun_prop
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.mpr ?_
    intro x
    have hz : ((x:ℂ)+(y:ℂ)*Complex.I)∈goldberg_horizStrip h := by
      change -h<((x:ℂ)+(y:ℂ)*Complex.I).im ∧
        ((x:ℂ)+(y:ℂ)*Complex.I).im<h
      simpa [Complex.add_im,Complex.mul_im] using And.intro hlo hhi
    have hg : ContinuousAt g ((x:ℂ)+(y:ℂ)*Complex.I) :=
      hd.continuousOn.continuousAt ((goldberg_horizStrip_open h).mem_nhds hz)
    have hlineAt : ContinuousAt (fun z : ℝ => (z:ℂ)+(y:ℂ)*Complex.I) x :=
      hline.continuousAt
    exact ContinuousAt.comp' hg hlineAt
  have h1 : r55_coeff f n =
      Complex.exp (-(2*(Real.pi:ℂ))*(n:ℂ)*(y:ℂ))*A n := hA n y hlo hhi
  have h2 : r55_coeff f (-n) =
      Complex.exp (-(2*(Real.pi:ℂ))*((-n:ℤ):ℂ)*(y:ℂ))*A (-n) := hA (-n) y hlo hhi
  rw [r55_real_coeff f hc n,h1,h2]

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r55_phase_norm
#print axioms NoWanderingDomains.r55_phase_conj
#print axioms NoWanderingDomains.r55_real_coeff
#print axioms NoWanderingDomains.r55_coeff_sup
#print axioms NoWanderingDomains.r55_real_height
