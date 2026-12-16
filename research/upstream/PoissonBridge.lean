/-
R32: analytic Poisson formula for a zero-free Blaschke quotient.
Compiled with the pinned v4.33.0 mathlib, not the old main project.
-/
import ConfigurationLift
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Harmonic.Poisson

namespace Goldberg
open Complex Metric Set Real InnerProductSpace NoWanderingDomains
open scoped BigOperators

noncomputable section

/-- Blaschke factor preserves modulus on the unit circle. -/
theorem r32_blaschke_boundary (a z : ℂ) (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖(z-a)/(1-(starRingEnd ℂ) a*z)‖ = 1 := by
  have hnorm := norm_one_sub_conj_mul_sq z a
  rw [hz] at hnorm
  norm_num at hnorm
  have hn : ‖1-(starRingEnd ℂ) a*z‖ = ‖z-a‖ := by
    nlinarith [norm_nonneg (1-(starRingEnd ℂ) a*z),norm_nonneg (z-a)]
  have hne : ‖z-a‖ ≠ 0 := by
    intro he
    have e : z-a=0 := norm_eq_zero.mp he
    have e' : z=a := sub_eq_zero.mp e
    rw [e'] at hz
    linarith
  rw [norm_div,hn,div_self hne]

def r32_blaschkeProduct {ι : Type*} (s : Finset ι) (a : ι → ℂ) (z : ℂ) : ℂ :=
  ∏ i ∈ s, (z-a i)/(1-(starRingEnd ℂ) (a i)*z)

theorem r32_product_boundary {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ < 1) (z : ℂ) (hz : ‖z‖=1) :
    ‖r32_blaschkeProduct s a z‖ = 1 := by
  unfold r32_blaschkeProduct
  rw [norm_prod]
  calc
    _ = ∏ i ∈ s, (1:ℝ) := Finset.prod_congr rfl
      (fun i hi => r32_blaschke_boundary (a i) z (ha i hi) hz)
    _ = _ := by simp

/-- Poisson-Jensen at a marked 1-point, once the zero-free quotient
has been constructed. The boundary equality is derived, not assumed. -/
theorem r32_poisson_at_one {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖<1) (f G : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G (closedBall (0:ℂ) 1))
    (hG0 : ∀ z ∈ closedBall (0:ℂ) 1, G z ≠ 0)
    (hfac : ∀ z ∈ closedBall (0:ℂ) 1, f z=r32_blaschkeProduct s a z*G z)
    (β : ℂ) (hβ : β ∈ ball (0:ℂ) 1) (hOne : f β=1) :
    Real.circleAverage (fun z => poissonKernel 0 β z * Real.log ‖f z‖) 0 1 =
      -Real.log ‖r32_blaschkeProduct s a β‖ := by
  have hh : HarmonicOnNhd (fun z => Real.log ‖G z‖) (closedBall (0:ℂ) 1) :=
    fun z hz => (hG z hz).harmonicAt_log_norm (hG0 z hz)
  have hp := hh.circleAverage_poissonKernel_smul hβ
  have he : Real.circleAverage (fun z => poissonKernel 0 β z * Real.log ‖f z‖) 0 1 =
      Real.circleAverage (poissonKernel 0 β • (fun z => Real.log ‖G z‖)) 0 1 := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hz' : z∈sphere (0:ℂ) 1 := by simpa using hz
    have hzn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz'
    have hzc : z∈closedBall (0:ℂ) 1 := by
      simpa [mem_closedBall,dist_zero_right] using hzn.le
    change poissonKernel 0 β z * Real.log ‖f z‖ = poissonKernel 0 β z * Real.log ‖G z‖
    rw [hfac z hzc,norm_mul,r32_product_boundary s a ha z hzn,one_mul]
  have hb : β∈closedBall (0:ℂ) 1 := ball_subset_closedBall hβ
  have hn := congrArg (fun z : ℂ => ‖z‖) (hfac β hb)
  rw [hOne,norm_one,norm_mul] at hn
  have hbn : ‖r32_blaschkeProduct s a β‖ ≠ 0 := by
    intro h
    rw [h,zero_mul] at hn
    norm_num at hn
  have hgn : ‖G β‖ ≠ 0 := norm_ne_zero_iff.mpr (hG0 β hb)
  have hlog := congrArg Real.log hn
  rw [Real.log_one, Real.log_mul hbn hgn] at hlog
  rw [he,hp]
  linarith only [hlog]

end
end Goldberg

#print axioms Goldberg.r32_blaschke_boundary
#print axioms Goldberg.r32_product_boundary
#print axioms Goldberg.r32_poisson_at_one
