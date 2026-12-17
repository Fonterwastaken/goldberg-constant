import Goldberg.R88G1Table

namespace Goldberg
open Complex Metric Set
noncomputable section

theorem r100_g1_actual_critical (c : Configuration) (hc : G1 c)
    (hm : c.zeroMass=2) (r : ℝ) (hr : c.Encloses r)
    (hr0 : r<(51/2000:ℝ))
    (hFourier : ∀ a b : ℂ, ∀ H : ℂ → ℂ,
      a∈c.zeros → b∈c.zeros → a≠b →
      DifferentiableOn ℂ H disk → (∀ z∈disk,H z≠0) →
      (∀ z∈disk,c.f z=(z-a)*(z-b)*H z) →
      ∀ z, ‖z‖≤(51/2000:ℝ) →
        (51/2000:ℝ)*‖deriv H z/H z‖<(94/100:ℝ)) :
    ∃ a b : ℂ, a∈c.zeros ∧ b∈c.zeros ∧ a≠b ∧
      ∃ H : ℂ → ℂ, DifferentiableOn ℂ H disk ∧
        (∀ z∈disk,H z≠0) ∧ (∀ z∈disk,c.f z=(z-a)*(z-b)*H z) ∧
        ∃ d : ℂ, ‖d‖<(51/2000:ℝ) ∧ deriv c.f d=0 ∧
          d∉c.zeros ∧ d∉c.ones := by
  obtain ⟨a,b,ha,hb,hab,H,hHd,hH0,hfac⟩ := r52_g1_factor c hc hm
  obtain ⟨hz,ho⟩ := r52_g1_simple c hc
  let R : ℝ := (r+51/2000)/2
  have hrnon := c.encloses_nonnegative hr
  have hR : 0<R := by dsimp [R]; linarith
  have hrR : r<R := by dsimp [R]; linarith
  have hR0 : R<(51/2000:ℝ) := by dsimp [R]; linarith
  have hR1 : R<1 := by linarith
  have hbound (z : ℂ) (hz : z∈sphere (0:ℂ) R) :
      R*‖deriv H z/H z‖<1 := by
    have hn : ‖z‖=R := by simpa [mem_sphere,dist_zero_right] using hz
    have hf := hFourier a b H ha hb hab hHd hH0 hfac z (hn.le.trans hR0.le)
    have hmul := mul_le_mul_of_nonneg_right hR0.le (norm_nonneg (deriv H z/H z))
    linarith only [hf,hmul]
  obtain ⟨d,hd,hcrit,hdz,hdo⟩ := r43_critical_unmarked c H a b R
    hR hR1 ((hr.1 a ha).trans_lt hrR) ((hr.1 b hb).trans_lt hrR)
    hHd hH0 hfac hbound hz ho
  have hdR : ‖d‖<R := by simpa [mem_ball,dist_zero_right] using hd
  exact ⟨a,b,ha,hb,hab,H,hHd,hH0,hfac,d,hdR.trans hR0,hcrit,hdz,hdo⟩


/-- The gap .94 < .99 leaves the actual stationary contradiction unchanged. -/
theorem r100_g1_actual_contradiction (c : Configuration) (H : ℂ → ℂ)
    (a b d : ℂ) (r : ℝ) (hr : r≤51/2000)
    (hd : d∈disk) (ha : a∈c.zeros) (hb : b∈c.zeros) (hnot : d∉c.zeros)
    (hH : DifferentiableOn ℂ H disk) (hH0 : ∀ z∈disk,H z≠0)
    (hfac : ∀ z∈disk,c.f z=(z-a)*(z-b)*H z)
    (hc : deriv c.f d=0)
    (hstat : (99/100:ℝ)<r*‖1/(d-a)+1/(d-b)‖)
    (hFourier : (51/2000:ℝ)*‖deriv H d/H d‖<(94/100:ℝ)) : False := by
  have he := r64_actual_critical_log c H a b d hd ha hb hnot hH hH0 hfac hc
  have hn : ‖deriv H d/H d‖=‖1/(d-a)+1/(d-b)‖ := by
    rw [he,norm_neg]
  rw [← hn] at hstat
  have hmul := mul_le_mul_of_nonneg_right hr (norm_nonneg (deriv H d/H d))
  linarith only [hstat,hFourier,hmul]


end
end Goldberg

#print axioms Goldberg.r100_g1_actual_critical
#print axioms Goldberg.r100_g1_actual_contradiction
