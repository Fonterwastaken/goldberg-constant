import Goldberg.R21Round

namespace Goldberg
noncomputable section

/-- The weaker 4/5 Fourier certificate is sufficient. This interface
replaces the unnecessarily strong 3/5 premise, without changing
the target equality, model, or any of the round reduction obligations. -/
structure G1ShortInputs : Prop where
  stationary : ∀ c : Configuration, ∀ r : ℝ, G1 c → SmallCounterexample c r →
    ∃ w : G1StationaryData, w.r < μ
  fourier : ∀ w : G1StationaryData, w.r ≤ (51/2000:ℝ) →
    (51/2000:ℝ)*‖deriv w.H w.d / w.H w.d‖ < (4/5:ℝ)

theorem r47_g1_short (hm : μ < (51/2000:ℝ)) (h : G1ShortInputs) : BoundG1 := by
  intro c hc r hr
  by_contra hn
  obtain ⟨w,hw⟩ := h.stationary c r hc ⟨hr,lt_of_not_ge hn⟩
  have hR : w.r ≤ (51/2000:ℝ) := le_of_lt (hw.trans hm)
  have hp := r16_critical_product w.H w.a w.b w.d w.H_diff w.critical
  have he := r16_critical_log_algebra (w.d-w.a) (w.d-w.b) (w.H w.d)
    (deriv w.H w.d) w.da_ne w.db_ne w.H_ne hp
  have heq : ‖deriv w.H w.d / w.H w.d‖=‖1/(w.d-w.a)+1/(w.d-w.b)‖ := by
    rw [he,norm_neg]
  have hl := w.stationary_gap
  rw [← heq] at hl
  have hh := mul_le_mul_of_nonneg_right hR (norm_nonneg (deriv w.H w.d/w.H w.d))
  have hu := h.fourier w hR
  linarith only [hl,hh,hu]

/-- Conditional assembly with the actual short certificate target.
The six round obligations and two G1 obligations remain unproved
until their exact analytic witnesses have been constructed. -/
theorem r47_goldberg_round_short (h : RoundAnalyticInputs) (h1 : G1ShortInputs) :
    A₂=μ := by
  have hne : Radii.Nonempty := by
    obtain ⟨r,c,_,hc⟩ := twoPoint_nonempty
    exact ⟨r,c,hc⟩
  apply le_antisymm A2_le_mu
  apply le_csInf hne
  rintro r ⟨c,hc⟩
  by_contra hn
  have hs : SmallCounterexample c r := ⟨hc,lt_of_not_ge hn⟩
  exact hn (r47_g1_short h.cutoff h1 c (r21_round_residual h c r hs) r hc)

end
end Goldberg
#print axioms Goldberg.r47_g1_short
#print axioms Goldberg.r47_goldberg_round_short
