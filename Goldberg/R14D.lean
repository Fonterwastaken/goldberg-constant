import Goldberg.R14ABC

namespace Goldberg
noncomputable section

/-- Rational contradiction at the end of the Jensen argument. -/
theorem r14d_jensen_gap (H : ℝ) (hu : H < (69/20 : ℝ))
    (hl : (349/100 : ℝ) < H) : False := by
  linarith

/-- Cancellation of the first negative Laurent coefficient. -/
theorem r14d_moment_cancel (a s u : ℂ) :
    a*s*u - (a*s/3)*(3*u) = 0 := by
  ring

/-- The analytic radius exclusion is an explicit hypothesis, not a Lean theorem here. -/
theorem r14d_g8_of_exclusion (hm : μ < (51/2000 : ℝ))
    (hexcl : ∀ c : Configuration, c.m = 3 → c.n = 2 →
      ∀ r : ℝ, c.Encloses r → (51/2000 : ℝ) < r) : BoundG8 := by
  intro c hg r hr
  exact le_of_lt (hm.trans (hexcl c hg.1 hg.2.1 r hr))

theorem r14d_iff_g1 (h : ReductionInputs) (h8 : BoundG8) :
    A₂ = μ ↔ BoundG1 := by
  constructor
  · intro he
    exact ((goldberg_iff_residual h).1 he).1
  · intro h1
    exact (goldberg_iff_residual h).2 ⟨h1,h8⟩

end
end Goldberg
#print axioms Goldberg.r14d_jensen_gap
#print axioms Goldberg.r14d_moment_cancel
#print axioms Goldberg.r14d_g8_of_exclusion
#print axioms Goldberg.r14d_iff_g1
