import Goldberg.Reduction
namespace Goldberg
noncomputable section

theorem power_certificate (k : ℕ) (r e E b c : ℝ)
    (hk : 0 < k) (hr : 0 ≤ r) (he : 0 < e) (hE : e ≤ E)
    (hb : 0 ≤ b) (hbc : b*E < c)
    (hpower : c^k ≤ (r*e)^k) : b < r := by
  by_contra hn
  have hrb : r ≤ b := le_of_not_gt hn
  have h1 : r*e ≤ b*e := mul_le_mul_of_nonneg_right hrb he.le
  have h2 : b*e ≤ b*E := mul_le_mul_of_nonneg_left hE hb
  have hh : r*e < c := lt_of_le_of_lt (h1.trans h2) hbc
  have hp : (r*e)^k < c^k := by
    exact pow_lt_pow_left₀ hh (mul_nonneg hr he.le) (by omega)
  exact (not_lt_of_ge hpower) hp

/-- Inputs for R7, none of the analytic bounds are proved by this structure. -/
structure LowerInputs : Prop where
  twoPoint_nonempty : TwoPointRadii.Nonempty
  mu_lower : (489/50000 : ℝ) ≤ μ
  large_mass : ∀ c : Configuration, ∀ r : ℝ, c.Encloses r →
    4 ≤ c.m+c.n → (13/1000 : ℝ) ≤ r
  G1_lower : ∀ c : Configuration, G1 c → ∀ r : ℝ, c.Encloses r →
    (489/50000 : ℝ) ≤ r

theorem conditional_global_lower (h : LowerInputs) : (489/50000 : ℝ) ≤ A₂ := by
  have hne : Radii.Nonempty := by
    obtain ⟨r, c, _, hc⟩ := h.twoPoint_nonempty
    exact ⟨r, c, hc⟩
  apply le_csInf hne
  rintro r ⟨c, hc⟩
  by_cases hq : c.q = 2
  · exact h.mu_lower.trans (two_point_bound c r hq hc)
  · by_cases hmass : 4 ≤ c.m+c.n
    · exact le_trans (by norm_num) (h.large_mass c r hc hmass)
    · have hmn := c.normalized
      have hq2 := c.q_ge_two
      have hqN := c.q_le_mass
      have hg : G1 c := by
        unfold G1
        omega
      exact h.G1_lower c hg r hc

structure G8Inputs : Prop where
  residual_lower : ∀ c : Configuration, G8 c → ∀ r : ℝ, c.Encloses r →
    (2297/100000 : ℝ) < r

lemma residual_radius (h : ReductionInputs) (g : G8Inputs)
    (c : Configuration) (r : ℝ) (hc : SmallCounterexample c r) :
    G1 c ∨ (G8 c ∧ (2297/100000 : ℝ) < r ∧ r < μ) := by
  rcases counterexample_cases h c r hc with h1 | h8
  · exact Or.inl h1
  · exact Or.inr ⟨h8, g.residual_lower c h8 r hc.1, hc.2⟩
end
end Goldberg
#print axioms Goldberg.conditional_global_lower
#print axioms Goldberg.residual_radius
