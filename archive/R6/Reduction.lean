import Goldberg.Model

namespace Goldberg
noncomputable section

def effectiveN (N : ℕ) : ℕ := if N % 2 = 0 then 2*N-3 else N

lemma large_effectiveN (N : ℕ) (hN : 6 ≤ N) (h7 : N ≠ 7) :
    9 ≤ effectiveN N := by
  by_cases h : N % 2 = 0
  · simp only [effectiveN, if_pos h]
    omega
  · simp only [effectiveN, if_neg h]
    omega

def G1 (c : Configuration) : Prop := c.m = 2 ∧ c.n = 1 ∧ c.q = 3
def G8 (c : Configuration) : Prop := c.m = 3 ∧ c.n = 2 ∧ c.q = 5

def SmallCounterexample (c : Configuration) (r : ℝ) : Prop := c.Encloses r ∧ r < μ

def BoundG1 : Prop := ∀ c : Configuration, G1 c → ∀ r, c.Encloses r → μ ≤ r
def BoundG8 : Prop := ∀ c : Configuration, G8 c → ∀ r, c.Encloses r → μ ≤ r

/-- Analytic obligations, NOT axioms and NOT proved by this file.
Fields are universally quantified statements about actual configurations.
R1 exclusions use BE; the small-core exclusion uses R3's draft lemma. -/
structure ReductionInputs : Prop where
  twoPoint_nonempty : TwoPointRadii.Nonempty
  mu_below_cutoff : μ < (26/1000 : ℝ)
  trace_exclusion : ∀ c : Configuration, ∀ r : ℝ, SmallCounterexample c r →
    effectiveN (c.m+c.n) < 9
  seven_exclusion : ∀ c : Configuration, ∀ r : ℝ, SmallCounterexample c r → c.m+c.n ≠ 7
  four_one_exclusion : ∀ c : Configuration, ∀ r : ℝ, SmallCounterexample c r →
    ¬ (c.m = 4 ∧ c.n = 1)
  small_core_exclusion : ∀ c : Configuration, ∀ r : ℝ, c.Encloses r →
    4 ≤ c.m+c.n → c.q ≤ 4 → (26/1000 : ℝ) ≤ r

lemma residual_profiles (m n q : ℕ)
    (hn : 1 ≤ n) (hm : n < m) (hq : 3 ≤ q) (hqN : q ≤ m+n)
    (ht : effectiveN (m+n) < 9) (h7 : m+n ≠ 7)
    (h41 : ¬ (m = 4 ∧ n = 1)) (hcore : ¬ (4 ≤ m+n ∧ q ≤ 4)) :
    (m = 2 ∧ n = 1 ∧ q = 3) ∨ (m = 3 ∧ n = 2 ∧ q = 5) := by
  have hs : m+n ≤ 5 := by
    by_contra h
    have hl := large_effectiveN (m+n) (by omega) h7
    omega
  omega

lemma two_point_bound (c : Configuration) (r : ℝ) (hq : c.q = 2)
    (hr : c.Encloses r) : μ ≤ r := by
  exact csInf_le twoPoint_bdd ⟨c, hq, hr⟩

theorem counterexample_cases (h : ReductionInputs) (c : Configuration) (r : ℝ)
    (hc : SmallCounterexample c r) : G1 c ∨ G8 c := by
  have hqn := c.q_ge_two
  have hq : 3 ≤ c.q := by
    by_contra hh
    have htwo : c.q = 2 := by omega
    exact (not_le_of_gt hc.2) (two_point_bound c r htwo hc.1)
  have hcore : ¬ (4 ≤ c.m+c.n ∧ c.q ≤ 4) := by
    rintro ⟨hN, hq4⟩
    have hb := h.small_core_exclusion c r hc.1 hN hq4
    linarith [hc.2, h.mu_below_cutoff]
  exact residual_profiles c.m c.n c.q c.normalized.1 c.normalized.2 hq
    c.q_le_mass (h.trace_exclusion c r hc) (h.seven_exclusion c r hc)
    (h.four_one_exclusion c r hc) hcore

lemma radii_nonempty (h : ReductionInputs) : Radii.Nonempty := by
  obtain ⟨r, c, _, hc⟩ := h.twoPoint_nonempty
  exact ⟨r, c, hc⟩

lemma upper_bound (h : ReductionInputs) : A₂ ≤ μ := by
  apply le_csInf h.twoPoint_nonempty
  rintro r ⟨c, _, hc⟩
  exact csInf_le radii_bdd ⟨c, hc⟩

lemma global_lower_bound_of_cases (h : ReductionInputs) (h1 : BoundG1) (h8 : BoundG8)
    (c : Configuration) (r : ℝ) (hr : c.Encloses r) : μ ≤ r := by
  by_contra hn
  have hc : SmallCounterexample c r := ⟨hr, lt_of_not_ge hn⟩
  rcases counterexample_cases h c r hc with hg | hg
  · exact hn (h1 c hg r hr)
  · exact hn (h8 c hg r hr)

/-- Exact conditional equivalence. Does NOT establish either residual case. -/
theorem goldberg_iff_residual (h : ReductionInputs) :
    A₂ = μ ↔ BoundG1 ∧ BoundG8 := by
  constructor
  · intro heq
    have hb : ∀ c : Configuration, ∀ r, c.Encloses r → μ ≤ r := by
      intro c r hr
      rw [← heq]
      exact csInf_le radii_bdd ⟨c, hr⟩
    exact ⟨fun c _ r hr => hb c r hr, fun c _ r hr => hb c r hr⟩
  · rintro ⟨h1, h8⟩
    apply le_antisymm (upper_bound h)
    apply le_csInf (radii_nonempty h)
    rintro r ⟨c, hc⟩
    exact global_lower_bound_of_cases h h1 h8 c r hc

end
end Goldberg

#print axioms Goldberg.residual_profiles
#print axioms Goldberg.goldberg_iff_residual
