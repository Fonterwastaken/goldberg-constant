import Goldberg.R21Foundations

namespace Goldberg
noncomputable section

def FiveProfiles (c : Configuration) : Prop :=
  (c.m=2 ∧ c.n=1) ∨ (c.m=3 ∧ c.n=1) ∨ (c.m=3 ∧ c.n=2) ∨
  (c.m=4 ∧ c.n=1) ∨ (c.m=4 ∧ c.n=3)

/-- The new round-annulus route avoids the finite-core and radial-slit
premises. These remaining analytic inputs are not asserted as proved. -/
structure RoundAnalyticInputs : Prop where
  cutoff : μ < (51/2000:ℝ)
  classify : ∀ c : Configuration, ∀ r : ℝ, SmallCounterexample c r → FiveProfiles c
  exclude31 : ∀ c : Configuration, c.m=3 → c.n=1 →
    ∀ r : ℝ, c.Encloses r → (51/2000:ℝ)<r
  exclude32 : ∀ c : Configuration, c.m=3 → c.n=2 →
    ∀ r : ℝ, c.Encloses r → (51/2000:ℝ)<r
  exclude41 : ∀ c : Configuration, c.m=4 → c.n=1 →
    ∀ r : ℝ, c.Encloses r → (51/2000:ℝ)<r
  exclude43 : ∀ c : Configuration, c.m=4 → c.n=3 →
    ∀ r : ℝ, c.Encloses r → (51/2000:ℝ)<r

theorem r21_round_residual (h : RoundAnalyticInputs) (c : Configuration)
    (r : ℝ) (hc : SmallCounterexample c r) : G1 c := by
  have hr := hc.2.trans h.cutoff
  have hq := c.q_ge_two
  have hqN := c.q_le_mass
  rcases h.classify c r hc with h21 | h31 | h32 | h41 | h43
  · have hnot : c.q ≠ 2 := by
      intro htwo
      exact (not_le_of_gt hc.2) (two_point_bound c r htwo hc.1)
    unfold G1
    omega
  · exact False.elim (not_lt_of_ge hr.le (h.exclude31 c h31.1 h31.2 r hc.1))
  · exact False.elim (not_lt_of_ge hr.le (h.exclude32 c h32.1 h32.2 r hc.1))
  · exact False.elim (not_lt_of_ge hr.le (h.exclude41 c h41.1 h41.2 r hc.1))
  · exact False.elim (not_lt_of_ge hr.le (h.exclude43 c h43.1 h43.2 r hc.1))

theorem r21_goldberg_round_assembly (h : RoundAnalyticInputs)
    (h1 : G1AnalyticInputs) : A₂=μ := by
  have hne : Radii.Nonempty := by
    obtain ⟨r,c,_,hc⟩ := twoPoint_nonempty
    exact ⟨r,c,hc⟩
  apply le_antisymm A2_le_mu
  apply le_csInf hne
  rintro r ⟨c,hc⟩
  by_contra hn
  have hs : SmallCounterexample c r := ⟨hc,lt_of_not_ge hn⟩
  exact hn (r17_g1_of_analytic_inputs h.cutoff h1 c (r21_round_residual h c r hs) r hc)

end
end Goldberg
#print axioms Goldberg.r21_round_residual
#print axioms Goldberg.r21_goldberg_round_assembly
