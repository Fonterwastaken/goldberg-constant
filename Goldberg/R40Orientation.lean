import Goldberg.R23Analytic

namespace Goldberg
noncomputable section

/-- Swap the two marked fibres without changing either radius or
local multiplicity. This supplies the orientation normalization used
when the Fourier certificate counts the larger mass at zero. -/
def Configuration.complement (c : Configuration) : Configuration where
  f := fun z => 1-c.f z
  holomorphic := (differentiableOn_const (1:ℂ)).sub c.holomorphic
  zeros := c.ones
  ones := c.zeros
  zeros_nonempty := c.ones_nonempty
  ones_nonempty := c.zeros_nonempty
  zeros_spec := by
    intro z
    rw [c.ones_spec]
    constructor
    · rintro ⟨hd,h⟩
      exact ⟨hd,by rw [h,sub_self]⟩
    · rintro ⟨hd,h⟩
      exact ⟨hd,by linear_combination -h⟩
  ones_spec := by
    intro z
    rw [c.zeros_spec]
    constructor
    · rintro ⟨hd,h⟩
      exact ⟨hd,by rw [h,sub_zero]⟩
    · rintro ⟨hd,h⟩
      exact ⟨hd,by linear_combination -h⟩
  zeroOrder := c.oneOrder
  oneOrder := c.zeroOrder
  zero_order := by
    intro a ha
    obtain ⟨hk,e,he,hd,H,hH,hH0,hEq⟩ := c.one_order a ha
    refine ⟨hk,e,he,hd,fun z => -H z,hH.neg,neg_ne_zero.mpr hH0,?_⟩
    intro z hz
    have hh := hEq z hz
    linear_combination -hh
  one_order := by
    intro a ha
    obtain ⟨hk,e,he,hd,H,hH,hH0,hEq⟩ := c.zero_order a ha
    refine ⟨hk,e,he,hd,fun z => -H z,hH.neg,neg_ne_zero.mpr hH0,?_⟩
    intro z hz
    have hh := hEq z hz
    linear_combination -hh
  unequal := c.unequal.symm

theorem Configuration.complement_encloses (c : Configuration) (r : ℝ) :
    c.complement.Encloses r ↔ c.Encloses r := by
  change ((∀ z ∈ c.ones, ‖z‖≤r) ∧ (∀ z ∈ c.zeros, ‖z‖≤r)) ↔ _
  exact and_comm

theorem Configuration.complement_profile (c : Configuration) :
    c.complement.m=c.m ∧ c.complement.n=c.n ∧ c.complement.q=c.q := by
  simp [Configuration.m,Configuration.n,Configuration.q,
    Configuration.zeroMass,Configuration.oneMass,Configuration.complement,
    max_comm,min_comm,add_comm]

theorem Configuration.orient_larger_zero (c : Configuration) (r : ℝ)
    (hc : c.Encloses r) :
    ∃ d : Configuration, d.Encloses r ∧ d.m=c.m ∧ d.n=c.n ∧ d.q=c.q ∧
      d.zeroMass=d.m ∧ d.oneMass=d.n := by
  rcases le_total c.oneMass c.zeroMass with h | h
  · exact ⟨c,hc,rfl,rfl,rfl,(max_eq_left h).symm,(min_eq_right h).symm⟩
  · obtain ⟨hm,hn,hq⟩ := c.complement_profile
    refine ⟨c.complement,(c.complement_encloses r).2 hc,hm,hn,hq,?_,?_⟩
    · change c.oneMass=max c.oneMass c.zeroMass
      exact (max_eq_left h).symm
    · change c.zeroMass=min c.oneMass c.zeroMass
      exact (min_eq_right h).symm

end
end Goldberg
#print axioms Goldberg.Configuration.complement
#print axioms Goldberg.Configuration.complement_encloses
#print axioms Goldberg.Configuration.complement_profile
#print axioms Goldberg.Configuration.orient_larger_zero
