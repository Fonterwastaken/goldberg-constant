import Goldberg.R43CriticalExistence
import Goldberg.R34FiniteFactorization

namespace Goldberg
noncomputable section
open scoped BigOperators
open Metric Set

/-- If all positive local orders sum to the number of marks, then
every local order is one. -/
theorem r52_orders_eq_one (s : Finset ℂ) (k : ℂ → ℕ)
    (hk : ∀ z∈s,0<k z) (hs : ∑ z∈s,k z=s.card) :
    ∀ z∈s,k z=1 := by
  classical
  intro z hz
  have hsum : ∑ a∈s.erase z,1 ≤ ∑ a∈s.erase z,k a :=
    Finset.sum_le_sum (fun a ha => hk a (Finset.mem_of_mem_erase ha))
  have he := Finset.sum_erase_add s k hz
  have hc := Finset.card_erase_add_one hz
  simp at hsum
  have hkz := hk z hz
  rw [← he] at hs
  omega

/-- The actual G1 model forces every mark simple, regardless of which
fibre carries the larger mass. -/
theorem r52_g1_simple (c : Configuration) (hc : G1 c) :
    (∀ z∈c.zeros,c.zeroOrder z=1) ∧ (∀ z∈c.ones,c.oneOrder z=1) := by
  have hmass : c.zeroMass+c.oneMass=3 := by
    have h := hc.1
    have h' := hc.2.1
    unfold Configuration.m at h
    unfold Configuration.n at h'
    rcases le_total c.zeroMass c.oneMass with hh|hh
    · rw [max_eq_right hh] at h
      rw [min_eq_left hh] at h'
      omega
    · rw [max_eq_left hh] at h
      rw [min_eq_right hh] at h'
      omega
  have hcard : c.zeros.card+c.ones.card=3 := hc.2.2
  have hz := c.zero_card_le_mass
  have ho := c.one_card_le_mass
  have hz' : c.zeroMass=c.zeros.card := by omega
  have ho' : c.oneMass=c.ones.card := by omega
  exact ⟨r52_orders_eq_one c.zeros c.zeroOrder (fun a ha => (c.zero_order a ha).1) hz',
    r52_orders_eq_one c.ones c.oneOrder (fun a ha => (c.one_order a ha).1) ho'⟩

/-- An oriented G1 configuration supplies its own two distinct zeros
and its actual zero-free factor. -/
theorem r52_g1_factor (c : Configuration) (hc : G1 c)
    (hm : c.zeroMass=2) :
    ∃ a b : ℂ, a∈c.zeros ∧ b∈c.zeros ∧ a≠b ∧
      ∃ H : ℂ → ℂ, DifferentiableOn ℂ H disk ∧
        (∀ z∈disk,H z≠0) ∧ ∀ z∈disk,c.f z=(z-a)*(z-b)*H z := by
  classical
  obtain ⟨hz,ho⟩ := r52_g1_simple c hc
  have hcard : c.zeros.card=2 := by
    unfold Configuration.zeroMass at hm
    simpa [Finset.sum_congr rfl (fun a ha => hz a ha)] using hm
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨H,hH,hH0,hfac⟩ := c.zero_factorization
  refine ⟨a,b,by simp [he],by simp [he],hab,H,hH,hH0,?_⟩
  intro z hz'
  have ha : a∈c.zeros := by simp [he]
  have hb : b∈c.zeros := by simp [he]
  rw [hfac z hz',zeroPolynomial,he]
  simp [hab,hz a ha,hz b hb]

end
end Goldberg

#print axioms Goldberg.r52_orders_eq_one
#print axioms Goldberg.r52_g1_simple
#print axioms Goldberg.r52_g1_factor
