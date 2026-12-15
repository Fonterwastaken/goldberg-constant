import Mathlib
namespace Goldberg
open scoped BigOperators
noncomputable section
open Classical

def disk : Set ℂ := Metric.ball 0 1

def HasOrder (f : ℂ → ℂ) (v z : ℂ) (k : ℕ) : Prop :=
  0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ Metric.ball z ε ⊆ disk ∧
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball z ε) ∧ g z ≠ 0 ∧
      ∀ w ∈ Metric.ball z ε, f w - v = (w-z)^k * g w

structure Configuration where
  f : ℂ → ℂ
  holomorphic : DifferentiableOn ℂ f disk
  zeros : Finset ℂ
  ones : Finset ℂ
  zeros_nonempty : zeros.Nonempty
  ones_nonempty : ones.Nonempty
  zeros_spec : ∀ z, z ∈ zeros ↔ z ∈ disk ∧ f z = 0
  ones_spec : ∀ z, z ∈ ones ↔ z ∈ disk ∧ f z = 1
  zeroOrder : ℂ → ℕ
  oneOrder : ℂ → ℕ
  zero_order : ∀ z ∈ zeros, HasOrder f 0 z (zeroOrder z)
  one_order : ∀ z ∈ ones, HasOrder f 1 z (oneOrder z)
  unequal : (∑ z ∈ zeros, zeroOrder z) ≠ (∑ z ∈ ones, oneOrder z)

namespace Configuration
def zeroMass (c : Configuration) : ℕ := ∑ z ∈ c.zeros, c.zeroOrder z
def oneMass (c : Configuration) : ℕ := ∑ z ∈ c.ones, c.oneOrder z
def m (c : Configuration) : ℕ := max c.zeroMass c.oneMass
def n (c : Configuration) : ℕ := min c.zeroMass c.oneMass
def q (c : Configuration) : ℕ := c.zeros.card + c.ones.card
def Encloses (c : Configuration) (r : ℝ) : Prop :=
  (∀ z ∈ c.zeros, ‖z‖ ≤ r) ∧ (∀ z ∈ c.ones, ‖z‖ ≤ r)

lemma zero_card_le_mass (c : Configuration) : c.zeros.card ≤ c.zeroMass := by
  classical
  calc
    c.zeros.card = ∑ _z ∈ c.zeros, (1 : ℕ) := by simp
    _ ≤ c.zeroMass := by
      unfold zeroMass
      exact Finset.sum_le_sum (fun z hz => (c.zero_order z hz).1)

lemma one_card_le_mass (c : Configuration) : c.ones.card ≤ c.oneMass := by
  classical
  calc
    c.ones.card = ∑ _z ∈ c.ones, (1 : ℕ) := by simp
    _ ≤ c.oneMass := by
      unfold oneMass
      exact Finset.sum_le_sum (fun z hz => (c.one_order z hz).1)

lemma normalized (c : Configuration) : 1 ≤ c.n ∧ c.n < c.m := by
  have hz : 0 < c.zeros.card := Finset.card_pos.mpr c.zeros_nonempty
  have ho : 0 < c.ones.card := Finset.card_pos.mpr c.ones_nonempty
  have hzm := c.zero_card_le_mass
  have hom := c.one_card_le_mass
  have hne : c.zeroMass ≠ c.oneMass := c.unequal
  rcases le_total c.zeroMass c.oneMass with h | h
  · simp only [n, m, min_eq_left h, max_eq_right h]
    omega
  · simp only [n, m, min_eq_right h, max_eq_left h]
    omega

lemma q_ge_two (c : Configuration) : 2 ≤ c.q := by
  have hz : 0 < c.zeros.card := Finset.card_pos.mpr c.zeros_nonempty
  have ho : 0 < c.ones.card := Finset.card_pos.mpr c.ones_nonempty
  unfold q
  omega

lemma q_le_mass (c : Configuration) : c.q ≤ c.m + c.n := by
  have hz := c.zero_card_le_mass
  have ho := c.one_card_le_mass
  rcases le_total c.zeroMass c.oneMass with h | h
  · simp only [q, m, n, max_eq_right h, min_eq_left h]
    omega
  · simp only [q, m, n, max_eq_left h, min_eq_right h]
    omega

lemma encloses_nonnegative (c : Configuration) {r : ℝ} (h : c.Encloses r) : 0 ≤ r := by
  obtain ⟨z, hz⟩ := c.zeros_nonempty
  exact le_trans (norm_nonneg z) (h.1 z hz)

end Configuration

def Radii : Set ℝ := {r | ∃ c : Configuration, c.Encloses r}
def TwoPointRadii : Set ℝ := {r | ∃ c : Configuration, c.q = 2 ∧ c.Encloses r}
def A₂ : ℝ := sInf Radii
def μ : ℝ := sInf TwoPointRadii

lemma radii_bdd : BddBelow Radii := by
  refine ⟨0, ?_⟩
  rintro r ⟨c, hc⟩
  exact c.encloses_nonnegative hc

lemma twoPoint_bdd : BddBelow TwoPointRadii := by
  refine ⟨0, ?_⟩
  rintro r ⟨c, _, hc⟩
  exact c.encloses_nonnegative hc
end
end Goldberg
