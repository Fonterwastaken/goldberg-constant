import Mathlib

/- Toolchain-independent model. Local factorization is the defining mathematical
   characterization of analytic order. This same source can be built with
   Mathlib 4.19 or 4.33; no old olean is imported into a newer Lean toolchain. -/
namespace Goldberg1bPortable
open Filter Set
open scoped Topology BigOperators

def disk : Set ℂ := {z | ‖z‖ < 1}

def HasMultiplicity (f : ℂ → ℂ) (v a : ℂ) (n : ℕ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
    ∀ᶠ z in 𝓝 a, f z-v = (z-a)^n*g z

def Admissible (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f disk ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 ∧
  HasMultiplicity f 0 0 1 ∧
  (∀ z ∈ disk, f z = 0 → z = 0) ∧
  ∃ (s : Finset ℂ) (m : ℂ → ℕ),
    (∀ z : ℂ, z ∈ s ↔ z ∈ disk ∧ f z = 1) ∧
    (∀ z ∈ s, 0 < m z ∧ HasMultiplicity f 1 z (m z)) ∧
    (∑ z ∈ s, m z) = 2

def RadiusClass (r : ℝ) (f : ℂ → ℂ) : Prop :=
  Admissible f ∧ ∀ z ∈ disk, f z = 1 → ‖z‖ ≤ r

def Values (r : ℝ) : Set ℝ :=
  {d | ∃ f : ℂ → ℂ, RadiusClass r f ∧ d = ‖deriv f 0‖}

noncomputable def M (r : ℝ) : ℝ := sSup (Values r)

def SharpLimit : Prop :=
  ∀ e : ℝ, 0 < e → ∃ R : ℝ, R < 1 ∧ ∀ r : ℝ, R < r → r < 1 →
    |(1-r)*Real.log (M r)-Real.pi^2| < e

/-- Only the mathematical model is ported here, not the sharp-limit proof. -/
theorem multiplicity_at_point {f : ℂ → ℂ} {v a : ℂ} {n : ℕ}
    (hn : 0 < n) (h : HasMultiplicity f v a n) : f a = v := by
  obtain ⟨g,_,_,he⟩ := h
  have hh := he.self_of_nhds
  simpa [sub_self,zero_pow (ne_of_gt hn),sub_eq_zero] using hh

theorem values_mono {r s : ℝ} (h : r ≤ s) : Values r ⊆ Values s := by
  rintro d ⟨f,⟨hf,hr⟩,hd⟩
  exact ⟨f,⟨hf,fun z hz h1 => le_trans (hr z hz h1) h⟩,hd⟩

end Goldberg1bPortable

#print axioms Goldberg1bPortable.multiplicity_at_point
#print axioms Goldberg1bPortable.values_mono
