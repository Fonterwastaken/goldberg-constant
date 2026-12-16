import R83Attainment
import Goldberg.R71Transport

namespace Goldberg
open Complex Metric Set Filter
open scoped Topology
noncomputable section

/-- Turn the actual infimum into its global variational inequality;
the candidate minimizer never needs to be assumed locally optimal. -/
theorem r84_global_minimality (d : Configuration) (R : ℝ)
    (h : d.Encloses R) : A₂≤R :=
  csInf_le radii_bdd ⟨d,h⟩

/-- An attained admissible radius cannot be zero: the two disjoint
nonempty actual fibres would both have to be at the origin. -/
theorem r84_attained_positive (c : Configuration) (h : c.Encloses A₂) :
    0<A₂ := by
  obtain ⟨z,hz⟩ := c.zeros_nonempty
  obtain ⟨w,hw⟩ := c.ones_nonempty
  by_contra! hbad
  have hz0 : z=0 := norm_eq_zero.mp
    (le_antisymm ((h.1 z hz).trans hbad) (norm_nonneg z))
  have hw0 : w=0 := norm_eq_zero.mp
    (le_antisymm ((h.2 w hw).trans hbad) (norm_nonneg w))
  have h0 := ((c.zeros_spec z).1 hz).2
  have h1 := ((c.ones_spec w).1 hw).2
  rw [hz0] at h0
  rw [hw0,h0] at h1
  norm_num at h1

/-- At least one genuine mark is active at an attained minimizer.
This uses global infimality and the actual finite union, not an
extra support hypothesis. -/
theorem r84_active_mark (c : Configuration) (hc : c.Encloses A₂) :
    ∃ p∈c.zeros ∪ c.ones,‖p‖=A₂ := by
  classical
  have hs : (c.zeros ∪ c.ones).Nonempty := by
    obtain ⟨p,hp⟩ := c.zeros_nonempty
    exact ⟨p,Finset.mem_union.mpr (Or.inl hp)⟩
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image (c.zeros ∪ c.ones)
    (fun z : ℂ => ‖z‖) hs
  have henc : c.Encloses ‖p‖ :=
    ⟨fun z hz => hmax z (Finset.mem_union.mpr (Or.inl hz)),
     fun z hz => hmax z (Finset.mem_union.mpr (Or.inr hz))⟩
  have hlow := r84_global_minimality c ‖p‖ henc
  have hup : ‖p‖≤A₂ := by
    rcases Finset.mem_union.mp hp with hz|ho
    · exact hc.1 p hz
    · exact hc.2 p ho
  exact ⟨p,hp,le_antisymm hup hlow⟩

/-- A hypothetical strict counterexample has an actual positive
attained radius and at least three distinct marked points. The
two-point case is excluded directly from the definition of μ. -/
theorem r84_counterexample_minimizer (h : A₂<μ) :
    ∃ c : Configuration,c.Encloses A₂ ∧ 0<A₂ ∧ 3≤c.q ∧
      (∃ p∈c.zeros ∪ c.ones,‖p‖=A₂) := by
  obtain ⟨c,hc⟩ := r83_A2_attained
  have hq : 3≤c.q := by
    have htwo := c.q_ge_two
    by_contra! hbad
    have heq : c.q=2 := by omega
    have hmu : μ≤A₂ := csInf_le twoPoint_bdd ⟨c,heq,hc⟩
    exact (not_le_of_gt h) hmu
  exact ⟨c,hc,r84_attained_positive c hc,hq,r84_active_mark c hc⟩

/-- At the actual attained radius, any realized family of
admissible configurations satisfies finite radial no-descent.
Only construction of that family remains as an analytic input. -/
theorem r84_actual_minimizer_no_descent {ι : Type*} [Fintype ι]
    (p : ℝ → ι → ℂ) (v : ι → ℝ)
    (h0 : ∀ i, ‖p 0 i‖≤A₂)
    (hd : ∀ i, HasDerivAt (fun t => ‖p t i‖^2) (v i) 0)
    (hreal : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c : Configuration,
      ∀ z∈c.zeros ∪ c.ones, ∃ i, p t i=z) :
    ¬ ∀ i, ‖p 0 i‖=A₂ → v i<0 := by
  obtain ⟨c,hc⟩ := r83_A2_attained
  exact r71_realized_no_descent p v A₂ (r84_attained_positive c hc)
    r84_global_minimality h0 hd hreal

end
end Goldberg

#print axioms Goldberg.r84_global_minimality
#print axioms Goldberg.r84_attained_positive
#print axioms Goldberg.r84_active_mark
#print axioms Goldberg.r84_counterexample_minimizer
#print axioms Goldberg.r84_actual_minimizer_no_descent
