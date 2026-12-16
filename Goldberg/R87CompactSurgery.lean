import Goldberg.R71Transport

namespace Goldberg
open Complex Metric Set Filter
open scoped Topology
noncomputable section

/-- A compactly supported perturbation away from all marked points
preserves the two actual fibres, uniformly for small parameters.
The support can contain a critical point; no lower bound for f'
is needed here. -/
theorem r87_compact_fibre_preservation (c : Configuration)
    (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hsub : K ⊆ disk) (havoid : ∀ z∈K,c.f z≠0 ∧ c.f z≠1)
    (P : ℂ → ℂ) (hP : ContinuousOn P K)
    (hsupp : ∀ z∉K,P z=0) :
    ∃ ε : ℝ,0<ε ∧ ∀ t : ℝ,|t|<ε →
      (∀ z∈disk,c.f z+(t:ℂ)*P z=0 ↔ c.f z=0) ∧
      (∀ z∈disk,c.f z+(t:ℂ)*P z=1 ↔ c.f z=1) ∧
      (∀ p∈c.zeros ∪ c.ones,
        (fun z => c.f z+(t:ℂ)*P z)=ᶠ[𝓝 p] c.f) := by
  let m : ℂ → ℝ := fun z => min ‖c.f z‖ ‖c.f z-1‖
  have hc := c.holomorphic.continuousOn.mono hsub
  have hm : ContinuousOn m K := hc.norm.min (hc.sub continuousOn_const).norm
  obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn hne hm
  obtain ⟨b,hb,hmax⟩ := hK.exists_isMaxOn hne hP.norm
  let M := ‖P b‖
  have hM : 0≤M := norm_nonneg _
  have hmpos : 0<m a := lt_min (norm_pos_iff.mpr (havoid a ha).1)
    (norm_pos_iff.mpr (sub_ne_zero.mpr (havoid a ha).2))
  let ε := m a/(2*(1+M))
  have hε : 0<ε := div_pos hmpos (by positivity)
  refine ⟨ε,hε,?_⟩
  intro t ht
  have hsmall (z : ℂ) (hz : z∈K) : ‖(t:ℂ)*P z‖<m z := by
    have hmax' : ‖P z‖≤M := hmax hz
    have hprod := mul_le_mul_of_nonneg_left hmax' (abs_nonneg t)
    have hbound : |t|*(2*(1+M))<m a :=
      (lt_div_iff₀ (show 0<2*(1+M) by positivity)).1 ht
    have hnon := mul_nonneg (abs_nonneg t) (show 0≤2+M by positivity)
    have hmid : |t|*M<m a := by nlinarith only [hbound,hnon]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (hprod.trans_lt hmid).trans_le (hmin hz)
  have hval (v : ℂ) (hv : v=0 ∨ v=1) (z : ℂ) (hz : z∈disk) :
      c.f z+(t:ℂ)*P z=v ↔ c.f z=v := by
    by_cases hk : z∈K
    · have hnot : c.f z≠v := by
        rcases hv with rfl|rfl
        · exact (havoid z hk).1
        · exact (havoid z hk).2
      have hcap : m z≤‖c.f z-v‖ := by
        rcases hv with rfl|rfl
        · simpa [m] using min_le_left ‖c.f z‖ ‖c.f z-1‖
        · exact min_le_right _ _
      constructor
      · intro he
        have hEq : c.f z-v= -((t:ℂ)*P z) := by linear_combination he
        have hh := hsmall z hk
        rw [hEq,norm_neg] at hcap
        exact False.elim ((not_lt_of_ge hcap) hh)
      · exact fun he => False.elim (hnot he)
    · simp [hsupp z hk]
  refine ⟨hval 0 (Or.inl rfl),hval 1 (Or.inr rfl),?_⟩
  intro p hp
  have hpK : p∉K := by
    intro hk
    rcases Finset.mem_union.mp hp with hz|ho
    · exact (havoid p hk).1 ((c.zeros_spec p).1 hz).2
    · exact (havoid p hk).2 ((c.ones_spec p).1 ho).2
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with z hz
  simp [hsupp z hz]

/-- At a critical point, f'(z)/(z-d) extends holomorphically on
a ball contained in the original disk. Thus the pole used in
the compact perturbation is removable even at the critical point. -/
theorem r87_critical_divided_difference (c : Configuration) (d : ℂ) (ρ : ℝ)
    (hρ : 0<ρ) (hball : ball d ρ ⊆ disk) (hcrit : deriv c.f d=0) :
    ∃ P : ℂ → ℂ,DifferentiableOn ℂ P (ball d ρ) ∧
      ∀ z∈ball d ρ,z≠d → P z=deriv c.f z/(z-d) := by
  have hd : DifferentiableOn ℂ (deriv c.f) disk :=
    ((c.holomorphic.analyticOnNhd isOpen_ball).deriv).differentiableOn
  refine ⟨dslope (deriv c.f) d,?_,?_⟩
  · exact (Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self hρ : d∈ball d ρ))).2 (hd.mono hball)
  · intro z hz hzd
    have he : (z-d)*dslope (deriv c.f) d z=deriv c.f z-deriv c.f d := by
      simpa [smul_eq_mul] using sub_smul_dslope (deriv c.f) d z
    rw [hcrit,sub_zero] at he
    apply (eq_div_iff (sub_ne_zero.mpr hzd)).2
    simpa [mul_comm] using he

end
end Goldberg

#print axioms Goldberg.r87_compact_fibre_preservation
#print axioms Goldberg.r87_critical_divided_difference
