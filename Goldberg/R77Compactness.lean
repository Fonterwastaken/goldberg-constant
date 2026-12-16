import Goldberg.R45CompactnessVariation
import Goldberg.R46InfinityExclusion

namespace Goldberg
open Complex Metric Set Filter
open scoped Topology
noncomputable section

/-- A boundary bound extends to the entire closed disk, with no
assumption about the values of the holomorphic functions inside. -/
theorem r77_closedBall_bound (f : ℂ → ℂ) (R C : ℝ)
    (hR : 0<R) (hR1 : R<1) (hf : DifferentiableOn ℂ f disk)
    (h : ∀ z∈sphere (0:ℂ) R, ‖f z‖≤C) :
    ∀ z∈closedBall (0:ℂ) R, ‖f z‖≤C := by
  have hsub : closedBall (0:ℂ) R ⊆ disk := closedBall_subset_ball hR1
  have hd : DiffContOnCl ℂ f (ball (0:ℂ) R) := hf.diffContOnCl_ball hsub
  obtain ⟨z,hz,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball ⟨0,mem_ball_self hR⟩ hd
  intro w hw
  have hw' : w∈closure (ball (0:ℂ) R) := by
    rwa [closure_ball (0:ℂ) (ne_of_gt hR)]
  exact (hmax hw').trans (h z (frontier_ball_subset_sphere hz))

/-- Uniform Cauchy control on one enclosing circle gives the same
control on its closed disk. This extends an annular normal-family
subsequence to the interior without an interior normality premise. -/
theorem r77_boundary_cauchy (f : ℕ → ℂ → ℂ) (R : ℝ)
    (hR : 0<R) (hR1 : R<1)
    (hf : ∀ n, DifferentiableOn ℂ (f n) disk)
    (h : ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ m≥N,
      ∀ z∈sphere (0:ℂ) R, ‖f n z-f m z‖≤ε) :
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ m≥N,
      ∀ z∈closedBall (0:ℂ) R, ‖f n z-f m z‖≤ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,?_⟩
  intro n hn m hm
  exact r77_closedBall_bound (fun z => f n z-f m z) R ε hR hR1
    ((hf n).sub (hf m)) (hN n hn m hm)

/-- No finite constant can be the uniform limit on an enclosing
circle of any sequence of actual admissible configurations. -/
theorem r77_no_constant_boundary (c : ℕ → Configuration) (r R : ℝ)
    (hR : 0<R) (hR1 : R<1) (hrR : r<R)
    (hc : ∀ n, (c n).Encloses r) (w : ℂ)
    (h : ∀ ε>0, ∃ N : ℕ, ∀ n≥N,
      ∀ z∈sphere (0:ℂ) R, ‖(c n).f z-w‖≤ε) : False := by
  obtain ⟨N,hN⟩ := h (1/4) (by norm_num)
  obtain ⟨z,hz,hb⟩ := r45_boundary_nonconstant (c N) r R
    (hc N) hrR hR hR1 w
  have hu := hN N le_rfl z hz
  linarith only [hb,hu]

/-- The actual unequal winding condition excludes uniform escape
to infinity on every enclosing circle. -/
theorem r77_no_infinite_boundary (c : ℕ → Configuration) (r R : ℝ)
    (hR : 0<R) (hR1 : R<1) (hrR : r<R)
    (hc : ∀ n, (c n).Encloses r)
    (h : ∀ M : ℝ, ∃ N : ℕ, ∀ n≥N,
      ∀ z∈sphere (0:ℂ) R, M<‖(c n).f z‖) : False := by
  obtain ⟨N,hN⟩ := h 1
  obtain ⟨z,hz,hb⟩ := r46_boundary_not_infinity (c N) r R
    (hc N) hrR hR hR1
  exact (not_lt_of_ge hb) (hN N le_rfl z hz)

/-- For an actual admissible limit, enclosure passes to the limit
of decreasing radii as soon as its marks are bounded by each radius.
No assumption of attainment of the infimum is used here. -/
theorem r77_encloses_limit (c : Configuration) (r : ℕ → ℝ) (a : ℝ)
    (hr : Tendsto r atTop (𝓝 a)) (hc : ∀ n, c.Encloses (r n)) :
    c.Encloses a := by
  constructor
  · intro z hz
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hr
      (fun n => (hc n).1 z hz)
  · intro z hz
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hr
      (fun n => (hc n).2 z hz)

end
end Goldberg

#print axioms Goldberg.r77_closedBall_bound
#print axioms Goldberg.r77_boundary_cauchy
#print axioms Goldberg.r77_no_constant_boundary
#print axioms Goldberg.r77_no_infinite_boundary
#print axioms Goldberg.r77_encloses_limit
