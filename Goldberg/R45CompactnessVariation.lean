import Goldberg.R23Analytic
import Mathlib.Analysis.Complex.AbsMax

namespace Goldberg
noncomputable section
open Metric Set

/-- A finite constant normal-family limit is impossible on any fixed
enclosing circle. This uniform separation holds for all admissible
configurations, without a winding-number or collision assumption. -/
theorem r45_boundary_nonconstant (c : Configuration) (r R : ℝ)
    (hc : c.Encloses r) (hrR : r<R) (hR0 : 0<R) (hR1 : R<1)
    (w : ℂ) :
    ∃ z ∈ sphere (0:ℂ) R, (1/2:ℝ)≤‖c.f z-w‖ := by
  have hsub : closedBall (0:ℂ) R ⊆ disk := closedBall_subset_ball hR1
  have hd : DiffContOnCl ℂ (fun z => c.f z-w) (ball (0:ℂ) R) :=
    (c.holomorphic.sub_const w).diffContOnCl_ball hsub
  obtain ⟨z,hz,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball ⟨0,mem_ball_self hR0⟩ hd
  obtain ⟨a,ha⟩ := c.zeros_nonempty
  obtain ⟨b,hb⟩ := c.ones_nonempty
  have haR : a∈ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right]
    exact (hc.1 a ha).trans_lt hrR
  have hbR : b∈ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right]
    exact (hc.2 b hb).trans_lt hrR
  have h0 := hmax (subset_closure haR)
  have h1 := hmax (subset_closure hbR)
  change ‖c.f a-w‖≤‖c.f z-w‖ at h0
  change ‖c.f b-w‖≤‖c.f z-w‖ at h1
  rw [((c.zeros_spec a).1 ha).2] at h0
  rw [((c.ones_spec b).1 hb).2] at h1
  have htri := norm_sub_le ((1:ℂ)-w) ((0:ℂ)-w)
  rw [show (1:ℂ)-w-(0-w)=1 by ring,norm_one] at htri
  exact ⟨z,frontier_ball_subset_sphere hz,by linarith only [h0,h1,htri]⟩

/-- Quantitative first-order Neumann estimate on a fixed Banach norm.
The constants apply uniformly as the perturbation size tends to zero.
Identifying the equation with the actual Beltrami solution remains
a separate analytic step. -/
theorem r45_neumann_quadratic {E : Type*} [NormedAddCommGroup E]
    (h m v : E) (q C M K ε : ℝ)
    (hq : 0≤q) (hqhalf : q≤1/2)
    (hC : 0≤C) (hM : 0≤M) (he : 0≤ε)
    (hqsmall : q≤C*ε) (hm : ‖m‖≤M*ε)
    (hfix : ‖h-m‖≤q*‖h‖) (herror : ‖m-v‖≤K*ε^2) :
    ‖h‖≤2*M*ε ∧ ‖h-v‖≤(2*C*M+K)*ε^2 := by
  have hq1 : q<1 := by linarith
  have hbound := (neumann_first_order h m v q (K*ε^2) hq hq1 hfix herror).1
  have hmul := (le_div_iff₀ (sub_pos.mpr hq1)).1 hbound
  have hhalf : ‖h‖*(1/2:ℝ)≤‖h‖*(1-q) :=
    mul_le_mul_of_nonneg_left (by linarith only [hqhalf]) (norm_nonneg _)
  have hnorm : ‖h‖≤2*M*ε := by linarith only [hm,hmul,hhalf]
  have htri : ‖h-v‖≤‖h-m‖+‖m-v‖ := by
    calc
      _ = ‖h-m+(m-v)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  refine ⟨hnorm,?_⟩
  have hp := mul_le_mul hqsmall hnorm (norm_nonneg h) (mul_nonneg hC he)
  calc
    _ ≤ q*‖h‖+K*ε^2 := htri.trans (add_le_add hfix herror)
    _ ≤ (C*ε)*(2*M*ε)+K*ε^2 := add_le_add hp (le_refl _)
    _ = _ := by ring

end
end Goldberg
#print axioms Goldberg.r45_boundary_nonconstant
#print axioms Goldberg.r45_neumann_quadratic
