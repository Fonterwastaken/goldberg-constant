import Mathlib

/- Periodic nome descent, using the existing Mathlib cuspFunction theorem.
   This proves the analytic descent step; constructing the periodic lift of an
   arbitrary one-puncture map is a separate obligation. -/
namespace Goldberg1bNome
open Complex Filter Set Metric
open scoped Topology

def upper : Set ℂ := {z : ℂ | 0 < z.im}
def Iinf : Filter ℂ := Filter.comap Complex.im Filter.atTop

theorem upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

/-- Extend a holomorphic 2-periodic map on the upper half-plane by zero
    outside it. Global periodicity then follows exactly. -/
noncomputable def extend (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.im then W z else 0

theorem extend_periodic (W : ℂ → ℂ)
    (hp : ∀ z ∈ upper, W (z+2) = W z) : Function.Periodic (extend W) 2 := by
  intro z
  have he : (z+2 : ℂ).im = z.im := by simp
  by_cases hz : 0 < z.im
  · simp only [extend,he,if_pos hz]
    exact hp z hz
  · simp [extend,he,hz]

theorem extend_holomorphic (W : ℂ → ℂ)
    (hd : DifferentiableOn ℂ W upper) : DifferentiableOn ℂ (extend W) upper := by
  intro z hz
  have hEq : extend W =ᶠ[𝓝 z] W := by
    filter_upwards [upper_open.mem_nhds hz] with w hw
    exact if_pos hw
  exact ((hd.differentiableAt (upper_open.mem_nhds hz)).congr_of_eventuallyEq hEq).differentiableWithinAt

/-- Actual holomorphic map of the q-disk obtained from a periodic nome
    function, including the removable value at zero. -/
theorem periodic_nome_descent (W : ℂ → ℂ)
    (hp : Function.Periodic W (2 : ℂ))
    (hd : DifferentiableOn ℂ W upper)
    (hm : ∀ z ∈ upper, ‖W z‖ < 1)
    (hz : Tendsto W Iinf (𝓝 (0 : ℂ))) :
    ∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω (ball (0 : ℂ) 1) ∧
      MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧ ω 0 = 0 ∧
      ∀ z ∈ upper, ω (Function.Periodic.qParam 2 z) = W z := by
  let ω := Function.Periodic.cuspFunction 2 W
  have hp' : Function.Periodic W ((2 : ℝ) : ℂ) := by simpa using hp
  have hhol : ∀ᶠ z : ℂ in Iinf, DifferentiableAt ℂ W z := by
    have hpos : ∀ᶠ z : ℂ in Iinf, 0 < z.im :=
      Filter.eventually_comap.mpr ((eventually_gt_atTop (0 : ℝ)).mono (by rintro t ht z rfl; exact ht))
    filter_upwards [hpos] with z h
    exact hd.differentiableAt (upper_open.mem_nhds h)
  have hz' : ZeroAtFilter Iinf W := hz
  have hb : BoundedAtFilter Iinf W := hz'.boundedAtFilter
  have h0 : ω 0 = 0 :=
    Function.Periodic.cuspFunction_zero_of_zero_at_inf (by norm_num : (0 : ℝ) < 2) hz'
  have hEq (z : ℂ) : ω (Function.Periodic.qParam 2 z) = W z :=
    Function.Periodic.eq_cuspFunction (by norm_num : (2 : ℝ) ≠ 0) hp' z
  refine ⟨ω,?_,?_,h0,fun z _ => hEq z⟩
  · intro q hq
    by_cases hq0 : q = 0
    · subst q
      exact (Function.Periodic.differentiableAt_cuspFunction_zero
        (by norm_num : (0 : ℝ) < 2) hp' hhol hb).differentiableWithinAt
    · have hqnorm : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
      let z := Function.Periodic.invQParam 2 q
      have hzU : z ∈ upper :=
        Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num : (0 : ℝ) < 2) hqnorm hq0
      have hd' := Function.Periodic.differentiableAt_cuspFunction
        (by norm_num : (2 : ℝ) ≠ 0) hp' (hd.differentiableAt (upper_open.mem_nhds hzU))
      rw [Function.Periodic.qParam_right_inv (by norm_num : (2 : ℝ) ≠ 0) hq0] at hd'
      exact hd'.differentiableWithinAt
  · intro q hq
    by_cases hq0 : q = 0
    · subst q
      rw [h0]
      exact mem_ball_self one_pos
    · have hqnorm : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
      let z := Function.Periodic.invQParam 2 q
      have hzU : z ∈ upper :=
        Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num : (0 : ℝ) < 2) hqnorm hq0
      have he := hEq z
      change ω (Function.Periodic.qParam 2 (Function.Periodic.invQParam 2 q)) = W z at he
      rw [Function.Periodic.qParam_right_inv (by norm_num : (2 : ℝ) ≠ 0) hq0] at he
      rw [he]
      exact mem_ball_zero_iff.mpr (hm z hzU)

end Goldberg1bNome

#print axioms Goldberg1bNome.extend_periodic
#print axioms Goldberg1bNome.extend_holomorphic
#print axioms Goldberg1bNome.periodic_nome_descent
