import Goldberg.Problem1bCount
import Goldberg.Problem1bCritical
import Goldberg.Problem1bAnalytic

/- Exact bridge from the analytic smallness estimates on z/f(z) to the
   degeneration of both marked points. No normal-family hypothesis is hidden:
   the two quantitative smallness conditions are explicit. -/
namespace Goldberg1bDegeneration
open Goldberg1b Goldberg1bCritical Goldberg1bCount Goldberg1bAnalytic
open Set Metric Filter
open scoped Topology

noncomputable def reciprocalFactor (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (factor f z)⁻¹

theorem reciprocal_factor_properties (f : ℂ → ℂ) (hf : CountedAdmissible f) :
    DifferentiableOn ℂ (reciprocalFactor f) disk ∧
    (∀ z ∈ disk, reciprocalFactor f z ≠ 0) ∧
    (∀ z ∈ disk, f z = z / reciprocalFactor f z) ∧
    reciprocalFactor f 0 = (deriv f 0)⁻¹ := by
  obtain ⟨hd,hn,hEq,h0⟩ := simple_zero_factorization f hf
  refine ⟨hd.inv hn,?_,?_,?_⟩
  · intro z hz
    exact inv_ne_zero (hn z hz)
  · intro z hz
    rw [reciprocalFactor,div_inv_eq_mul]
    exact hEq z hz
  · rw [reciprocalFactor,h0]

theorem exact_local_escape (f : ℂ → ℂ) (hf : CountedAdmissible f)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ∀ z ∈ closedBall (0 : ℂ) r, ‖reciprocalFactor f z‖ < r)
    (hder : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv (reciprocalFactor f) z‖ ≤ 1/2) :
    ∃ a b : ℂ, ‖a‖ < r ∧ r < ‖b‖ ∧ b ∈ disk ∧
      f a = 1 ∧ f b = 1 ∧
      HasMultiplicity f 1 a 1 ∧ HasMultiplicity f 1 b 1 ∧
      (∀ z ∈ disk, f z = 1 ↔ z = a ∨ z = b) := by
  obtain ⟨hd,hn,hEq,_⟩ := reciprocal_factor_properties f hf
  have hsub : closedBall (0 : ℂ) r ⊆ disk := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact hz.trans_lt hr1
  obtain ⟨a,ha,ha1,had,hu⟩ := unique_simple_one_point_disk (reciprocalFactor f) r hr
    (fun z hz => hd.differentiableAt (disk_open.mem_nhds (hsub hz)))
    hsmall hder (fun z hz => hn z (hsub hz))
  have ham : a ∈ disk := ha.trans hr1
  have hfa : f a = 1 := (hEq a ham).trans ha1
  have hD : deriv f a ≠ 0 := by
    have he : f =ᶠ[𝓝 a] fun z => z / reciprocalFactor f z := by
      filter_upwards [disk_open.mem_nhds ham] with z hz
      exact hEq z hz
    have hdiff : DifferentiableAt ℂ (fun z : ℂ => z / reciprocalFactor f z) a :=
      differentiableAt_id.div (hd.differentiableAt (disk_open.mem_nhds ham)) (hn a ham)
    rw [(hdiff.hasDerivAt.congr_of_eventuallyEq he).deriv]
    exact had
  have hUnique : ∀ z : ℂ, ‖z‖ ≤ r → f z = 1 → z = a := by
    intro z hz h1
    have hz' : z ∈ closedBall (0 : ℂ) r := by rwa [mem_closedBall,dist_zero_right]
    apply (hu z hz').mp
    rw [← hEq z (hsub hz')]
    exact h1
  obtain ⟨b,hb,hbr,hb1,hbm,hex⟩ := outer_one_point_escapes hf r hr1 a ha.le hfa hD hUnique
  have hAm : AnalyticAt ℂ f a := hf.1.analyticAt (disk_open.mem_nhds ham)
  exact ⟨a,b,ha,hbr,hb,hfa,hb1,derivative_nonzero_order_one hAm hfa hD,hbm,hex⟩

/-- Two distinct 1-points in the required radius are enough to construct the
    literal counted class, with no additional multiplicity assumption. -/
theorem radius_witness_of_simple (f : ℂ → ℂ) (hf : AdmissibleSimple f)
    (r : ℝ) (h : ∀ z ∈ disk, f z = 1 → ‖z‖ ≤ r) :
    CountedAdmissible f ∧ ∀ z ∈ disk, f z = 1 → ‖z‖ ≤ r :=
  ⟨simple_admissible_counted hf,h⟩

/-- Smallness of the reciprocal factor on a single circle suffices for
    the exact inner/outer 1-point split. The derivative control is proved
    by the maximum principle and Cauchy's estimate, not postulated. -/
theorem circle_smallness_escape (f : ℂ → ℂ) (hf : CountedAdmissible f)
    (r R e : ℝ) (hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (her : e < r) (heD : e ≤ (R-r)/2)
    (hs : ∀ z ∈ sphere (0 : ℂ) R, ‖reciprocalFactor f z‖ ≤ e) :
    ∃ a b : ℂ, ‖a‖ < r ∧ r < ‖b‖ ∧ b ∈ disk ∧
      f a = 1 ∧ f b = 1 ∧
      HasMultiplicity f 1 a 1 ∧ HasMultiplicity f 1 b 1 ∧
      (∀ z ∈ disk, f z = 1 ↔ z = a ∨ z = b) := by
  obtain ⟨hd,_,_,_⟩ := reciprocal_factor_properties f hf
  have hRp : 0 < R := hr.trans hrR
  have hsub : closedBall (0 : ℂ) R ⊆ disk := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact hz.trans_lt hR
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) :
      ‖reciprocalFactor f z‖ ≤ e := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hd.diffContOnCl_ball hsub)
      (fun w hw => hs w (frontier_ball_subset_sphere hw))
    rwa [closure_ball _ hRp.ne']
  have hsmall (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
      ‖reciprocalFactor f z‖ < r :=
    (hb z (closedBall_subset_closedBall hrR.le hz)).trans_lt her
  have hder (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
      ‖deriv (reciprocalFactor f) z‖ ≤ 1/2 := by
    have hsubz : closedBall z (R-r) ⊆ closedBall (0 : ℂ) R := by
      intro w hw
      rw [mem_closedBall] at hw hz ⊢
      exact (dist_triangle w z 0).trans (by linarith)
    have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (sub_pos.mpr hrR) (hd.diffContOnCl_ball (hsubz.trans hsub))
      (fun w hw => hb w (hsubz (sphere_subset_closedBall hw)))
    exact hbound.trans ((div_le_iff₀ (sub_pos.mpr hrR)).mpr (by linarith))
  exact exact_local_escape f hf r hr (hrR.trans hR) hsmall hder

end Goldberg1bDegeneration

#print axioms Goldberg1bDegeneration.reciprocal_factor_properties
#print axioms Goldberg1bDegeneration.exact_local_escape
#print axioms Goldberg1bDegeneration.radius_witness_of_simple

#print axioms Goldberg1bDegeneration.circle_smallness_escape
