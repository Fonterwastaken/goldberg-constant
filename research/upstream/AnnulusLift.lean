/-
Adapted from NoWanderingDomains/NormalFamilies/StrongMontel/ModularLift.lean,
Copyright (c) 2026 Will (Ziang) Li. Apache-2.0.
Upstream revision 0a6497b0cc9ed39a6a705bf013449635894b56d0.
Generalizes the ball lifting proof to an open convex source and specializes
to the exponential covering of a round annulus.
This file is compiled with the external library's pinned toolchain.
-/
import NoWanderingDomains.NormalFamilies.StrongMontel.ModularLift

namespace NoWanderingDomains
open Complex Metric Set

/-- Holomorphic lift through lambda on an open convex source. -/
theorem goldberg_lambda_lift_convex {f : ℂ → ℂ} {U : Set ℂ} {c e₀ : ℂ}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (hd : DifferentiableOn ℂ f U)
    (hf : ∀ z ∈ U, f z ≠ 0 ∧ f z ≠ 1)
    (hc : c ∈ U)
    (he₀ : e₀ ∈ ball (0 : ℂ) 1) (he₀_eq : modularLambda e₀ = f c) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
      Set.MapsTo F U (ball (0 : ℂ) 1) ∧
      (∀ z ∈ U, modularLambda (F z) = f z) ∧ F c = e₀ := by
  classical
  -- `he₀` is not needed: membership of the lift in the disk is re-derived
  -- below from the junk-value lemma.
  have _ := he₀
  -- Instances making the ball simply connected and locally path-connected.
  have : LocallyPathConnectedSpace U :=
    hU.locallyPathConnectedSpace
  have : ContractibleSpace U :=
    hconv.contractibleSpace ⟨c, hc⟩
  -- The map to lift, as a continuous map on the ball subtype.
  have hΦ_cont : Continuous fun a : U => f ↑a :=
    continuousOn_iff_continuous_domRestrict.mp hd.continuousOn
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : C(U, ℂ), ∀ a, Φ a = f ↑a :=
    ⟨⟨fun a => f ↑a, hΦ_cont⟩, fun _ => rfl⟩
  -- The prescribed fibre point lies over the value at the center.
  have he : modularLambda e₀ = Φ ⟨c, hc⟩ := by
    rw [hΦ]
    exact he₀_eq
  -- The continuous lift with the prescribed base point.
  obtain ⟨Fhat, ⟨hFbase, hFcomp⟩, -⟩ :=
    IsCoveringMapOn.existsUnique_continuousMap_lifts modularLambda_isCoveringMapOn Φ he
      (fun a => by rw [hΦ a]; exact hf _ a.2)
  have hcomm : ∀ z (hz : z ∈ U),
      modularLambda (Fhat ⟨z, hz⟩) = f z := by
    intro z hz
    have h := congrFun hFcomp (⟨z, hz⟩ : U)
    rw [Function.comp_apply, hΦ] at h
    exact h
  -- Extend the lift to all of `ℂ` by a junk value.
  set F : ℂ → ℂ := fun z => if h : z ∈ U then Fhat ⟨z, h⟩ else 0 with hF_def
  have hF_eq : ∀ z (hz : z ∈ U), F z = Fhat ⟨z, hz⟩ := by
    intro z hz
    simp only [hF_def]
    exact dif_pos hz
  have hF_comm : ∀ z ∈ U, modularLambda (F z) = f z := by
    intro z hz
    rw [hF_eq z hz]
    exact hcomm z hz
  have hF_maps : Set.MapsTo F U (ball (0 : ℂ) 1) := by
    intro z hz
    by_contra hout
    have h0 : modularLambda (F z) = 0 := modularLambda_eq_zero_of_not_mem_ball hout
    rw [hF_comm z hz] at h0
    exact (hf z hz).1 h0
  have hF_contOn : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestr : U.domRestrict F = ⇑Fhat := by
      funext a
      exact hF_eq a.1 a.2
    rw [hrestr]
    exact Fhat.continuous
  -- Holomorphy of the lift via the local inverse of `modularLambda`.
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z₀ hz₀
    have hy₀ : F z₀ ∈ ball (0 : ℂ) 1 := hF_maps hz₀
    have hA : AnalyticAt ℂ modularLambda (F z₀) :=
      modularLambda_differentiableOn.analyticAt (Metric.isOpen_ball.mem_nhds hy₀)
    have hstrict : HasStrictDerivAt modularLambda (deriv modularLambda (F z₀)) (F z₀) :=
      hA.hasStrictDerivAt
    have hne : deriv modularLambda (F z₀) ≠ 0 := modularLambda_deriv_ne_zero hy₀
    obtain ⟨g, hg_left, hg_diff⟩ :
        ∃ g : ℂ → ℂ, (∀ᶠ y in nhds (F z₀), g (modularLambda y) = y) ∧
          DifferentiableAt ℂ g (modularLambda (F z₀)) :=
      ⟨hstrict.localInverse modularLambda (deriv modularLambda (F z₀)) (F z₀) hne,
        hstrict.eventually_left_inverse hne,
        (HasStrictDerivAt.hasDerivAt (hstrict.to_localInverse hne)).differentiableAt⟩
    have hg_diff' : DifferentiableAt ℂ g (f z₀) := by
      rw [← hF_comm z₀ hz₀]
      exact hg_diff
    have hf_diff : DifferentiableAt ℂ f z₀ :=
      hd.differentiableAt (hU.mem_nhds hz₀)
    have hRHS : DifferentiableAt ℂ (fun y => g (f y)) z₀ := hg_diff'.comp z₀ hf_diff
    have hF_cont : ContinuousAt F z₀ :=
      hF_contOn.continuousAt (hU.mem_nhds hz₀)
    have hEq : F =ᶠ[nhds z₀] fun y => g (f y) := by
      filter_upwards [hU.mem_nhds hz₀, hF_cont.eventually hg_left]
        with y hy hgy
      rw [← hF_comm y hy, hgy]
    exact (hRHS.congr_of_eventuallyEq hEq).differentiableWithinAt
  -- The base-point condition.
  have hFc : F c = e₀ := by
    rw [hF_eq c hc]
    exact hFbase
  exact ⟨F, hF_diff, hF_maps, hF_comm, hFc⟩


def goldberg_logStrip (r : ℝ) : Set ℂ :=
  {z | Real.log r < z.re ∧ z.re < 0}

theorem goldberg_logStrip_open (r : ℝ) : IsOpen (goldberg_logStrip r) := by
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem goldberg_logStrip_convex (r : ℝ) : Convex ℝ (goldberg_logStrip r) := by
  intro x hx y hy a b ha hb hab
  change Real.log r < x.re ∧ x.re < 0 at hx
  change Real.log r < y.re ∧ y.re < 0 at hy
  change Real.log r < (a • x + b • y).re ∧ (a • x + b • y).re < 0
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
  have hbase : a*Real.log r+b*Real.log r=Real.log r := by
    rw [← add_mul, hab, one_mul]
  have hlo : 0 < a*(x.re-Real.log r)+b*(y.re-Real.log r) := by
    by_cases h : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.mpr hx.1))
        (mul_nonneg hb (sub_nonneg.mpr hy.1.le))
    · have h' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (sub_nonneg.mpr hx.1.le))
        (mul_pos h' (sub_pos.mpr hy.1))
  have hhi : a*x.re+b*y.re < 0 := by
    by_cases h : 0 < a
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hx.2)
        (mul_nonpos_of_nonneg_of_nonpos hb hy.2.le)
    · have h' : 0 < b := by linarith
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha hx.2.le)
        (mul_neg_of_pos_of_neg h' hy.2)
  exact ⟨by linarith only [hlo,hbase],hhi⟩

theorem goldberg_exp_in_annulus {r : ℝ} (hr : 0 < r)
    {w : ℂ} (hw : w ∈ goldberg_logStrip r) :
    r < ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ < 1 := by
  change Real.log r < w.re ∧ w.re < 0 at hw
  rw [Complex.norm_exp]
  constructor
  · rw [← Real.exp_log hr]
    exact Real.exp_lt_exp.mpr hw.1
  · simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hw.2

/-- A map of the round annulus omitting zero and one lifts holomorphically
on its exponential covering strip. This is the first analytic bridge;
the monodromy/deck transformation and width estimate are separate. -/
theorem goldberg_round_annulus_lift {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (hf : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → f z ≠ 0 ∧ f z ≠ 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (goldberg_logStrip r) ∧
      Set.MapsTo F (goldberg_logStrip r) (ball (0 : ℂ) 1) ∧
      ∀ w ∈ goldberg_logStrip r, modularLambda (F w) = f (Complex.exp w) := by
  let c : ℂ := ((Real.log r/2 : ℝ):ℂ)
  have hc : c ∈ goldberg_logStrip r := by
    change Real.log r < c.re ∧ c.re < 0
    have hl := Real.log_neg hr hr1
    change Real.log r < Real.log r / 2 ∧ Real.log r / 2 < 0
    constructor <;> linarith
  have hd' : DifferentiableOn ℂ (fun w => f (Complex.exp w)) (goldberg_logStrip r) :=
    hd.comp Complex.differentiable_exp.differentiableOn
      (fun w hw => goldberg_exp_in_annulus hr hw)
  have hf' : ∀ w ∈ goldberg_logStrip r, f (Complex.exp w) ≠ 0 ∧
      f (Complex.exp w) ≠ 1 := fun w hw =>
    hf _ (goldberg_exp_in_annulus hr hw).1 (goldberg_exp_in_annulus hr hw).2
  have hval : f (Complex.exp c) ∈ modularLambda '' ball (0 : ℂ) 1 := by
    rw [modularLambda_image]
    exact hf' c hc
  obtain ⟨e,he,heq⟩ := hval
  obtain ⟨F,hF,hm,hcomp,_⟩ := goldberg_lambda_lift_convex
    (goldberg_logStrip_open r) (goldberg_logStrip_convex r) hd' hf' hc he heq
  exact ⟨F,hF,hm,hcomp⟩

end NoWanderingDomains

#print axioms NoWanderingDomains.goldberg_lambda_lift_convex
#print axioms NoWanderingDomains.goldberg_round_annulus_lift
