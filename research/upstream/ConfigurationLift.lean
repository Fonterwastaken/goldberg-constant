/-
R30: the actual Goldberg.Configuration and the pinned modular covering
in one Lean environment. No imported mathematical statement is assumed
as an axiom. The monodromy trace/word correspondence is separate.
-/
import Goldberg.Model
import AnnulusLift
import NoWanderingDomains.Hyperbolic.ModularLambda.TriplyPunctured

namespace Goldberg
open Complex Metric Set NoWanderingDomains
open scoped MatrixGroups

/-- Apply the audited modular covering directly to the real model. -/
theorem configuration_modular_lift (c : Configuration) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hc : c.Encloses r) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (goldberg_logStrip r) ∧
      MapsTo F (goldberg_logStrip r) (ball (0 : ℂ) 1) ∧
      ∀ w ∈ goldberg_logStrip r, modularLambda (F w) = c.f (Complex.exp w) := by
  apply goldberg_round_annulus_lift hr hr1
  · apply c.holomorphic.mono
    intro z hz
    change z ∈ ball (0 : ℂ) 1
    rw [mem_ball,dist_zero_right]
    exact hz.2
  · intro z hz hz1
    have hd : z ∈ disk := by simpa [disk,mem_ball,dist_zero_right] using hz1
    constructor
    · intro h0
      exact (not_le_of_gt hz) (hc.1 z ((c.zeros_spec z).2 ⟨hd,h0⟩))
    · intro h1
      exact (not_le_of_gt hz) (hc.2 z ((c.ones_spec z).2 ⟨hd,h1⟩))

/-- The lift of an actual configuration has a modular deck relation at
every point after one revolution. This theorem does not yet assert
that the matrix can be chosen independently of the point. -/
theorem configuration_modular_deck_pointwise (c : Configuration) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hc : c.Encloses r) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (goldberg_logStrip r) ∧
      ∃ hm : MapsTo F (goldberg_logStrip r) (ball (0 : ℂ) 1),
      (∀ w ∈ goldberg_logStrip r, modularLambda (F w) = c.f (Complex.exp w)) ∧
      ∀ w (hw : w ∈ goldberg_logStrip r),
        ∃ γ ∈ CongruenceSubgroup.Gamma 2,
          ∃ hw' : w + 2 * (Real.pi : ℂ) * Complex.I ∈ goldberg_logStrip r,
            γ • diskToHalfPlane (hm hw) = diskToHalfPlane (hm hw') := by
  obtain ⟨F,hF,hm,hcomp⟩ := configuration_modular_lift c r hr hr1 hc
  refine ⟨F,hF,hm,hcomp,?_⟩
  intro w hw
  let p : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hw' : w+p ∈ goldberg_logStrip r := by
    change Real.log r < w.re ∧ w.re < 0 at hw
    change Real.log r < (w+p).re ∧ (w+p).re < 0
    simpa [p,Complex.add_re,Complex.mul_re] using hw
  have hp : Complex.exp (w+p) = Complex.exp w := by
    rw [Complex.exp_add]
    have he : Complex.exp p = 1 := by
      dsimp [p]
      rw [Complex.exp_two_pi_mul_I]
    rw [he,mul_one]
  have heq : modularLambda (F w) = modularLambda (F (w+p)) := by
    rw [hcomp w hw,hcomp (w+p) hw',hp]
  have hH : modularLambdaH ((diskToHalfPlane (hm hw) : UpperHalfPlane) : ℂ) =
      modularLambdaH ((diskToHalfPlane (hm hw') : UpperHalfPlane) : ℂ) := heq
  obtain ⟨γ,hγ,he⟩ := modularLambdaH_eq_iff_gamma2_orbit.mp hH
  exact ⟨γ,hγ,hw',he⟩

end Goldberg

#print axioms Goldberg.configuration_modular_lift
#print axioms Goldberg.configuration_modular_deck_pointwise
