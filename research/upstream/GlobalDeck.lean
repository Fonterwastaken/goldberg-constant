/-
R33: a single deck matrix on the whole connected logarithmic strip.
The equality is obtained from uniqueness of covering lifts, rather than
assuming that independently chosen fibre matrices are locally constant.
-/
import ConfigurationLift
namespace Goldberg
open Complex Metric Set NoWanderingDomains
open scoped MatrixGroups
noncomputable section

theorem configuration_modular_deck_global (c : Configuration) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hc : c.Encloses r) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (goldberg_logStrip r) ∧
      ∃ hm : MapsTo F (goldberg_logStrip r) (ball (0 : ℂ) 1),
      (∀ w ∈ goldberg_logStrip r, modularLambda (F w) = c.f (Complex.exp w)) ∧
      ∃ γ ∈ CongruenceSubgroup.Gamma 2,
        ∀ w (hw : w ∈ goldberg_logStrip r)
          (hw' : w + 2 * (Real.pi : ℂ) * Complex.I ∈ goldberg_logStrip r),
            γ • diskToHalfPlane (hm hw) = diskToHalfPlane (hm hw') := by
  classical
  obtain ⟨F,hF,hm,hcomp,hpt⟩ := configuration_modular_deck_pointwise c r hr hr1 hc
  let U := goldberg_logStrip r
  let p : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let z0 : ℂ := ((Real.log r/2 : ℝ):ℂ)
  have hz0 : z0∈U := by
    change Real.log r < Real.log r/2 ∧ Real.log r/2 < 0
    have hh := Real.log_neg hr hr1
    constructor <;> linarith
  let b0 : U := ⟨z0,hz0⟩
  have hU : IsOpen U := goldberg_logStrip_open r
  have hconv : Convex ℝ U := goldberg_logStrip_convex r
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  have : ContractibleSpace U := hconv.contractibleSpace ⟨z0,hz0⟩
  have hs : ∀ z∈U, z+p∈U := by
    intro z hz
    change Real.log r < z.re ∧ z.re < 0 at hz
    change Real.log r < (z+p).re ∧ (z+p).re < 0
    simpa [p,Complex.add_re,Complex.mul_re] using hz
  have hperiod : ∀ z : ℂ, Complex.exp (z+p) = Complex.exp z := by
    intro z
    rw [Complex.exp_add]
    have he : Complex.exp p=1 := by
      dsimp [p]
      rw [Complex.exp_two_pi_mul_I]
    rw [he,mul_one]
  let T : U → UpperHalfPlane := fun z => diskToHalfPlane (hm z.property)
  have hFc : Continuous (fun z : U => F z.val) :=
    continuousOn_iff_continuous_domRestrict.mp hF.continuousOn
  have hT : Continuous T := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    change Continuous (fun z : U => cayleyToHalfPlane (F z.val))
    unfold cayleyToHalfPlane
    exact (continuous_const.mul (continuous_const.add hFc)).div
      (continuous_const.sub hFc) (fun z => one_sub_ne_zero_of_mem_ball (hm z.property))
  let shift : U → U := fun z => ⟨z.val+p, hs z.val z.property⟩
  have hshift : Continuous shift :=
    (continuous_subtype_val.add continuous_const).subtype_mk _
  obtain ⟨γ,hγ,_,hγ0⟩ := hpt z0 hz0
  let G1 : C(U,ℂ) := ⟨fun z => ((γ • T z : UpperHalfPlane):ℂ),
    UpperHalfPlane.continuous_coe.comp (by
      change Continuous (fun z : U => ((γ : SL(2,ℝ)) • T z))
      exact (continuous_const_smul (γ : SL(2,ℝ))).comp hT)⟩
  let G2 : C(U,ℂ) := ⟨fun z => (T (shift z):ℂ),
    UpperHalfPlane.continuous_coe.comp (hT.comp hshift)⟩
  let f0 : C(U,ℂ) := ⟨fun z => c.f (Complex.exp z.val), by
    have hfd : DifferentiableOn ℂ (fun w => c.f (Complex.exp w)) U := by
      apply c.holomorphic.comp Complex.differentiable_exp.differentiableOn
      intro z hz
      have hh := (goldberg_exp_in_annulus hr hz).2
      simpa [disk,mem_ball,dist_zero_right] using hh
    exact continuousOn_iff_continuous_domRestrict.mp hfd.continuousOn⟩
  have h1 : ∀ z : U, modularLambdaH (G1 z) = f0 z := by
    intro z
    change modularLambdaH ((γ • T z : UpperHalfPlane):ℂ) = c.f (Complex.exp z.val)
    rw [modularLambdaH_gamma2_invariant γ hγ]
    exact hcomp z.val z.property
  have h2 : ∀ z : U, modularLambdaH (G2 z) = f0 z := by
    intro z
    change modularLambda (F (z.val+p)) = c.f (Complex.exp z.val)
    rw [hcomp (z.val+p) (hs z.val z.property),hperiod]
  have hbase : G1 b0 = G2 b0 := by
    exact congrArg (fun z : UpperHalfPlane => (z:ℂ)) hγ0
  have hf0 : ∀ z : U, f0 z ∈ {w : ℂ | w ≠ 0 ∧ w ≠ 1} := by
    intro z
    change c.f (Complex.exp z.val) ≠ 0 ∧ c.f (Complex.exp z.val) ≠ 1
    rw [← hcomp z.val z.property]
    exact modularLambda_omits (hm z.property)
  obtain ⟨G,_,huniq⟩ := IsCoveringMapOn.existsUnique_continuousMap_lifts
    modularLambdaH_isCoveringMapOn f0 (a₀ := b0) (e₀ := G1 b0) (h1 b0) hf0
  have e1 : G1=G := huniq G1 ⟨rfl,funext h1⟩
  have e2 : G2=G := huniq G2 ⟨hbase.symm,funext h2⟩
  have e : G1=G2 := e1.trans e2.symm
  refine ⟨F,hF,hm,hcomp,γ,hγ,?_⟩
  intro z hz hz'
  apply UpperHalfPlane.ext
  exact congrArg (fun G : C(U,ℂ) => G ⟨z,hz⟩) e

end
end Goldberg
#print axioms Goldberg.configuration_modular_deck_global
