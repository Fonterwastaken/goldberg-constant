/-
Extracted/adapted from the pinned upstream SmoothCase.Inverse theorem.
Copyright (c) 2026 Will (Ziang) Li. Apache-2.0.
Revision 0a6497b0cc9ed39a6a705bf013449635894b56d0.
-/
import PrincipalLinearDisplacement
import SmoothStraightening
import NoWanderingDomains.QC.MRMT.SmoothCase.Inverse

namespace NoWanderingDomains
open Complex Set MeasureTheory Filter
open scoped ContDiff ENNReal NNReal Topology
noncomputable section

/-- A smooth actual principal solution solves the Beltrami equation
everywhere, not merely almost everywhere. -/
theorem r81_pointwise_beltrami {b : BeltramiCoeff} {f : ℂ → ℂ}
    (hf : IsPrincipalSolution b f) (hμs : ContDiff ℝ ∞ b.μ)
    (hf1 : ContDiff ℝ 1 f) :
    ∀ z, dzbar f z=b.μ z*dz f z := by
  have happly_cont : ∀ F : ℂ → ℂ, Continuous (fun z => fderiv ℝ F z) →
      Continuous (fun z => dz F z) ∧ Continuous (fun z => dzbar F z) := by
    intro F hF
    have h2 : Continuous (fun z => (fderiv ℝ F z) 1) :=
      ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous).comp hF
    have h3 : Continuous (fun z => (fderiv ℝ F z) Complex.I) :=
      ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous).comp hF
    constructor
    · have h4 : (fun z => dz F z)
          = fun z => (1 / 2 : ℂ)
              * ((fderiv ℝ F z) 1 - Complex.I * (fderiv ℝ F z) Complex.I) := by
        funext z; rw [dz]
      rw [h4]
      exact continuous_const.mul (h2.sub (continuous_const.mul h3))
    · have h4 : (fun z => dzbar F z)
          = fun z => (1 / 2 : ℂ)
              * ((fderiv ℝ F z) 1 + Complex.I * (fderiv ℝ F z) Complex.I) := by
        funext z; rw [dzbar]
      rw [h4]
      exact continuous_const.mul (h2.add (continuous_const.mul h3))
  have hfd_cont : Continuous (fun z => fderiv ℝ f z) := (contDiff_one_iff_fderiv.mp hf1).2
  have hdzf_cont : Continuous (fun z => dz f z) := (happly_cont f hfd_cont).1
  have hdzbarf_cont : Continuous (fun z => dzbar f z) := (happly_cont f hfd_cont).2
  have hdzid : ∀ z : ℂ, dz (fun w : ℂ => w) z = 1 ∧ dzbar (fun w : ℂ => w) z = 0 := by
    intro z
    have hfd : fderiv ℝ (fun w : ℂ => w) z = ContinuousLinearMap.id ℝ ℂ := fderiv_fun_id
    constructor
    · rw [dz, hfd]
      simp only [ContinuousLinearMap.id_apply]
      linear_combination (-(1 / 2 : ℂ)) * Complex.I_mul_I
    · rw [dzbar, hfd]
      simp only [ContinuousLinearMap.id_apply]
      linear_combination ((1 / 2 : ℂ)) * Complex.I_mul_I
  have hbelt : ∀ z, dzbar f z = b.μ z * dz f z := by
    obtain ⟨p₀, h₀, R₀, hp₀, hp₀', hmem₀, hsupp₀, heq₀, hrepr₀⟩ := hf
    have hp₀1 : (1 : ℝ≥0∞) ≤ p₀ := le_of_lt (lt_trans ENNReal.one_lt_two hp₀)
    have hPh₀fun : cauchyTransform h₀ = fun z => f z - z := by
      funext z; rw [hrepr₀ z]; ring
    have hPh₀C1 : ContDiff ℝ 1 (cauchyTransform h₀) := by
      rw [hPh₀fun]; exact hf1.sub contDiff_id
    have hwg₀ := hasWeakGradient_cauchyTransform hp₀ hp₀' hmem₀ hsupp₀
    have hSh₀mem : MemLp (beurling h₀) p₀ volume := memLp_beurling_of_memLp hp₀ hp₀' hmem₀
    have hfdPh₀_cont : Continuous (fun z => fderiv ℝ (cauchyTransform h₀) z) :=
      (contDiff_one_iff_fderiv.mp hPh₀C1).2
    have hclx_cont : Continuous (fun z => (fderiv ℝ (cauchyTransform h₀) z) 1) :=
      ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous).comp hfdPh₀_cont
    have hcly_cont : Continuous (fun z => (fderiv ℝ (cauchyTransform h₀) z) Complex.I) :=
      ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous).comp hfdPh₀_cont
    have haex := HasWeakDirDeriv.ae_eq isOpen_univ
      (HasWeakDirDeriv.of_contDiffOn isOpen_univ hPh₀C1.contDiffOn) hwg₀.1
      (locallyIntegrableOn_univ.mpr hclx_cont.locallyIntegrable)
      (locallyIntegrableOn_univ.mpr ((hSh₀mem.add hmem₀).locallyIntegrable hp₀1))
    have haey := HasWeakDirDeriv.ae_eq isOpen_univ
      (HasWeakDirDeriv.of_contDiffOn isOpen_univ hPh₀C1.contDiffOn) hwg₀.2
      (locallyIntegrableOn_univ.mpr hcly_cont.locallyIntegrable)
      (locallyIntegrableOn_univ.mpr
        (((hSh₀mem.sub hmem₀).const_mul Complex.I).locallyIntegrable hp₀1))
    have hff : f = fun w => w + cauchyTransform h₀ w := funext hrepr₀
    have haeBelt : (fun z => dzbar f z) =ᵐ[volume] (fun z => b.μ z * dz f z) := by
      filter_upwards [haex, haey, heq₀] with z hx hy heqz
      have hx' : (fderiv ℝ (cauchyTransform h₀) z) 1 = beurling h₀ z + h₀ z :=
        hx (Set.mem_univ z)
      have hy' : (fderiv ℝ (cauchyTransform h₀) z) Complex.I
          = Complex.I * (beurling h₀ z - h₀ z) := hy (Set.mem_univ z)
      have hidd : DifferentiableAt ℝ (fun w : ℂ => w) z := differentiable_id.differentiableAt
      have hPd : DifferentiableAt ℝ (cauchyTransform h₀) z :=
        hPh₀C1.differentiable one_ne_zero z
      have hdzbarfz : dzbar f z = h₀ z := by
        rw [hff, dzbar_add hidd hPd, (hdzid z).2, zero_add, dzbar, hx', hy']
        linear_combination ((1 / 2 : ℂ) * (beurling h₀ z - h₀ z)) * Complex.I_mul_I
      have hdzfz : dz f z = 1 + beurling h₀ z := by
        rw [hff, dz_add hidd hPd, (hdzid z).1, dz, hx', hy']
        linear_combination (-(1 / 2 : ℂ) * (beurling h₀ z - h₀ z)) * Complex.I_mul_I
      rw [hdzbarfz, hdzfz, heqz]
      ring
    have hEq := (Continuous.ae_eq_iff_eq volume hdzbarf_cont
      (hμs.continuous.mul hdzf_cont)).mp haeBelt
    intro z
    exact congrFun hEq z
  exact hbelt

/-- The actual smooth principal homeomorphism has a C¹ inverse.
This removes the separate inverse differentiability premise from
the pointwise straightening theorem. -/
theorem r81_smooth_inverse (G : ℂ ≃ₜ ℂ)
    (hGC1 : ContDiff ℝ 1 (G : ℂ → ℂ))
    (hdet : ∀ z,0<(fderiv ℝ (G : ℂ → ℂ) z).det) :
    ContDiff ℝ 1 (G.symm : ℂ → ℂ) := by
  have hcle : ∀ a : ℂ, ∃ e : ℂ ≃L[ℝ] ℂ, (e : ℂ →L[ℝ] ℂ) = fderiv ℝ (G : ℂ → ℂ) a := by
    intro a
    have hAdet : LinearMap.det ((fderiv ℝ (G : ℂ → ℂ) a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0 :=
      (hdet a).ne'
    refine ⟨(LinearMap.equivOfDetNeZero ((fderiv ℝ (G : ℂ → ℂ) a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
        hAdet).toContinuousLinearEquiv, ?_⟩
    ext v
    simp
  choose eqv heqv using hcle
  have hfd : ∀ a : ℂ, HasFDerivAt (⇑G) ((eqv a : ℂ →L[ℝ] ℂ)) a := by
    intro a
    rw [heqv a]
    exact (hGC1.differentiable one_ne_zero a).hasFDerivAt
  exact G.contDiff_symm hfd hGC1

/-- Actual principal-solution straightening on the image domain,
with displacement uniform and linear in the coefficient bound.
The coefficient of the surgery is supplied, but the existence of
the straightening and its inverse regularity are conclusions. -/
theorem r81_actual_smooth_straighten {k R : ℝ} (hk0 : 0≤k) (hk : k<1) :
    ∃ L : ℝ, 0≤L ∧ ∀ (δ : ℝ), 0≤δ → δ≤k →
      ∀ (b : BeltramiCoeff) (g : ℂ → ℂ) (U : Set ℂ),
      eLpNormEssSup b.μ volume≤ENNReal.ofReal δ →
      (∀ z : ℂ,R<‖z‖ → b.μ z=0) →
      ContDiff ℝ ∞ b.μ → HasCompactSupport b.μ →
      (∀ z∈U,DifferentiableAt ℝ g z) →
      (∀ z∈U,‖b.μ z‖<1) →
      (∀ z∈U,dzbar g z=b.μ z*dz g z) →
      ∃ e : ℂ ≃ₜ ℂ,
        ContDiff ℝ 1 (e : ℂ → ℂ) ∧ ContDiff ℝ 1 (e.symm : ℂ → ℂ) ∧
        DifferentiableOn ℂ (fun w => g (e.symm w)) (e '' U) ∧
        (∀ z : ℂ,‖e z-z‖≤L*δ) := by
  obtain ⟨L,hL,hest⟩ := r81_principal_linear_displacement (R := R) hk0 hk
  refine ⟨L,hL,?_⟩
  intro δ hδ0 hδ b g U hb hsupp hsm hc hg hμ hgb
  obtain ⟨f,hf,hf1,hdet,hdz⟩ := exists_contDiffOne_principalSolution b hsm hc
  have hh : IsHomeomorph f := isHomeomorph_of_contDiffOne_principalSolution hf hf1 hdet
  let e : ℂ ≃ₜ ℂ := IsHomeomorph.homeomorph f hh
  have he : (e : ℂ → ℂ)=f := by
    funext z
    exact IsHomeomorph.homeomorph_apply f hh z
  have hd : ContDiff ℝ 1 (e : ℂ → ℂ) := by rw [he]; exact hf1
  have hdet' : ∀ z,0<(fderiv ℝ (e : ℂ → ℂ) z).det := by rw [he]; exact hdet
  have hi := r81_smooth_inverse e hd hdet'
  have hfb := r81_pointwise_beltrami hf hsm hf1
  refine ⟨e,hd,hi,?_,?_⟩
  · apply r59_surgery_straightening e g b.μ U
    · exact fun z hz => hd.differentiable one_ne_zero z
    · exact hg
    · exact fun z hz => hi.differentiable one_ne_zero (e z)
    · exact hμ
    · rw [he]; exact fun z hz => hdz z
    · rw [he]; exact fun z hz => hfb z
    · exact hgb
  · rw [he]
    exact hest δ hδ0 hδ b f hb hsupp hf

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r81_pointwise_beltrami
#print axioms NoWanderingDomains.r81_smooth_inverse
#print axioms NoWanderingDomains.r81_actual_smooth_straighten
