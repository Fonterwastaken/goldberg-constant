/-
Adapted from NoWanderingDomains/QC/MRMT/NeumannSeries/PrincipalSolution.lean
Copyright (c) 2026 Will (Ziang) Li. Apache-2.0.
Pinned revision 0a6497b0cc9ed39a6a705bf013449635894b56d0.
Retain the fixed point norm estimate at one fixed exponent and support.
-/
import NoWanderingDomains.QC.MRMT.SmoothCase.Solution
import NoWanderingDomains.QC.MRMT.Existence

namespace NoWanderingDomains
open Complex Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

/-- Uniform displacement of the actual principal solution for
coefficients with a fixed support and a fixed contraction exponent.
Unlike a separate existence result for each parameter, the constant
here is chosen before the coefficient. -/
theorem r80_uniform_principal_lp (p : ℝ≥0∞) (hp : 2<p) (hp' : p≠⊤)
    (C R : ℝ) (hCb : IsCalderonZygmundBound beurling p C) :
    ∃ D : ℝ, 0≤D ∧ ∀ b : BeltramiCoeff,
      (∀ z : ℂ, R<‖z‖ → b.μ z=0) →
      (eLpNormEssSup b.μ volume).toReal*C≤1/2 →
      ∃ f : ℂ → ℂ, IsPrincipalSolution b f ∧
        ∀ z : ℂ,‖f z-z‖≤D*(eLpNorm b.μ p volume).toReal := by
  obtain ⟨C₀,hC₀0,hC₀⟩ := norm_cauchyTransform_le_of_memLp_support (R := R) hp hp'
  refine ⟨2*C₀,by positivity,?_⟩
  intro b hsupp hhalf
  have hcontr : (eLpNormEssSup b.μ volume).toReal*C<1 := by linarith
  have hμfin : eLpNormEssSup b.μ volume ≠ ⊤ := (lt_trans b.bound ENNReal.one_lt_top).ne
  -- The coefficient is `Lᵖ`.
  have hμLp : MemLp b.μ p volume :=
    memLp_of_eLpNormEssSup_ne_top_of_support hp' b.measurable hμfin hsupp
  -- The fixed point with datum `g = b.μ`.
  obtain ⟨h, hLp, haeeq, hbound⟩ :=
    exists_lp_fixedPoint_beltrami hp hp' b.measurable hμfin hCb hcontr hμLp
  -- The everywhere-defined representative, vanishing pointwise outside the ball.
  set h' : ℂ → ℂ := fun z => b.μ z * beurling h z + b.μ z with hh'_def
  have hh'ae : h' =ᵐ[volume] h := haeeq.symm
  have hh'Lp : MemLp h' p volume := hLp.ae_eq haeeq
  have hh'supp : ∀ z : ℂ, R < ‖z‖ → h' z = 0 := by
    intro z hz
    simp only [hh'_def]
    rw [hsupp z hz, zero_mul, zero_add]
  -- `L²` memberships (finite-measure embedding on the support ball).
  have hL2h' : MemLp h' 2 volume := by
    set m : ℝ := max R 0 with hm_def
    set B : Set ℂ := Metric.closedBall (0:ℂ) m with hB_def
    have hBmeas : MeasurableSet B := by rw [hB_def]; exact measurableSet_closedBall
    have : IsFiniteMeasure (volume.restrict B) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hind : h' = B.indicator h' := by
      funext ζ
      by_cases hζ : ζ ∈ B
      · rw [Set.indicator_of_mem hζ]
      · rw [Set.indicator_of_notMem hζ]
        refine hh'supp ζ ?_
        have hm : m < ‖ζ‖ := by
          simpa [hB_def, Metric.mem_closedBall, dist_zero_right, not_le] using hζ
        exact lt_of_le_of_lt (le_max_left R 0) hm
    rw [hind]
    exact (memLp_indicator_iff_restrict hBmeas).2 ((hh'Lp.restrict B).mono_exponent hp.le)
  have hL2h : MemLp h 2 volume := hL2h'.ae_eq hh'ae
  -- The fixed-point equation transfers to `h'`.
  have hSeq : beurling h =ᵐ[volume] beurling h' := beurling_congr_ae hL2h hL2h' haeeq
  have heq' : h' =ᵐ[volume] (fun z => b.μ z * beurling h' z + b.μ z) := by
    filter_upwards [hSeq] with z hz
    rw [← hz]
  have hh'bound : (eLpNorm h' p volume).toReal≤
      2*(eLpNorm b.μ p volume).toReal := by
    have hEq : eLpNorm h' p volume=eLpNorm h p volume :=
      eLpNorm_congr_ae hh'ae
    rw [hEq]
    have hfin : ENNReal.ofReal ((1-(eLpNormEssSup b.μ volume).toReal*C)⁻¹)*
        eLpNorm b.μ p volume≠⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμLp.2.ne
    have hreal := ENNReal.toReal_mono hfin hbound
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith :
      0≤1-(eLpNormEssSup b.μ volume).toReal*C))] at hreal
    have hh : (1-(eLpNormEssSup b.μ volume).toReal*C)⁻¹≤2 := by
      rw [← one_div]
      apply (div_le_iff₀ (by linarith : 0<1-(eLpNormEssSup b.μ volume).toReal*C)).2
      linarith
    exact hreal.trans (mul_le_mul_of_nonneg_right hh ENNReal.toReal_nonneg)
  refine ⟨fun z => z+cauchyTransform h' z,?_,?_⟩
  · exact ⟨p,h',R,hp,hp',hh'Lp,hh'supp,heq',fun z => rfl⟩
  · intro z
    rw [add_sub_cancel_left]
    calc
      _ ≤ C₀*(eLpNorm h' p volume).toReal := hC₀ h' hh'Lp hh'supp z
      _ ≤ C₀*(2*(eLpNorm b.μ p volume).toReal) :=
        mul_le_mul_of_nonneg_left hh'bound hC₀0
      _ = _ := by ring

/-- Use uniqueness to transfer the same quantitative estimate to
the smooth principal solution with nonvanishing complex derivative.
This avoids any parameter differentiability theorem for MRMT. -/
theorem r80_uniform_smooth_principal (p : ℝ≥0∞) (hp : 2<p) (hp' : p≠⊤)
    (C R : ℝ) (hCb : IsCalderonZygmundBound beurling p C) :
    ∃ D : ℝ, 0≤D ∧ ∀ b : BeltramiCoeff,
      (∀ z : ℂ, R<‖z‖ → b.μ z=0) →
      (eLpNormEssSup b.μ volume).toReal*C≤1/2 →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b.μ → HasCompactSupport b.μ →
      ∃ f : ℂ → ℂ, IsPrincipalSolution b f ∧ ContDiff ℝ 1 f ∧
        (∀ z : ℂ,0<(fderiv ℝ f z).det) ∧ (∀ z : ℂ,dz f z≠0) ∧
        (∀ z : ℂ,‖f z-z‖≤D*(eLpNorm b.μ p volume).toReal) := by
  obtain ⟨D,hD,huni⟩ := r80_uniform_principal_lp p hp hp' C R hCb
  refine ⟨D,hD,?_⟩
  intro b hsupp hhalf hs hc
  obtain ⟨F,hF,hbound⟩ := huni b hsupp hhalf
  obtain ⟨G,hG,hGd,hdet,hdz⟩ := exists_contDiffOne_principalSolution b hs hc
  have he : G=F := isPrincipalSolution_unique hG hF
  exact ⟨G,hG,hGd,hdet,hdz,by rw [he]; exact hbound⟩

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r80_uniform_principal_lp
#print axioms NoWanderingDomains.r80_uniform_smooth_principal
