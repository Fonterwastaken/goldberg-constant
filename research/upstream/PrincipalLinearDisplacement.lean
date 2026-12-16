/-
Adapted from NoWanderingDomains.QC.MRMT.SmoothCase.Stability,
isPrincipalSolution_uniform_image_bound, revision 0a6497b0cc9ed39a6a705bf013449635894b56d0.
Copyright (c) 2026 Will (Ziang) Li. Apache-2.0.
The contraction data are chosen at k; a separate δ is used in the
Lᵖ datum, retaining linear dependence on the small coefficient.
-/
import NoWanderingDomains.QC.MRMT.SmoothCase.Stability

open MeasureTheory Complex Filter
open scoped ContDiff ENNReal NNReal Topology
namespace NoWanderingDomains

/-- Uniform linear displacement for actual compactly supported
principal solutions, with the constant independent of δ. -/
theorem r81_principal_linear_displacement {k R : ℝ}
    (hk0 : 0≤k) (hk : k<1) :
    ∃ L : ℝ, 0≤L ∧ ∀ (δ : ℝ), 0≤δ → δ≤k →
      ∀ (b : BeltramiCoeff) (f : ℂ → ℂ),
      eLpNormEssSup b.μ volume≤ENNReal.ofReal δ →
      (∀ z : ℂ,R<‖z‖ → b.μ z=0) →
      IsPrincipalSolution b f → ∀ z : ℂ, ‖f z-z‖≤L*δ := by
  classical
  -- ===== Uniform exponent data: `p₀ > 2`, CZ bound `C₀` with `k·C₀ < 1`. =====
  set ε : ℝ := (1 - k) / 2 with hε_def
  have hεpos : 0 < ε := by rw [hε_def]; linarith
  obtain ⟨p₀, hp2, hptop, C₀, hClt, hCb⟩ := beurling_opNorm_continuous ε hεpos
  have hC0 : 0 ≤ C₀ := hCb.1
  have hkC : k * C₀ < 1 := by
    have h1 : k * C₀ ≤ k * (1 + ε) := mul_le_mul_of_nonneg_left hClt.le hk0
    have h2 : k * (1 + ε) < 1 := by rw [hε_def]; nlinarith
    linarith
  have h1pos : 0 < 1 - k * C₀ := by linarith
  -- ===== The uniform `Lᵖ⁰` bound for the coefficients: `M = |B|^{1/p₀}·k`. =====
  set m : ℝ := max R 0 with hm_def
  set B : Set ℂ := Metric.closedBall (0 : ℂ) m with hB_def
  have hBmeas : MeasurableSet B := by rw [hB_def]; exact measurableSet_closedBall
  have hBfin : volume B ≠ ⊤ := by
    rw [hB_def]; exact (isCompact_closedBall _ _).measure_lt_top.ne
  have hBpowfin : volume B ^ p₀.toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hBfin
  obtain ⟨C₉, hC90, hC9⟩ := norm_cauchyTransform_le_of_memLp_support (R := R) hp2 hptop
  let L : ℝ := C₉ * ((1-k*C₀)⁻¹ * (volume B ^ p₀.toReal⁻¹).toReal)
  have hL : 0≤L := mul_nonneg hC90
    (mul_nonneg (inv_nonneg.2 h1pos.le) ENNReal.toReal_nonneg)
  refine ⟨L,hL,?_⟩
  intro δ hδ0 hδ b f hkbδ hsupp hf
  have hkb : eLpNormEssSup b.μ volume ≤ ENNReal.ofReal k :=
    hkbδ.trans (ENNReal.ofReal_le_ofReal hδ)
  let M : ℝ≥0∞ := volume B ^ p₀.toReal⁻¹ * ENNReal.ofReal δ
  have hMfin : M≠⊤ := ENNReal.mul_ne_top hBpowfin ENNReal.ofReal_ne_top
  let D : ℝ := (1-k*C₀)⁻¹*M.toReal
  -- The coefficient's essential bound is finite.
  have hμfin : eLpNormEssSup b.μ volume ≠ ⊤ :=
    (lt_of_le_of_lt hkb ENNReal.ofReal_lt_top).ne
  -- `b.μ ∈ Lᵖ⁰` with the quantitative bound `‖b.μ‖ₚ₀ ≤ M`.
  have hμLp : MemLp b.μ p₀ volume :=
    memLp_of_eLpNormEssSup_ne_top_of_support hptop b.measurable hμfin hsupp
  have hind : b.μ = B.indicator b.μ := by
    funext ζ
    by_cases hζ : ζ ∈ B
    · rw [Set.indicator_of_mem hζ]
    · rw [Set.indicator_of_notMem hζ]
      refine hsupp ζ ?_
      have hmζ : m < ‖ζ‖ := by
        simpa [hB_def, Metric.mem_closedBall, dist_zero_right, not_le] using hζ
      exact lt_of_le_of_lt (le_max_left R 0) hmζ
  have hae_k : ∀ᵐ z ∂volume, ‖b.μ z‖ ≤ δ := by
    filter_upwards [ae_le_eLpNormEssSup (f := b.μ) (μ := volume)] with z hz
    have h1 : ‖b.μ z‖ₑ ≤ ENNReal.ofReal δ := le_trans hz hkbδ
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ0] at h1
  have hμM : eLpNorm b.μ p₀ volume ≤ M := by
    calc eLpNorm b.μ p₀ volume = eLpNorm (B.indicator b.μ) p₀ volume := by rw [← hind]
      _ = eLpNorm b.μ p₀ (volume.restrict B) :=
          eLpNorm_indicator_eq_eLpNorm_restrict hBmeas
      _ ≤ (volume.restrict B) Set.univ ^ p₀.toReal⁻¹ * ENNReal.ofReal δ :=
          eLpNorm_le_of_ae_bound (ae_restrict_of_ae hae_k)
      _ = M := by rw [Measure.restrict_apply_univ]
                    rfl
  -- Contraction at `b`'s essential bound.
  have ht : (eLpNormEssSup b.μ volume).toReal ≤ k :=
    ENNReal.toReal_le_of_le_ofReal hk0 hkb
  have hcontr : (eLpNormEssSup b.μ volume).toReal * C₀ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht hC0) hkC
  -- Solve the fixed-point equation with datum `b.μ`.
  obtain ⟨h, hLp, haeeq, hbound⟩ :=
    exists_lp_fixedPoint_beltrami hp2 hptop b.measurable hμfin hCb hcontr hμLp
  -- The everywhere-defined representative, vanishing pointwise outside the ball.
  set h' : ℂ → ℂ := fun z => b.μ z * beurling h z + b.μ z with hh'_def
  have hh'ae : h' =ᵐ[volume] h := haeeq.symm
  have hh'Lp : MemLp h' p₀ volume := hLp.ae_eq haeeq
  have hh'supp : ∀ z : ℂ, R < ‖z‖ → h' z = 0 := by
    intro z hz
    simp only [hh'_def]
    rw [hsupp z hz, zero_mul, zero_add]
  -- `L²` memberships (finite-measure embedding on the support ball).
  have hL2h' : MemLp h' 2 volume := by
    have : IsFiniteMeasure (volume.restrict B) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_top_iff_ne_top.2 hBfin⟩
    have hind' : h' = B.indicator h' := by
      funext ζ
      by_cases hζ : ζ ∈ B
      · rw [Set.indicator_of_mem hζ]
      · rw [Set.indicator_of_notMem hζ]
        refine hh'supp ζ ?_
        have hmζ : m < ‖ζ‖ := by
          simpa [hB_def, Metric.mem_closedBall, dist_zero_right, not_le] using hζ
        exact lt_of_le_of_lt (le_max_left R 0) hmζ
    rw [hind']
    exact (memLp_indicator_iff_restrict hBmeas).2 ((hh'Lp.restrict B).mono_exponent hp2.le)
  have hL2h : MemLp h 2 volume := hL2h'.ae_eq hh'ae
  -- The fixed-point equation transfers to `h'`.
  have hSeq : beurling h =ᵐ[volume] beurling h' := beurling_congr_ae hL2h hL2h' haeeq
  have heq' : h' =ᵐ[volume] (fun z => b.μ z * beurling h' z + b.μ z) := by
    filter_upwards [hSeq] with z hz
    rw [← hz]
  -- `f = id + P h'` by uniqueness of the principal solution.
  have hf0 : IsPrincipalSolution b (fun z => z + cauchyTransform h' z) :=
    ⟨p₀, h', R, hp2, hptop, hh'Lp, hh'supp, heq', fun z => rfl⟩
  have hfeq : f = fun z => z + cauchyTransform h' z := isPrincipalSolution_unique hf hf0
  -- The uniform norm bound on the field: `‖h'‖ₚ₀ ≤ (1 − kC₀)⁻¹·M`.
  have hnorm' : eLpNorm h' p₀ volume = eLpNorm h p₀ volume := eLpNorm_congr_ae hh'ae
  have hinv : (1 - (eLpNormEssSup b.μ volume).toReal * C₀)⁻¹ ≤ (1 - k * C₀)⁻¹ := by
    rw [← one_div, ← one_div]
    refine one_div_le_one_div_of_le h1pos ?_
    have := mul_le_mul_of_nonneg_right ht hC0
    linarith
  have hchain : eLpNorm h p₀ volume ≤ ENNReal.ofReal ((1 - k * C₀)⁻¹) * M :=
    le_trans hbound (mul_le_mul' (ENNReal.ofReal_le_ofReal hinv) hμM)
  have htoReal : (eLpNorm h' p₀ volume).toReal ≤ D := by
    rw [hnorm']
    have h1 : (eLpNorm h p₀ volume).toReal
        ≤ (ENNReal.ofReal ((1 - k * C₀)⁻¹) * M).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMfin) hchain
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 h1pos.le)] at h1
    change _ ≤ (1-k*C₀)⁻¹*M.toReal
    exact h1
  intro z
  have hPz : ‖cauchyTransform h' z‖ ≤ C₉ * (eLpNorm h' p₀ volume).toReal :=
    hC9 h' hh'Lp hh'supp z
  have hd : D=(1-k*C₀)⁻¹*(volume B ^ p₀.toReal⁻¹).toReal*δ := by
    dsimp [D,M]
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hδ0]
    ring
  calc
    ‖f z-z‖ = ‖cauchyTransform h' z‖ := by rw [hfeq]; congr 1; ring
    _ ≤ C₉*D := hPz.trans (mul_le_mul_of_nonneg_left htoReal hC90)
    _ = L*δ := by rw [hd]; dsimp [L]; ring


end NoWanderingDomains

#print axioms NoWanderingDomains.r81_principal_linear_displacement
