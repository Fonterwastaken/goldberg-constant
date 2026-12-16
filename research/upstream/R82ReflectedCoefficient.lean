import DiskReflectionCorrection

namespace NoWanderingDomains
open Complex Metric Set Filter MeasureTheory
open scoped ComplexConjugate Topology ContDiff ENNReal NNReal
noncomputable section

/-- Extend an actual coefficient inside the disk by circle reflection.
At the origin the formula is the interior coefficient, and outside
the circle it is the standard reflected Beltrami coefficient. -/
def r82_reflectCoeff (μ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖≤1 then μ z else (z/conj z)^2*conj (μ (r81_J z))

theorem r82_reflection_factor_norm (z : ℂ) (hz : z≠0) :
    ‖(z/conj z)^2‖=1 := by
  rw [norm_pow,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hz),one_pow]

theorem r82_reflection_factor_cancel (z : ℂ) (hz : z≠0) :
    (z/conj z)^2*conj ((r81_J z/conj (r81_J z))^2)=1 := by
  have hc : conj z≠0 := by simpa using hz
  have hj : r81_J z=(conj z)⁻¹ := by simp [r81_J,map_inv₀]
  have h1 : conj (r81_J z)=z⁻¹ := by simp [r81_J]
  have h2 : conj (r81_J z/conj (r81_J z))=conj z/z := by
    rw [map_div₀,Complex.conj_conj,hj,h1]
    field_simp [hz,hc] <;> ring
  rw [map_pow,h2]
  field_simp [hz,hc] <;> ring

/-- Symmetry of the extension follows pointwise, including at the
circle, where the original coefficient vanishes. -/
theorem r82_reflectCoeff_symm (μ : ℂ → ℂ)
    (hc : ∀ z,‖z‖=1 → μ z=0) (z : ℂ) (hz : z≠0) :
    r82_reflectCoeff μ z=(z/conj z)^2*conj (r82_reflectCoeff μ (r81_J z)) := by
  have hn : 0<‖z‖ := norm_pos_iff.mpr hz
  rcases lt_trichotomy ‖z‖ 1 with hlt|heq|hgt
  · have hj : 1<‖r81_J z‖ := by
      rw [r81_J_norm]
      exact (one_lt_inv₀ hn).2 hlt
    rw [r82_reflectCoeff,if_pos hlt.le,r82_reflectCoeff,if_neg (not_le_of_gt hj),
      r81_J_involution, map_mul,Complex.conj_conj,← mul_assoc,
      r82_reflection_factor_cancel z hz,one_mul]
  · have hj : ‖r81_J z‖=1 := by rw [r81_J_norm,heq,inv_one]
    rw [r82_reflectCoeff,if_pos heq.le,r82_reflectCoeff,if_pos hj.le,
      hc z heq,hc _ hj,map_zero,mul_zero]
  · have hj : ‖r81_J z‖<1 := by
      rw [r81_J_norm]
      exact (inv_lt_one₀ hn).2 hgt
    rw [r82_reflectCoeff,if_neg (not_le_of_gt hgt),r82_reflectCoeff,if_pos hj.le]

/-- Reflection does not increase the pointwise small-coefficient
bound. The bound is uniform over the entire plane. -/
theorem r82_reflectCoeff_bound (μ : ℂ → ℂ) (δ : ℝ)
    (h : ∀ z,‖μ z‖≤δ) (z : ℂ) : ‖r82_reflectCoeff μ z‖≤δ := by
  unfold r82_reflectCoeff
  split_ifs with hz
  · exact h z
  · have hz0 : z≠0 := by
      intro he
      simp [he] at hz
    rw [norm_mul,r82_reflection_factor_norm z hz0,Complex.norm_conj,one_mul]
    exact h _

/-- If the original perturbation is supported in a compact annulus
strictly inside the disk, the reflected perturbation has one fixed
compact support radius, independent of the perturbation parameter. -/
theorem r82_reflectCoeff_support (μ : ℂ → ℂ) (a b : ℝ)
    (ha : 0<a) (hb : b<1)
    (h : ∀ z, ‖z‖<a ∨ b<‖z‖ → μ z=0) :
    ∀ z, max 1 a⁻¹<‖z‖ → r82_reflectCoeff μ z=0 := by
  intro z hz
  have hz1 : 1<‖z‖ := (le_max_left _ _).trans_lt hz
  have hn : 0<‖z‖ := zero_lt_one.trans hz1
  have hz2 : a⁻¹<‖z‖ := (le_max_right _ _).trans_lt hz
  have hj : ‖r81_J z‖<a := by
    rw [r81_J_norm]
    have hh := (inv_lt_inv₀ hn (inv_pos.mpr ha)).2 hz2
    simpa only [inv_inv] using hh
  rw [r82_reflectCoeff,if_neg (not_le_of_gt hz1),h _ (Or.inl hj),map_zero,mul_zero]

/-- The extension is smooth at the seam because the input vanishes
on a whole annular neighborhood, rather than only on the circle. -/
theorem r82_reflectCoeff_smooth (μ : ℂ → ℂ) (b : ℝ)
    (hb : b<1) (hμ : ContDiff ℝ ∞ μ)
    (hzero : ∀ z,b<‖z‖ → μ z=0) :
    ContDiff ℝ ∞ (r82_reflectCoeff μ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  rcases lt_trichotomy ‖z‖ 1 with hlt|heq|hgt
  · have hh : ∀ᶠ w in 𝓝 z,‖w‖<1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
    apply hμ.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hh] with w hw
    exact if_pos hw.le
  · have hz : z≠0 := by
      intro he
      simp [he] at heq
    have hc : ContinuousAt r81_J z := (r81_J_real_diff z hz).continuousAt
    have hj : ‖r81_J z‖=1 := by rw [r81_J_norm,heq,inv_one]
    have h1 : ∀ᶠ w in 𝓝 z,b<‖w‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (by rw [heq]; exact hb)
    have h2 : ∀ᶠ w in 𝓝 z,b<‖r81_J w‖ :=
      hc.tendsto ((isOpen_lt continuous_const continuous_norm).mem_nhds
        (by rw [hj]; exact hb))
    apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℂ => (0:ℂ))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [h1,h2] with w hw hw'
    unfold r82_reflectCoeff
    split_ifs
    · exact hzero w hw
    · rw [hzero _ hw',map_zero,mul_zero]
  · have hz : z≠0 := by
      intro he
      simp [he] at hgt
    have hc : conj z≠0 := by simpa using hz
    have hconj : ContDiff ℝ ∞ (fun w : ℂ => conj w) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff
    have hj : ContDiffAt ℝ ∞ r81_J z := by
      have hh : ContDiffAt ℝ ∞ (fun w : ℂ => w⁻¹) z := by
        fun_prop
      exact hconj.contDiffAt.comp z hh
    have hratio : ContDiffAt ℝ ∞ (fun w : ℂ => w/conj w) z :=
      contDiffAt_id.div hconj.contDiffAt hc
    have hinner : ContDiffAt ℝ ∞ (fun w => μ (r81_J w)) z :=
      hμ.contDiffAt.comp z hj
    have houter : ContDiffAt ℝ ∞ (fun w => (w/conj w)^2*conj (μ (r81_J w))) z :=
      (hratio.pow 2).mul (hconj.contDiffAt.comp z hinner)
    apply houter.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
    exact if_neg (not_le_of_gt hw)

/-- Construct a genuine global BeltramiCoeff with its smoothness,
compact support, quantitative bound and reflection identity. -/
theorem r82_actual_reflected_coeff (μ : ℂ → ℂ) (a b δ : ℝ)
    (ha : 0<a) (hb : b<1) (hδ : δ<1)
    (hμ : ContDiff ℝ ∞ μ)
    (hzero : ∀ z,‖z‖<a ∨ b<‖z‖ → μ z=0)
    (hbound : ∀ z,‖μ z‖≤δ) :
    ∃ B : BeltramiCoeff,
      (∀ z,‖z‖≤1 → B.μ z=μ z) ∧
      ContDiff ℝ ∞ B.μ ∧ HasCompactSupport B.μ ∧
      (∀ z,max 1 a⁻¹<‖z‖ → B.μ z=0) ∧
      eLpNormEssSup B.μ volume≤ENNReal.ofReal δ ∧
      (∀ z,‖B.μ z‖<1) ∧
      (∀ z≠0,B.μ z=(z/conj z)^2*conj (B.μ (r81_J z))) := by
  let ν := r82_reflectCoeff μ
  have hs : ContDiff ℝ ∞ ν :=
    r82_reflectCoeff_smooth μ b hb hμ (fun z hz => hzero z (Or.inr hz))
  have hsup := r82_reflectCoeff_support μ a b ha hb hzero
  have he : eLpNormEssSup ν volume≤ENNReal.ofReal δ :=
    eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (r82_reflectCoeff_bound μ δ hbound))
  let B : BeltramiCoeff := ⟨ν,hs.continuous.measurable,
    he.trans_lt (ENNReal.ofReal_lt_one.mpr hδ)⟩
  have hcompact : HasCompactSupport ν := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) (max 1 a⁻¹))
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    by_contra! hbad
    exact hz (hsup z hbad)
  refine ⟨B,?_,hs,hcompact,hsup,he,?_,?_⟩
  · intro z hz
    exact if_pos hz
  · intro z
    exact (r82_reflectCoeff_bound μ δ hbound z).trans_lt hδ
  · exact r82_reflectCoeff_symm μ (fun z hz => hzero z (Or.inr (by rw [hz]; exact hb)))


/-- Actual normalized straightening of a smooth surgery with an
interior annular coefficient. The global symmetric BeltramiCoeff
and disk-preserving straightening map are constructed, not inputs. -/
theorem r82_straighten_interior {k a b : ℝ} (hk0 : 0≤k) (hk : k<1)
    (ha : 0<a) (hb : b<1) :
    ∃ L : ℝ, 0≤L ∧ ∀ (δ : ℝ), 0≤δ → δ≤k → L*δ≤1/4 →
      ∀ (μ g : ℂ → ℂ), ContDiff ℝ ∞ μ →
      (∀ z,‖z‖<a ∨ b<‖z‖ → μ z=0) →
      (∀ z,‖μ z‖≤δ) →
      (∀ z∈ball (0:ℂ) 1,DifferentiableAt ℝ g z) →
      (∀ z∈ball (0:ℂ) 1,dzbar g z=μ z*dz g z) →
      ∃ e : ℂ ≃ₜ ℂ,
        e 0=0 ∧ e 1=1 ∧
        (∀ z,‖e z‖<1 ↔ ‖z‖<1) ∧
        (∀ z,DifferentiableAt ℝ e z) ∧
        (∀ z,DifferentiableAt ℝ e.symm z) ∧
        (∀ z,dz e z≠0) ∧
        (∀ z∈ball (0:ℂ) 1,dzbar e z=μ z*dz e z) ∧
        DifferentiableOn ℂ (fun w => g (e.symm w)) (ball (0:ℂ) 1) ∧
        (∀ z,‖z‖≤1 → ‖e z-z‖≤8*(L*δ)) := by
  obtain ⟨L,hL,hest⟩ := r81_actual_disk_straightening (R := max 1 a⁻¹) hk0 hk
  refine ⟨L,hL,?_⟩
  intro δ hδ0 hδ hsmall μ g hμ hzero hbound hg hgb
  obtain ⟨B,hB,hs,hc,hsupp,he,hsmallB,hsym⟩ :=
    r82_actual_reflected_coeff μ a b δ ha hb (hδ.trans_lt hk) hμ hzero hbound
  have hb' (z : ℂ) (hz : z∈ball (0:ℂ) 1) : B.μ z=μ z := by
    apply hB
    rw [mem_ball,dist_zero_right] at hz
    exact hz.le
  have hgB (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
      dzbar g z=B.μ z*dz g z := by rw [hb' z hz]; exact hgb z hz
  obtain ⟨e,h0,h1,hdisk,hed,heid,hdz,hbel,hhol,hdisp⟩ :=
    hest δ hδ0 hδ hsmall B g he hsupp hs hc hsmallB hsym hg hgB
  refine ⟨e,h0,h1,hdisk,hed,heid,hdz,?_,hhol,hdisp⟩
  intro z hz
  rw [← hb' z hz]
  exact hbel z


end
end NoWanderingDomains

#print axioms NoWanderingDomains.r82_reflection_factor_norm
#print axioms NoWanderingDomains.r82_reflection_factor_cancel
#print axioms NoWanderingDomains.r82_reflectCoeff_symm
#print axioms NoWanderingDomains.r82_reflectCoeff_bound
#print axioms NoWanderingDomains.r82_reflectCoeff_support

#print axioms NoWanderingDomains.r82_reflectCoeff_smooth
#print axioms NoWanderingDomains.r82_actual_reflected_coeff

#print axioms NoWanderingDomains.r82_straighten_interior
