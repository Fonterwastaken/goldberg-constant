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

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r82_reflection_factor_norm
#print axioms NoWanderingDomains.r82_reflection_factor_cancel
#print axioms NoWanderingDomains.r82_reflectCoeff_symm
#print axioms NoWanderingDomains.r82_reflectCoeff_bound
#print axioms NoWanderingDomains.r82_reflectCoeff_support
