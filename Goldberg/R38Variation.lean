import Goldberg.R23Weights

namespace Goldberg
noncomputable section
open scoped Topology BigOperators
open Filter Set

/-- At a finite radius minimizer, realized differentiable radial
curves cannot decrease all active radii. Inactive marks are handled
by continuity, without a common separation hypothesis. -/
theorem r38_no_descent {ι : Type*} [Fintype ι]
    (p : ℝ → ι → ℝ) (v : ι → ℝ) (R : ℝ)
    (h0 : ∀ i, p 0 i ≤ R)
    (hd : ∀ i, HasDerivAt (fun t => p t i) (v i) 0)
    (hmin : ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ ∀ i, p t i < R) :
    ¬ ∀ i, p 0 i = R → v i < 0 := by
  intro hv
  have he (i : ι) : ∀ᶠ t : ℝ in 𝓝[>] 0, p t i < R := by
    rcases (h0 i).lt_or_eq with hlt | heq
    · have hcont := (hd i).continuousAt.tendsto
      have hh : ∀ᶠ t : ℝ in 𝓝 0, p t i < R := hcont (Iio_mem_nhds hlt)
      exact hh.filter_mono nhdsWithin_le_nhds
    · have hlim := (hd i).tendsto_slope_zero_right
      have hh := hlim (Iio_mem_nhds (hv i heq))
      have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
      filter_upwards [hh,ht] with t hs ht
      change t⁻¹ • (p (0+t) i-p 0 i)<0 at hs
      rw [zero_add,smul_eq_mul,heq] at hs
      have hdiff : p t i-R<0 := neg_of_mul_neg_right hs (inv_nonneg.mpr ht.le)
      linarith
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, p t i<R :=
    Filter.eventually_all.mpr he
  have hfalse : ∀ᶠ t : ℝ in 𝓝[>] 0, False := by
    filter_upwards [hall,hmin] with t h1 h2
    exact h2 h1
  exact hfalse.exists.choose_spec

/-- A pointwise first-order estimate for the actual surgery quotient
mu_t=t*A/(1+t*B). The constants are uniform on the transition annulus. -/
theorem r38_surgery_quotient (t A B : ℂ) (h : ‖t*B‖≤(1/2:ℝ)) :
    ‖t*A/(1+t*B)‖ ≤ 2*‖t‖*‖A‖ ∧
    ‖t*A/(1+t*B)-t*A‖ ≤ 2*‖t‖^2*‖A‖*‖B‖ := by
  have hd : (1/2:ℝ)≤‖1+t*B‖ := by
    have hh := norm_sub_le (1+t*B) (t*B)
    rw [add_sub_cancel_right,norm_one] at hh
    linarith
  have hp : 0<‖1+t*B‖ := by linarith
  have hn : 1+t*B≠0 := norm_pos_iff.mp hp
  constructor
  · rw [norm_div,norm_mul]
    apply (div_le_iff₀ hp).2
    have hh := mul_le_mul_of_nonneg_left hd
      (show 0≤2*‖t‖*‖A‖ by positivity)
    nlinarith only [hh]
  · have he : t*A/(1+t*B)-t*A = -(t^2*A*B)/(1+t*B) := by
      field_simp [hn]
      <;> ring
    rw [he,norm_div,norm_neg,norm_mul,norm_mul,norm_pow]
    apply (div_le_iff₀ hp).2
    have hh := mul_le_mul_of_nonneg_left hd
      (show 0≤2*‖t‖^2*‖A‖*‖B‖ by positivity)
    nlinarith only [hh]

end
end Goldberg
#print axioms Goldberg.r38_no_descent
#print axioms Goldberg.r38_surgery_quotient
