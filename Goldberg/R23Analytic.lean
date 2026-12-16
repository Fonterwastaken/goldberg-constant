import Goldberg.R22Words

namespace Goldberg
noncomputable section
open scoped BigOperators

/-- A radius enclosure is strictly positive, because the two marked
fibres are nonempty and disjoint. -/
theorem enclosure_pos (c : Configuration) {r : ℝ} (h : c.Encloses r) :
    0 < r := by
  have hn := c.encloses_nonnegative h
  by_contra! hnr
  have hr : r = 0 := le_antisymm hnr hn
  obtain ⟨a,ha⟩ := c.zeros_nonempty
  obtain ⟨b,hb⟩ := c.ones_nonempty
  have hna := h.1 a ha
  have hnb := h.2 b hb
  rw [hr] at hna hnb
  have ea : a = 0 := norm_eq_zero.mp (le_antisymm hna (norm_nonneg _))
  have eb : b = 0 := norm_eq_zero.mp (le_antisymm hnb (norm_nonneg _))
  have h0 := ((c.zeros_spec a).1 ha).2
  have h1 := ((c.ones_spec b).1 hb).2
  rw [ea] at h0
  rw [eb] at h1
  exact zero_ne_one (h0.symm.trans h1)

/-- The actual configuration supplies the omission hypothesis for
the open annulus (no analytic premise is added). -/
theorem configuration_annulus_omits (c : Configuration) {r : ℝ}
    (h : c.Encloses r) (z : ℂ) (hz : r < ‖z‖) (hz1 : ‖z‖ < 1) :
    c.f z ≠ 0 ∧ c.f z ≠ 1 := by
  have hd : z ∈ disk := by simpa [disk, Metric.mem_ball, dist_zero_right] using hz1
  constructor
  · intro h0
    exact (not_le_of_gt hz) (h.1 z ((c.zeros_spec z).2 ⟨hd,h0⟩))
  · intro h1
    exact (not_le_of_gt hz) (h.2 z ((c.ones_spec z).2 ⟨hd,h1⟩))

theorem configuration_annulus_holomorphic (c : Configuration) (r : ℝ) :
    DifferentiableOn ℂ c.f {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
  apply c.holomorphic.mono
  intro z hz
  exact (show ‖z‖ < 1 from hz.2) |> fun h => by
    simpa [disk, Metric.mem_ball, dist_zero_right] using h

/-- Exact first-order correction estimate for the Neumann equation.
The analytic identification of the Beurling/Cauchy operators is
separate. No differentiability of a nonlinear solution family is needed
for this estimate. -/
theorem neumann_first_order {E : Type*} [NormedAddCommGroup E]
    (h m v : E) (q e : ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hfix : ‖h-m‖ ≤ q*‖h‖)
    (herr : ‖m-v‖ ≤ e) :
    ‖h‖ ≤ ‖m‖/(1-q) ∧ ‖h-v‖ ≤ q*(‖m‖/(1-q))+e := by
  have ht : ‖h‖ ≤ ‖h-m‖+‖m‖ := by
    calc
      ‖h‖ = ‖h-m+m‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hb : ‖h‖ ≤ ‖m‖/(1-q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq1)).2
    linarith
  refine ⟨hb, ?_⟩
  calc
    ‖h-v‖ = ‖(h-m)+(m-v)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖h-m‖+‖m-v‖ := norm_add_le _ _
    _ ≤ q*‖h‖+e := add_le_add hfix herr
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hb hq) (le_refl e)

/-- The nonnegative harmonic deficit bounds each Fourier coefficient.
The unit-modulus factor may be any measurable phase: no smoothness
or Fourier expansion is needed for this estimate. -/
theorem positive_fourier_bound (p : ℝ → ℝ) (phase : ℝ → ℂ)
    (hp : ∀ x ∈ Set.uIcc (0:ℝ) 1, 0 ≤ p x)
    (hphase : ∀ x ∈ Set.uIcc (0:ℝ) 1, ‖phase x‖=1) :
    ‖∫ x in (0:ℝ)..1, (p x:ℂ)*phase x‖ ≤ ∫ x in (0:ℝ)..1, p x := by
  calc
    _ ≤ ∫ x in (0:ℝ)..1, ‖(p x:ℂ)*phase x‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x hx
      change ‖(p x:ℂ)*phase x‖ = p x
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp x hx),
        hphase x hx, mul_one]

/-- Basic radius geometry in the Jensen comparison: the exact
pseudohyperbolic numerator identity. -/
theorem jensen_distance_identity (a b : ℂ) :
    ‖1-star a*b‖^2 - ‖b-a‖^2 = (1-‖a‖^2)*(1-‖b‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Uniform pseudohyperbolic distance bound for two points in the
radius-R disk. This is the geometric inequality used in Jensen. -/
theorem jensen_distance_bound (a b : ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hR1 : R < 1)
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖b-a‖ ≤ (2*R/(1+R^2))*‖1-star a*b‖ := by
  have ha2 := pow_le_pow_left₀ (norm_nonneg a) ha 2
  have hb2 := pow_le_pow_left₀ (norm_nonneg b) hb 2
  have hR2 : R^2 < 1 := by nlinarith
  have hprod : ‖a‖*‖b‖ ≤ R^2 := by
    simpa [pow_two] using mul_le_mul ha hb (norm_nonneg _) hR
  have hden : ‖1-star a*b‖ ≤ 1+R^2 := by
    have hh := norm_sub_le (1:ℂ) (star a*b)
    simp only [norm_one, norm_mul, norm_star] at hh
    linarith
  have hd2 := pow_le_pow_left₀ (norm_nonneg (1-star a*b)) hden 2
  have hmul : (1-R^2)^2 ≤ (1-‖a‖^2)*(1-‖b‖^2) := by
    rw [pow_two]
    exact mul_le_mul (by linarith only [ha2]) (by linarith only [hb2])
      (by linarith only [hR2]) (by linarith only [ha2,hR2])
  have hid := jensen_distance_identity a b
  have hA := mul_le_mul_of_nonneg_right hd2 (sq_nonneg (1-R^2))
  have hB := mul_le_mul_of_nonneg_right hmul (sq_nonneg (1+R^2))
  have hC : ‖b-a‖^2*(1+R^2)^2 ≤ (2*R)^2*‖1-star a*b‖^2 := by
    have hc : ‖b-a‖^2 = ‖1-star a*b‖^2-(1-‖a‖^2)*(1-‖b‖^2) := by linarith only [hid]
    rw [hc]
    nlinarith only [hA,hB]
  have hpos : 0 < 1+R^2 := by positivity
  have hs : ‖b-a‖*(1+R^2) ≤ 2*R*‖1-star a*b‖ := by
    have hl : 0 ≤ ‖b-a‖*(1+R^2) := by positivity
    have hr : 0 ≤ 2*R*‖1-star a*b‖ := by positivity
    have hs2 : (‖b-a‖*(1+R^2))^2 ≤ (2*R*‖1-star a*b‖)^2 := by
      simpa only [mul_pow] using hC
    nlinarith only [hs2,hl,hr]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hpos).2 hs

end
end Goldberg
#print axioms Goldberg.enclosure_pos
#print axioms Goldberg.configuration_annulus_omits
#print axioms Goldberg.configuration_annulus_holomorphic
#print axioms Goldberg.neumann_first_order
#print axioms Goldberg.positive_fourier_bound
#print axioms Goldberg.jensen_distance_identity
#print axioms Goldberg.jensen_distance_bound
