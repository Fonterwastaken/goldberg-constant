import Goldberg.R17Collision

namespace Goldberg
noncomputable section

theorem r16_critical_log_algebra (x y h k : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hh : h ≠ 0)
    (hc : (x+y)*h+x*y*k = 0) :
    k/h = -(1/x+1/y) := by
  field_simp [hx, hy, hh]
  linear_combination hc

theorem r16_critical_product (H : ℂ → ℂ) (a b d : ℂ)
    (hH : DifferentiableAt ℂ H d)
    (hc : deriv (fun z : ℂ => (z-a)*(z-b)*H z) d = 0) :
    ((d-a)+(d-b))*H d + (d-a)*(d-b)*deriv H d = 0 := by
  have ha : HasDerivAt (fun z : ℂ => z-a) 1 d :=
    (hasDerivAt_id d).sub_const a
  have hb : HasDerivAt (fun z : ℂ => z-b) 1 d :=
    (hasDerivAt_id d).sub_const b
  have h := ((ha.mul hb).mul hH.hasDerivAt).deriv
  change deriv (fun z : ℂ => (z-a)*(z-b)*H z) d =
    (1*(d-b)+(d-a)*1)*H d+((d-a)*(d-b))*deriv H d at h
  rw [hc] at h
  calc
    _ = (1*(d-b)+(d-a)*1)*H d + ((d-a)*(d-b))*deriv H d := by ring
    _ = 0 := h.symm

theorem r15_power_sum (a b : ℂ) (n : ℕ) :
    a^(n+2)+b^(n+2) = (a+b)*(a^(n+1)+b^(n+1))-a*b*(a^n+b^n) := by
  simp only [pow_succ]
  ring

theorem r16_collision_constants :
    (51/2000:ℝ)^4/(1-2*(51/2000:ℝ)^2) < 1/1000000 ∧
    (99/100:ℝ) < 1-8*(1/100000:ℝ)/(1-1/100000) ∧
    (99/100:ℝ) < 4/(1+1/100000:ℝ)-2/(1-1/100000:ℝ) ∧
    (99/100:ℝ) < 1/(1+1/100000:ℝ)^2 := by norm_num

/-- The analytic first-variation theorem must supply these normalized data.
The inverse estimate itself is now proved separately in R17Collision. -/
structure G1StationaryData where
  conf : Configuration
  r : ℝ
  a : ℂ
  b : ℂ
  d : ℂ
  H : ℂ → ℂ
  profile : G1 conf
  enclosure : conf.Encloses r
  radius_pos : 0 < r
  critical_in_radius : ‖d‖ ≤ r
  factorization : ∀ z ∈ disk, conf.f z = (z-a)*(z-b)*H z
  H_diff : DifferentiableAt ℂ H d
  H_ne : H d ≠ 0
  da_ne : d-a ≠ 0
  db_ne : d-b ≠ 0
  critical : deriv (fun z : ℂ => (z-a)*(z-b)*H z) d = 0
  normalized : ∃ u v : ℂ, ∃ e : ℝ,
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖1+u+v‖ < 1 ∧ 0 ≤ e ∧
    e ≤ (1/1000000 : ℝ)*(1-‖1+u+v‖^2) ∧
    d-a = (r:ℂ)*(1+u-(e:ℂ)*(1+u+v)) ∧
    d-b = (r:ℂ)*(1+v-(e:ℂ)*(1+u+v))

theorem G1StationaryData.stationary_gap (w : G1StationaryData) :
    (99/100 : ℝ) < w.r * ‖1/(w.d-w.a)+1/(w.d-w.b)‖ := by
  obtain ⟨u,v,e,hu,hv,ha,he,he',hda,hdb⟩ := w.normalized
  have h := r17_collision_normalized u v e hu hv ha he he'
  have hr : (w.r:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt w.radius_pos
  have hdu : 1+u-(e:ℂ)*(1+u+v) ≠ 0 := by
    intro hz
    apply w.da_ne
    rw [hda,hz,mul_zero]
  have hdv : 1+v-(e:ℂ)*(1+u+v) ≠ 0 := by
    intro hz
    apply w.db_ne
    rw [hdb,hz,mul_zero]
  have hh : (w.r:ℂ)*(1/(w.d-w.a)+1/(w.d-w.b)) =
      (1+u-(e:ℂ)*(1+u+v))⁻¹+(1+v-(e:ℂ)*(1+u+v))⁻¹ := by
    rw [hda,hdb]
    field_simp [hr,hdu,hdv]
    <;> ring
  have hn := congrArg (fun z : ℂ => ‖z‖) hh
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos w.radius_pos] at hn
  rwa [← hn] at h

/-- These remain explicit, unproved-in-Lean analytic obligations. -/
structure G1AnalyticInputs : Prop where
  stationary : ∀ c : Configuration, ∀ r : ℝ, G1 c → SmallCounterexample c r →
    ∃ w : G1StationaryData, w.r < μ
  fourier : ∀ w : G1StationaryData, w.r ≤ (51/2000 : ℝ) →
    (51/2000 : ℝ) * ‖deriv w.H w.d / w.H w.d‖ < (3/5 : ℝ)

theorem r17_g1_of_analytic_inputs (hm : μ < (51/2000 : ℝ))
    (h : G1AnalyticInputs) : BoundG1 := by
  intro c hc r hr
  by_contra hn
  obtain ⟨w, hw⟩ := h.stationary c r hc ⟨hr, lt_of_not_ge hn⟩
  have hR : w.r ≤ (51/2000 : ℝ) := le_of_lt (hw.trans hm)
  have hp := r16_critical_product w.H w.a w.b w.d w.H_diff w.critical
  have he := r16_critical_log_algebra (w.d-w.a) (w.d-w.b) (w.H w.d)
    (deriv w.H w.d) w.da_ne w.db_ne w.H_ne hp
  have heq : ‖deriv w.H w.d / w.H w.d‖ = ‖1/(w.d-w.a)+1/(w.d-w.b)‖ := by
    rw [he, norm_neg]
  have hl := w.stationary_gap
  rw [← heq] at hl
  have hh := mul_le_mul_of_nonneg_right hR (norm_nonneg (deriv w.H w.d / w.H w.d))
  have hu := h.fourier w hR
  linarith only [hl, hh, hu]

/-- Conditional global assembly: not an unconditional proof. -/
theorem r17_goldberg_of_analytic_inputs (hred : ReductionInputs)
    (hm : μ < (51/2000 : ℝ))
    (h8 : ∀ c : Configuration, c.m = 3 → c.n = 2 →
      ∀ r : ℝ, c.Encloses r → (51/2000 : ℝ) < r)
    (h1 : G1AnalyticInputs) : A₂ = μ := by
  exact (goldberg_iff_residual hred).2
    ⟨r17_g1_of_analytic_inputs hm h1, r14d_g8_of_exclusion hm h8⟩

end
end Goldberg
#print axioms Goldberg.r16_critical_log_algebra
#print axioms Goldberg.r16_critical_product
#print axioms Goldberg.r15_power_sum
#print axioms Goldberg.r16_collision_constants
#print axioms Goldberg.G1StationaryData.stationary_gap
#print axioms Goldberg.r17_g1_of_analytic_inputs
#print axioms Goldberg.r17_goldberg_of_analytic_inputs
