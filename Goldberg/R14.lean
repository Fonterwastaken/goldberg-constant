import Goldberg.R13
namespace Goldberg
noncomputable section

/-- Arithmetic core of the radius budget after quasiconformal straightening.
The distortion theorem is an external analytic premise. -/
theorem surgery_radius_budget (r factor : ℝ)
    (hr : 0 ≤ r) (hrmax : r ≤ (129/5000 : ℝ))
    (hf0 : 0 ≤ factor) (hf : factor ≤ (1007/1000 : ℝ)) :
    r*factor < (26/1000 : ℝ) := by
  calc
    r*factor ≤ (129/5000 : ℝ)*factor := mul_le_mul_of_nonneg_right hrmax hf0
    _ ≤ (129/5000 : ℝ)*(1007/1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hf (by norm_num)
    _ < (26/1000 : ℝ) := by norm_num

/-- A Lipschitz perturbation of norm <= 1/2500 has the required dilatation. -/
theorem surgery_dilatation_budget (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ (1/2500 : ℝ)) :
    (1+t)/(1-t) < (1001/1000 : ℝ) := by
  have hp : 0 < 1-t := by linarith
  apply (div_lt_iff₀ hp).2
  linarith

/-- Numerical cap for the Green-potential localization, for either label. -/
theorem surgery_height_budget (p l : ℝ)
    (hp : (157/50 : ℝ) ≤ p) (hl : l ≤ (33/4 : ℝ)) :
    (7/4 : ℝ)+3*l/p < 10 ∧ (7/2 : ℝ)+2*l/p < 10 := by
  have hp0 : 0 < p := by linarith
  have ha : 3*l < (10-(7/4 : ℝ))*p := by linarith
  have hb : 2*l < (10-(7/2 : ℝ))*p := by linarith
  have h1 := (div_lt_iff₀ hp0).2 ha
  have h2 := (div_lt_iff₀ hp0).2 hb
  constructor <;> linarith

end
end Goldberg
#print axioms Goldberg.surgery_radius_budget
#print axioms Goldberg.surgery_dilatation_budget
#print axioms Goldberg.surgery_height_budget
