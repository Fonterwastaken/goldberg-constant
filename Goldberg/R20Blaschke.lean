import Goldberg.R19Complex

namespace Goldberg
noncomputable section

/-- The factor left after removing t² in the stationary Blaschke equation.
The input is the removable quotient equation, so this also applies at t=0. -/
theorem r20_blaschke_factor (r : ℝ) (a t : ℂ) :
    (t-a)*(1-(r:ℂ)^2*star a*t) -
      (r:ℂ)^4*((r:ℂ)^2*t-a)*(1-star a*t) =
    (1-(r:ℂ)^4)*(-(r:ℂ)^2*star a*t^2+
      (stationaryC r (‖a‖^2):ℂ)*t-a) := by
  have ha : star a*a = ((‖a‖^2:ℝ):ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hc : (stationaryC r (‖a‖^2):ℂ) =
      (1+(r:ℂ)^2+(r:ℂ)^4+(r:ℂ)^2*(star a*a))/(1+(r:ℂ)^2) := by
    rw [ha]
    unfold stationaryC
    push_cast
    ring
  rw [hc]
  have hn : (1+(r:ℂ)^2) ≠ 0 := by
    have hh : (1+r^2:ℝ) ≠ 0 := by positivity
    exact_mod_cast hh
  field_simp [hn]
  <;> ring

theorem r20_stationary_of_cancelled_blaschke (r : ℝ) (a t : ℂ)
    (hr : 0 < r) (hr' : r ≤ (51/2000:ℝ))
    (h : (t-a)*(1-(r:ℂ)^2*star a*t) -
      (r:ℂ)^4*((r:ℂ)^2*t-a)*(1-star a*t) = 0) :
    -(r:ℂ)^2*star a*t^2+(stationaryC r (‖a‖^2):ℂ)*t-a=0 := by
  rw [r20_blaschke_factor] at h
  have hn : (1-(r:ℂ)^4) ≠ 0 := by
    have hpow : r^4 ≤ (51/2000:ℝ)^4 := pow_le_pow_left₀ hr.le hr' 4
    have hh : (1-r^4:ℝ) ≠ 0 := by
      apply ne_of_gt
      linarith
    exact_mod_cast hh
  exact (mul_eq_zero.mp h).resolve_left hn

/-- The normalized reciprocal contradiction now follows directly from
the cancelled Blaschke equation, without assuming the stationary shift. -/
theorem r20_blaschke_inverse_gap (r : ℝ) (u v t : ℂ)
    (hr : 0 < r) (hr' : r ≤ (51/2000:ℝ))
    (hu : ‖u‖=1) (hv : ‖v‖=1) (ha : ‖1+u+v‖<1) (ht : ‖t‖<1)
    (h : let a := 1+u+v
         (t-a)*(1-(r:ℂ)^2*star a*t) -
          (r:ℂ)^4*((r:ℂ)^2*t-a)*(1-star a*t)=0) :
    (99/100:ℝ)<‖(t-u)⁻¹+(t-v)⁻¹‖ := by
  dsimp only at h
  have hq := r20_stationary_of_cancelled_blaschke r (1+u+v) t hr hr' h
  obtain ⟨e,he,he',hshift⟩ :=
    r19_complex_stationary_shift r (1+u+v) t hr hr' ha ht hq
  have hd : t-u=1+v-(e:ℂ)*(1+u+v) := by
    rw [hshift]
    push_cast
    ring
  have hf : t-v=1+u-(e:ℂ)*(1+u+v) := by
    rw [hshift]
    push_cast
    ring
  rw [hd,hf,add_comm]
  exact r17_collision_normalized u v e hu hv ha he he'

end
end Goldberg
#print axioms Goldberg.r20_blaschke_factor
#print axioms Goldberg.r20_stationary_of_cancelled_blaschke
#print axioms Goldberg.r20_blaschke_inverse_gap
