import R90CauchyProjection
import Goldberg.R100QuadraticBudget

namespace NoWanderingDomains
open Complex Metric Set
open scoped BigOperators
noncomputable section

/-- Direct positive monomial projection. No Laurent coefficient recurrence
and no finite-tail estimate are used. -/
theorem r101_positive_monomial (s : ℝ) (w : ℂ) (k : ℕ)
    (hw : w∈ball (0:ℂ) 1) :
    Real.circleAverage (fun z => r90_kernel s w z*z^(k+1)) 0 1 =
      (s:ℂ)*((k+1:ℕ):ℂ)*w^k := by
  let L : ℂ → ℂ := fun z => z^(k+1)
  let N : ℂ → ℂ := fun _ => 0
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  have hN : Differentiable ℂ N := by unfold N; fun_prop
  have hder : deriv L w= ((k+1:ℕ):ℂ)*w^k := by
    unfold L
    simpa using (hasDerivAt_pow (k+1) w).deriv
  have h := r90_log_derivative_projection L L N hL.differentiableOn
    hN.differentiableOn hL.continuous.continuousOn
    (fun z _ => by simp [N]) s w hw
  change Real.circleAverage (fun z => r90_kernel s w z*z^(k+1)) 0 1 = (s:ℂ)*deriv L w at h
  rw [hder] at h
  simpa only [mul_assoc] using h

/-- Negative modes and the constant mode vanish, including at w=0. -/
theorem r101_nonpositive_monomial (s : ℝ) (w : ℂ) (k : ℕ)
    (hw : w∈ball (0:ℂ) 1) :
    Real.circleAverage (fun z => r90_kernel s w z*(z⁻¹)^k) 0 1=0 := by
  let L : ℂ → ℂ := fun _ => 0
  let N : ℂ → ℂ := fun z => z^k
  let g : ℂ → ℂ := fun z => (z⁻¹)^k
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  have hN : Differentiable ℂ N := by unfold N; fun_prop
  have hg : ContinuousOn g (sphere (0:ℂ) 1) := by
    apply hN.continuous.comp_continuousOn
    apply continuousOn_id.inv₀
    intro z hz
    change z≠0
    have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
    exact norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have h := r90_log_derivative_projection g L N hL.differentiableOn
    hN.differentiableOn hg (fun z _ => by simp [g,L,N]) s w hw
  simpa [g,L] using h

/-- The positive-mode norm bound used by R100, now directly from
the kernel identity and the actual source scale. -/
theorem r101_positive_weight (s R : ℝ) (w : ℂ) (k : ℕ)
    (hs : 0≤s) (hsR : s≤R) (hw : ‖w‖≤R) (hR : R<1) :
    ‖Real.circleAverage (fun z => r90_kernel s w z*z^(k+1)) 0 1‖≤
      ((k+1:ℕ):ℝ)*R^(k+1) := by
  have hR0 := hs.trans hsR
  have hw' : w∈ball (0:ℂ) 1 := by
    simpa [mem_ball,dist_zero_right] using hw.trans_lt hR
  rw [r101_positive_monomial s w k hw',norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hs,Complex.norm_natCast,norm_pow,pow_succ]
  have hpow := pow_le_pow_left₀ (norm_nonneg w) hw k
  have hprod := mul_le_mul hsR hpow (pow_nonneg (norm_nonneg w) _) hR0
  have hh := mul_le_mul_of_nonneg_left hprod
    (show 0≤((k+1:ℕ):ℝ) by positivity)
  nlinarith only [hh]

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r101_positive_monomial
#print axioms NoWanderingDomains.r101_nonpositive_monomial
#print axioms NoWanderingDomains.r101_positive_weight
