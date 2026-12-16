import ModularOrbit
import Goldberg.R49ThetaEnvelope

namespace NoWanderingDomains
open Complex Set Matrix Goldberg
open scoped MatrixGroups BigOperators
noncomputable section

theorem r51_q_norm (τ : ℂ) :
    ‖goldbergQ τ‖ = Real.exp (-Real.pi*τ.im) := by
  unfold goldbergQ
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

/-- Fundamental domain directly implies the q bound used in R49. -/
theorem r51_fd_q (τ : ℂ) (hτ : 0<τ.im)
    (hn : 1≤Complex.normSq τ) (hx : |τ.re|≤1/2) :
    ‖goldbergQ τ‖≤1/14 := by
  have hxr := abs_le.mp hx
  have hx2 : τ.re^2≤(1/2:ℝ)^2 := by nlinarith
  rw [Complex.normSq_apply] at hn
  have hy : (173/200:ℝ)<τ.im := by
    by_contra! h
    have hh := pow_le_pow_left₀ hτ.le h 2
    nlinarith only [hn,hx2,hh]
  have hp := Real.pi_gt_d2
  have hprod : (27161/10000:ℝ)<Real.pi*τ.im := by
    have hh := mul_lt_mul hp hy.le (by norm_num : (0:ℝ)<173/200) Real.pi_pos.le
    norm_num at hh
    exact hh
  have he : (14:ℝ)<Real.exp (27161/10000:ℝ) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have he' := he.trans (Real.exp_lt_exp.mpr hprod)
  rw [r51_q_norm,neg_mul,Real.exp_neg,← one_div]
  exact (div_le_div_iff₀ (Real.exp_pos _) (by norm_num)).2 (by simpa using he'.le)

/-- Identify the two normalized theta series across the toolchains.
Only the small-q regime is needed for the global envelope. -/
theorem r51_S2_eq (τ : ℂ) (hq : ‖goldbergQ τ‖≤1/14) :
    goldbergS2 τ = r49S2 (goldbergQ τ) := by
  let q := goldbergQ τ
  have hs := (geometric_power_tail q (1/14) 1 2 2
    (fun n => (n+1)*(n+2)) (by norm_num) (by norm_num) hq
    (by norm_num) (by decide) (by intro n; nlinarith [Nat.zero_le n])).1
  have hsn : Summable (fun n : ℕ => q^((n+1)*(n+2))) := by
    apply Summable.of_norm
    simpa using hs
  have hh := tsum_eq_zero_add' (f := fun n : ℕ => q^(n*(n+1))) hsn
  simpa [goldbergS2,r49S2,q] using hh

theorem r51_S3_eq (τ : ℂ) :
    goldbergS3 τ = r49S3 (goldbergQ τ) := by
  unfold goldbergS3 r49S3
  rw [tsum_mul_left]

/-- Apply the proved theta norm boxes to the actual modular lambda. -/
theorem r51_actual_lambda_small_q (τ : ℂ) (hτ : 0<τ.im)
    (hq : ‖goldbergQ τ‖≤1/14) :
    8*‖goldbergQ τ‖≤‖modularLambdaH τ‖ ∧
    ‖modularLambdaH τ‖≤32*‖goldbergQ τ‖ ∧
    (1/4:ℝ)≤‖1-modularLambdaH τ‖ ∧ ‖1-modularLambdaH τ‖≤4 := by
  have hl := goldberg_lambda_paired τ hτ
  rw [r51_S2_eq τ hq,r51_S3_eq τ] at hl
  have hc := goldberg_lambda_complement_paired τ hτ
  rw [r51_S3_eq (τ+1),goldberg_q_shift τ,r51_S3_eq τ] at hc
  obtain ⟨h1,h2,h3,h4⟩ := r49_theta_quotient_boxes (goldbergQ τ) hq
  exact ⟨by rw [hl]; exact h1,by rw [hl]; exact h2,
    by rw [hc]; exact h3,by rw [hc]; exact h4⟩

/-- Every actual modular orbit value is in the symmetric norm box. -/
theorem r51_orbit_norm (τ : ℂ) (hτ : 0<τ.im)
    (hq : ‖goldbergQ τ‖≤1/14) (z : ℂ)
    (hz : z∈goldbergOrbit (modularLambdaH τ)) :
    ‖goldbergQ τ‖/128≤‖z‖ ∧ ‖z‖≤128/‖goldbergQ τ‖ := by
  let Q := ‖goldbergQ τ‖
  let a := modularLambdaH τ
  have hQ : 0<Q := by dsimp [Q]; rw [r51_q_norm]; positivity
  have hQ1 : Q≤1 := hq.trans (by norm_num)
  obtain ⟨hl,hu,hvl,hvu⟩ := r51_actual_lambda_small_q τ hτ hq
  have hb := r49_cross_ratio_boxes Q ‖a‖ ‖1-a‖ hQ hQ1 ⟨hl,hu⟩ ⟨hvl,hvu⟩
  apply hb
  change z∈goldbergOrbit a at hz
  simp only [goldbergOrbit,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  have hn : ‖a-1‖=‖1-a‖ := by rw [← norm_neg]; congr 1; ring
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · simp
  · simp
  · simp [norm_div,one_div]
  · simp [norm_div,one_div]
  · simp [norm_div,hn]
  · simp [norm_div,hn,inv_div]

/-- Exact imaginary-part action, derived from the determinant. -/
theorem r51_action_height (g : SL(2,ℤ)) (τ : UpperHalfPlane) :
    ((g • τ : UpperHalfPlane):ℂ).im ≤ max (τ:ℂ).im (1/(τ:ℂ).im) := by
  let a : ℤ := g 0 0
  let b : ℤ := g 0 1
  let c : ℤ := g 1 0
  let d : ℤ := g 1 1
  have hdet : a*d-b*c=1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    exact h
  have hdetR : (a:ℝ)*(d:ℝ)-(b:ℝ)*(c:ℝ)=1 := by exact_mod_cast hdet
  have he : ((g • τ : UpperHalfPlane):ℂ) =
      ((a:ℂ)*(τ:ℂ)+(b:ℂ))/((c:ℂ)*(τ:ℂ)+(d:ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq,eq_intCast]
    rfl
  have hnum :
      ((a:ℂ)*(τ:ℂ)+(b:ℂ)).im*((c:ℂ)*(τ:ℂ)+(d:ℂ)).re -
      ((a:ℂ)*(τ:ℂ)+(b:ℂ)).re*((c:ℂ)*(τ:ℂ)+(d:ℂ)).im = (τ:ℂ).im := by
    simp only [Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
      Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero]
    linear_combination (τ:ℂ).im*hdetR
  have hden : Complex.normSq ((c:ℂ)*(τ:ℂ)+(d:ℂ)) =
      ((c:ℝ)*(τ:ℂ).re+d)^2+((c:ℝ)*(τ:ℂ).im)^2 := by
    rw [Complex.normSq_apply]
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.intCast_re,Complex.intCast_im]
    ring
  have him : ((g • τ : UpperHalfPlane):ℂ).im =
      (τ:ℂ).im / (((c:ℝ)*(τ:ℂ).re+d)^2+((c:ℝ)*(τ:ℂ).im)^2) := by
    rw [he,Complex.div_im,← sub_div,hnum,hden]
  rw [him]
  apply r49_mobius_height _ _ _ _ τ.2
  by_cases hc : c=0
  · left
    have hd : d=1 ∨ d= -1 := by
      have hh : a*d=1 := by simpa [hc] using hdet
      have hdvd : d ∣ (1:ℤ) := ⟨a,by simpa [mul_comm] using hh.symm⟩
      have hu : IsUnit d := isUnit_iff_dvd_one.mpr hdvd
      exact Int.isUnit_iff.mp hu
    constructor
    · exact_mod_cast hc
    · rcases hd with hd|hd <;> simp [hd]
  · right
    have hci : 1≤c^2 := by
      rcases lt_or_gt_of_ne hc with h0|h0
      · have h1 : c≤ -1 := by omega
        have h2 := mul_le_mul_of_nonneg_left (show 1≤ -c by omega) (show 0≤ -c by omega)
        nlinarith
      · have h1 : 1≤c := by omega
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0≤c by omega)
        nlinarith
    exact_mod_cast hci

/-- Global pointwise envelope of the actual modular function.
No numerical grid or coefficient table occurs in its statement. -/
theorem r51_actual_global_envelope (τ : UpperHalfPlane) :
    |Real.log ‖modularLambdaH (τ:ℂ)‖| ≤
      Real.pi*max (τ:ℂ).im (1/(τ:ℂ).im)+Real.log 128 := by
  obtain ⟨g,hn,hx,ho⟩ := goldberg_modular_orbit_fd τ
  let v : UpperHalfPlane := g • τ
  have hq := r51_fd_q (v:ℂ) v.2 hn hx
  have hb := r51_orbit_norm (v:ℂ) v.2 hq (modularLambdaH (τ:ℂ)) ho
  rw [r51_q_norm] at hb
  exact r49_global_log_from_box (τ:ℂ).im (v:ℂ).im _ τ.2
    (r51_action_height g τ) hb

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r51_q_norm
#print axioms NoWanderingDomains.r51_fd_q
#print axioms NoWanderingDomains.r51_S2_eq
#print axioms NoWanderingDomains.r51_S3_eq
#print axioms NoWanderingDomains.r51_actual_lambda_small_q
#print axioms NoWanderingDomains.r51_orbit_norm
#print axioms NoWanderingDomains.r51_action_height
#print axioms NoWanderingDomains.r51_actual_global_envelope
