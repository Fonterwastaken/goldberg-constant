import Goldberg.R27CertificateSoundness

namespace Goldberg
noncomputable section

/-- Scalar comparisons used in R28, now using Mathlib's analytic
exponential Taylor bound rather than assuming a Python output. -/
theorem r29_exp_small1 : Real.exp (183/200:ℝ) < 5/2 := by
  apply lt_of_le_of_lt (Real.exp_bound' (x := (183/200:ℝ))
    (by norm_num) (by norm_num) (n := 8) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem r29_exp_small2 : Real.exp (17/25:ℝ) < 199/100 := by
  apply lt_of_le_of_lt (Real.exp_bound' (x := (17/25:ℝ))
    (by norm_num) (by norm_num) (n := 8) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem r29_exp_small3 : Real.exp (13/20:ℝ) < 48/25 := by
  apply lt_of_le_of_lt (Real.exp_bound' (x := (13/20:ℝ))
    (by norm_num) (by norm_num) (n := 8) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem r29_log_radius : (183/50:ℝ) < Real.log (2000/51:ℝ) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).2
  calc
    Real.exp (183/50:ℝ) = Real.exp (183/200:ℝ)^4 := by
      rw [← Real.exp_nat_mul]
      congr 1 <;> norm_num
    _ < (5/2:ℝ)^4 := pow_lt_pow_left₀ r29_exp_small1
      (Real.exp_pos _).le (n := 4) (by decide)
    _ < 2000/51 := by norm_num

theorem r29_log_slit : (17/25:ℝ) < Real.log (199/100:ℝ) :=
  (Real.lt_log_iff_exp_lt (by norm_num)).2 r29_exp_small2

theorem r29_log_trace : (13/5:ℝ) < Real.log (7+Real.sqrt 48) := by
  apply (Real.lt_log_iff_exp_lt (by positivity)).2
  have hs : (69/10:ℝ) < Real.sqrt 48 := by
    have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 48 by norm_num)
    have hn := Real.sqrt_nonneg (48:ℝ)
    by_contra! h
    have hh := mul_le_mul h h hn (by norm_num : (0:ℝ) ≤ 69/10)
    nlinarith only [hh,hsq]
  calc
    Real.exp (13/5:ℝ) = Real.exp (13/20:ℝ)^4 := by
      rw [← Real.exp_nat_mul]
      congr 1 <;> norm_num
    _ < (48/25:ℝ)^4 := pow_lt_pow_left₀ r29_exp_small3
      (Real.exp_pos _).le (n := 4) (by decide)
    _ < 7+Real.sqrt 48 := by linarith only [hs]

/-- The trace-14 upper and lower analytic modulus bounds contradict
each other. Their use for a Configuration still needs the geometric
slit and cyclic-cover bridge. -/
theorem r29_trace14_scalar (M : ℝ)
    (hlo : Real.log (2000/51:ℝ)+(2/7:ℝ)*Real.log (199/100:ℝ) ≤ M)
    (hhi : M ≤ Real.pi^2 / Real.log (7+Real.sqrt 48)) : False := by
  have hl : (1349/350:ℝ) < M := by
    linarith only [r29_log_radius,r29_log_slit,hlo]
  have hp : Real.pi < (22/7:ℝ) := by linarith only [Real.pi_lt_d4]
  have hpsq := pow_lt_pow_left₀ hp Real.pi_pos.le (n := 2) (by decide)
  have htpos : 0 < Real.log (7+Real.sqrt 48) := by
    linarith only [r29_log_trace]
  have hu : M < (2420/637:ℝ) := by
    calc
      M ≤ Real.pi^2 / Real.log (7+Real.sqrt 48) := hhi
      _ < (22/7:ℝ)^2 / Real.log (7+Real.sqrt 48) :=
        div_lt_div_of_pos_right hpsq htpos
      _ ≤ (22/7:ℝ)^2 / (13/5:ℝ) := by
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) r29_log_trace.le
      _ = 2420/637 := by norm_num
  linarith only [hl,hu]

end
end Goldberg
#print axioms Goldberg.r29_exp_small1
#print axioms Goldberg.r29_exp_small2
#print axioms Goldberg.r29_exp_small3
#print axioms Goldberg.r29_log_radius
#print axioms Goldberg.r29_log_slit
#print axioms Goldberg.r29_log_trace
#print axioms Goldberg.r29_trace14_scalar
