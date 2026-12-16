import Goldberg.R29Trace14

namespace Goldberg
noncomputable section

/-- Exact scalar cutoff for the round-annulus route: trace at least 18
would force the maximal annulus modulus below the source modulus. -/
theorem r47_log_trace18 : (11/4:ℝ) < Real.log (9+Real.sqrt 80) := by
  have he : Real.exp (11/16:ℝ) < 2 := by
    apply lt_of_le_of_lt (Real.exp_bound' (x := (11/16:ℝ))
      (by norm_num) (by norm_num) (n := 8) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hs : (7:ℝ)<Real.sqrt 80 := by
    have hh := Real.sq_sqrt (show (0:ℝ)≤80 by norm_num)
    have hn := Real.sqrt_nonneg (80:ℝ)
    by_contra! h
    have h2 := mul_le_mul h h hn (by norm_num : (0:ℝ)≤7)
    nlinarith only [hh,h2]
  apply (Real.lt_log_iff_exp_lt (by positivity)).2
  calc
    Real.exp (11/4:ℝ)=Real.exp (11/16:ℝ)^4 := by
      rw [← Real.exp_nat_mul]
      congr 1 <;> norm_num
    _ < (2:ℝ)^4 := pow_lt_pow_left₀ he (Real.exp_pos _).le (n := 4) (by decide)
    _ < 9+Real.sqrt 80 := by linarith only [hs]

theorem r47_round_trace_lt18 (T : ℝ)
    (hwidth : Real.log (2000/51:ℝ) ≤
      Real.pi^2 / Real.log (T/2+Real.sqrt ((T/2)^2-1))) :
    T < 18 := by
  by_contra! hT
  have hsq : (80:ℝ)≤(T/2)^2-1 := by nlinarith only [hT,sq_nonneg (T/2-9)]
  have hs := Real.sqrt_le_sqrt hsq
  have harg : 9+Real.sqrt 80≤T/2+Real.sqrt ((T/2)^2-1) := by linarith
  have hlog := Real.log_le_log (show (0:ℝ)<9+Real.sqrt 80 by positivity) harg
  have hden : 0<Real.log (T/2+Real.sqrt ((T/2)^2-1)) := by
    linarith only [r47_log_trace18,hlog]
  have hp : Real.pi<(22/7:ℝ) := by linarith only [Real.pi_lt_d4]
  have hpsq := pow_lt_pow_left₀ hp Real.pi_pos.le (n := 2) (by decide)
  have hupper : Real.pi^2/Real.log (T/2+Real.sqrt ((T/2)^2-1)) <
      (22/7:ℝ)^2/(11/4) := by
    calc
      _ < (22/7:ℝ)^2/Real.log (T/2+Real.sqrt ((T/2)^2-1)) :=
        div_lt_div_of_pos_right hpsq hden
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
        (by linarith only [hlog,r47_log_trace18])
  have hnum : (22/7:ℝ)^2/(11/4)<183/50 := by norm_num
  linarith only [r29_log_radius,hwidth,hupper,hnum]

/-- Determinant one and the parity of the entries give the correct
trace congruence, without assuming the trace is positive. -/
theorem r47_trace_mod_four (a b c d : ℤ)
    (hdet : (2*a+1)*(2*d+1)-(2*b)*(2*c)=1) :
    ((2*a+1)+(2*d+1))%4=2 := by
  have he : 2*(a+d)+4*(a*d-b*c)=0 := by linear_combination hdet
  omega

theorem r47_trace_cutoff (T : ℕ) (hmod : T%4=2)
    (hwidth : Real.log (2000/51:ℝ) ≤
      Real.pi^2 / Real.log ((T:ℝ)/2+Real.sqrt (((T:ℝ)/2)^2-1))) :
    T≤14 := by
  have ht := r47_round_trace_lt18 (T:ℝ) hwidth
  have ht' : T<18 := by exact_mod_cast ht
  omega

end
end Goldberg
#print axioms Goldberg.r47_log_trace18
#print axioms Goldberg.r47_round_trace_lt18
#print axioms Goldberg.r47_trace_mod_four
#print axioms Goldberg.r47_trace_cutoff
