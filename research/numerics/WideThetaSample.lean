import ActualSampleTail

namespace Goldberg
noncomputable section
open scoped BigOperators

/-- Exact finite polynomials actually evaluated at the 68 R65 samples. -/
def r65P2 (q : ℂ) : ℂ := 1+q^2+q^6+q^12+q^20+q^30+q^42
def r65P3 (q : ℂ) : ℂ := 1+2*q^1+2*q^4+2*q^9+2*q^16+2*q^25+2*q^36

/-- The normalized theta2 polynomial enclosure at every |q| <= .5.
This is the tail of the actual series, not an assumed numerical error. -/
theorem r65_S2_truncation (q : ℂ) (hq : ‖q‖ ≤ 1/2) :
    ‖r49S2 q-r65P2 q‖ ≤ (1/2:ℝ)^56/(1-(1/2:ℝ)^16) := by
  let f : ℕ → ℂ := fun n => q^((n+1)*(n+2))
  have hs0 := (geometric_power_tail q (1/2) 1 2 2
    (fun n => (n+1)*(n+2)) (by norm_num) (by norm_num) hq
    (by norm_num) (by decide) (by intro n; nlinarith [Nat.zero_le n])).1
  have hs : Summable f := by
    apply Summable.of_norm
    simpa [f] using hs0
  have he := hs.sum_add_tsum_nat_add 6
  have hf : (∑ n ∈ Finset.range 6,f n) = q^2+q^6+q^12+q^20+q^30+q^42 := by
    norm_num [Finset.sum_range_succ,f]
  have ht := theta2_tail q (1/2) 6 (by norm_num) (by norm_num) hq
  have hid : r49S2 q-r65P2 q =
      ∑' n : ℕ, q^((6+1+n)*(6+2+n)) := by
    unfold r49S2 r65P2
    change 1+(∑' n : ℕ,f n)-(1+q^2+q^6+q^12+q^20+q^30+q^42)=_
    rw [← he,hf]
    have hfun : (fun n : ℕ => f (n+6)) =
        fun n : ℕ => q^((6+1+n)*(6+2+n)) := by
      funext n
      simp only [f]
      congr 1 <;> ring
    rw [hfun]
    ring
  rw [hid]
  norm_num at ht ⊢
  exact ht

/-- The normalized theta3 polynomial enclosure at every |q| <= .5. -/
theorem r65_S3_truncation (q : ℂ) (hq : ‖q‖ ≤ 1/2) :
    ‖r49S3 q-r65P3 q‖ ≤ 2*(1/2:ℝ)^49/(1-(1/2:ℝ)^15) := by
  let f : ℕ → ℂ := fun n => 2*q^((n+1)^2)
  have hs0 := (geometric_power_tail q (1/2) 2 1 1
    (fun n => (n+1)^2) (by norm_num) (by norm_num) hq
    (by norm_num) (by decide) (by intro n; nlinarith [Nat.zero_le n])).1
  have hs : Summable f := by
    apply Summable.of_norm
    simpa [f] using hs0
  have he := hs.sum_add_tsum_nat_add 6
  have hf : (∑ n ∈ Finset.range 6,f n) = 2*q^1+2*q^4+2*q^9+2*q^16+2*q^25+2*q^36 := by
    norm_num [Finset.sum_range_succ,f]
  have ht := theta3_tail q (1/2) 6 (by norm_num) (by norm_num) hq
  have hid : r49S3 q-r65P3 q =
      ∑' n : ℕ, (2:ℂ)*q^((6+1+n)^2) := by
    unfold r49S3 r65P3
    change 1+(∑' n : ℕ,f n)-(1+2*q^1+2*q^4+2*q^9+2*q^16+2*q^25+2*q^36)=_
    rw [← he,hf]
    have hfun : (fun n : ℕ => f (n+6)) =
        fun n : ℕ => (2:ℂ)*q^((6+1+n)^2) := by
      funext n
      simp only [f]
      congr 2 <;> ring
    rw [hfun]
    ring
  rw [hid]
  norm_num at ht ⊢
  exact ht


end
end Goldberg

namespace Goldberg.Numerics65
noncomputable section

def qr (u v : ℝ) (n : ℕ) : ℝ :=
  (Real.exp (-Real.pi*v))^n*Real.cos ((n:ℝ)*Real.pi*u)
def qi (u v : ℝ) (n : ℕ) : ℝ :=
  (Real.exp (-Real.pi*v))^n*Real.sin ((n:ℝ)*Real.pi*u)

def p2sq (u v : ℝ) : ℝ :=
  (1+qr u v 2+qr u v 6+qr u v 12+qr u v 20+qr u v 30+qr u v 42)^2+(qi u v 2+qi u v 6+qi u v 12+qi u v 20+qi u v 30+qi u v 42)^2
def p3sq (u v : ℝ) : ℝ :=
  (1+2*qr u v 1+2*qr u v 4+2*qr u v 9+2*qr u v 16+2*qr u v 25+2*qr u v 36)^2+(2*qi u v 1+2*qi u v 4+2*qi u v 9+2*qi u v 16+2*qi u v 25+2*qi u v 36)^2
def err : ℝ := 1/10000000000000
def lower (u v : ℝ) : ℝ :=
  Real.log 16-Real.pi*v+2*Real.log (p2sq u v-err)-2*Real.log (p3sq u v+err)
def upper (u v : ℝ) : ℝ :=
  Real.log 16-Real.pi*v+2*Real.log (p2sq u v+err)-2*Real.log (p3sq u v-err)

end
end Goldberg.Numerics65

namespace NoWanderingDomains
open Complex Goldberg Goldberg.Numerics65
noncomputable section

private theorem r70_qpow_coords (τ : ℂ) (n : ℕ) :
    ((goldbergQ τ)^n).re=qr τ.re τ.im n ∧
    ((goldbergQ τ)^n).im=qi τ.re τ.im n := by
  unfold goldbergQ qr qi
  rw [← Complex.exp_nat_mul,← Real.exp_nat_mul]
  constructor
  · rw [Complex.exp_re]
    congr 1 <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  · rw [Complex.exp_im]
    congr 1 <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem r65_actual_S2 (τ : ℂ) (hq : ‖goldbergQ τ‖ ≤ 1/2) :
    goldbergS2 τ=r49S2 (goldbergQ τ) := by
  let q := goldbergQ τ
  have hs0 := (geometric_power_tail q (1/2) 1 2 2
    (fun n => (n+1)*(n+2)) (by norm_num) (by norm_num) hq
    (by norm_num) (by decide) (by intro n; nlinarith [Nat.zero_le n])).1
  have hs : Summable (fun n : ℕ => q^((n+1)*(n+2))) := by
    apply Summable.of_norm
    simpa using hs0
  have h := tsum_eq_zero_add' (f := fun n : ℕ => q^(n*(n+1))) hs
  simpa [goldbergS2,r49S2,q] using h


theorem r65_actual_sample_tails (τ : ℂ) (hq : ‖goldbergQ τ‖≤1/2) :
    ‖goldbergS2 τ-r65P2 (goldbergQ τ)‖ ≤ (1/2:ℝ)^56/(1-(1/2:ℝ)^16) ∧
    ‖goldbergS3 τ-r65P3 (goldbergQ τ)‖ ≤ 2*(1/2:ℝ)^49/(1-(1/2:ℝ)^15) := by
  rw [r65_actual_S2 τ hq,r55_actual_S3 τ]
  exact ⟨r65_S2_truncation _ hq,r65_S3_truncation _ hq⟩

theorem r65_poly_squares (τ : ℂ) :
    ‖r65P2 (goldbergQ τ)‖^2=p2sq τ.re τ.im ∧
    ‖r65P3 (goldbergQ τ)‖^2=p3sq τ.re τ.im := by
  constructor <;> rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  · simp only [r65P2,p2sq,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im,(r70_qpow_coords τ _).1,
      (r70_qpow_coords τ _).2]
    ring
  · simp only [r65P3,p3sq,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,
      Complex.natCast_re,Complex.natCast_im,(r70_qpow_coords τ _).1,
      (r70_qpow_coords τ _).2]
    norm_num <;> ring

/-- Squared-norm error is controlled uniformly, rather than evaluating
the two infinite series separately at each sample. -/
theorem r65_sq_error (z p : ℂ) (e : ℝ) (he : 0 ≤ e) (he1 : e≤1)
    (h : ‖z-p‖≤e) (hp : ‖p‖≤3) :
    |‖z‖^2-‖p‖^2|≤7*e := by
  have h1 := norm_add_le (z-p) p
  rw [sub_add_cancel] at h1
  have h2 := norm_add_le (p-z) z
  rw [sub_add_cancel,norm_sub_rev] at h2
  have hz : ‖z‖≤4 := by linarith
  have hd : |‖z‖-‖p‖|≤e := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show ‖z‖^2-‖p‖^2=(‖z‖-‖p‖)*(‖z‖+‖p‖) by ring,
    abs_mul,abs_of_nonneg (show 0≤‖z‖+‖p‖ from add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hh := mul_le_mul hd (show ‖z‖+‖p‖≤7 by linarith)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) he
  simpa only [mul_comm e (7:ℝ)] using hh


theorem r65_poly_norms (q : ℂ) (hq : ‖q‖≤1/2) :
    ‖r65P2 q‖≤3 ∧ ‖r65P3 q‖≤3 := by
  have h1 : ‖q‖^1≤(1/2:ℝ)^1 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h2 : ‖q‖^2≤(1/2:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h4 : ‖q‖^4≤(1/2:ℝ)^4 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h6 : ‖q‖^6≤(1/2:ℝ)^6 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h9 : ‖q‖^9≤(1/2:ℝ)^9 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h12 : ‖q‖^12≤(1/2:ℝ)^12 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h16 : ‖q‖^16≤(1/2:ℝ)^16 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h20 : ‖q‖^20≤(1/2:ℝ)^20 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h25 : ‖q‖^25≤(1/2:ℝ)^25 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h30 : ‖q‖^30≤(1/2:ℝ)^30 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h36 : ‖q‖^36≤(1/2:ℝ)^36 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h42 : ‖q‖^42≤(1/2:ℝ)^42 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have p2_0 := norm_add_le ((1:ℂ)) (q^2)
  have p2_1 := norm_add_le ((1:ℂ)+q^2) (q^6)
  have p2_2 := norm_add_le ((1:ℂ)+q^2+q^6) (q^12)
  have p2_3 := norm_add_le ((1:ℂ)+q^2+q^6+q^12) (q^20)
  have p2_4 := norm_add_le ((1:ℂ)+q^2+q^6+q^12+q^20) (q^30)
  have p2_5 := norm_add_le ((1:ℂ)+q^2+q^6+q^12+q^20+q^30) (q^42)
  have p3_0 := norm_add_le ((1:ℂ)) (2*q^1)
  have p3_1 := norm_add_le ((1:ℂ)+2*q^1) (2*q^4)
  have p3_2 := norm_add_le ((1:ℂ)+2*q^1+2*q^4) (2*q^9)
  have p3_3 := norm_add_le ((1:ℂ)+2*q^1+2*q^4+2*q^9) (2*q^16)
  have p3_4 := norm_add_le ((1:ℂ)+2*q^1+2*q^4+2*q^9+2*q^16) (2*q^25)
  have p3_5 := norm_add_le ((1:ℂ)+2*q^1+2*q^4+2*q^9+2*q^16+2*q^25) (2*q^36)
  simp only [norm_pow,norm_mul,norm_one] at p2_0 p2_1 p2_2 p2_3 p2_4 p2_5 p3_0 p3_1 p3_2 p3_3 p3_4 p3_5
  norm_num at p2_0 p2_1 p2_2 p2_3 p2_4 p2_5 p3_0 p3_1 p3_2 p3_3 p3_4 p3_5
  unfold r65P2 r65P3
  simp only [pow_one] at h1 ⊢
  exact ⟨by linarith,by linarith⟩

/-- All analytic tails and squared-norm errors are derived from the
actual theta quotient; the remaining inputs are exact scalar boxes. -/
theorem r65_actual_log_box (τ : ℂ) (lo hi : ℝ)
    (ht : 0<τ.im) (hq : ‖goldbergQ τ‖≤1/2)
    (hP2 : err < p2sq τ.re τ.im) (hP3 : err < p3sq τ.re τ.im)
    (hlo : lo < lower τ.re τ.im) (hhi : upper τ.re τ.im < hi) :
    lo < Real.log ‖modularLambdaH τ‖ ∧ Real.log ‖modularLambdaH τ‖ < hi := by
  obtain ⟨hs2,hs3⟩ := r65_actual_sample_tails τ hq
  obtain ⟨hp2,hp3⟩ := r65_poly_norms (goldbergQ τ) hq
  have ht2 : ‖goldbergS2 τ-r65P2 (goldbergQ τ)‖≤(1/100000000000000:ℝ) :=
    hs2.trans (by norm_num)
  have ht3 : ‖goldbergS3 τ-r65P3 (goldbergQ τ)‖≤(1/100000000000000:ℝ) :=
    hs3.trans (by norm_num)
  have e2 := r65_sq_error _ _ (1/100000000000000) (by norm_num) (by norm_num) ht2 hp2
  have e3 := r65_sq_error _ _ (1/100000000000000) (by norm_num) (by norm_num) ht3 hp3
  have he2 : |‖goldbergS2 τ‖^2-Goldberg.Numerics65.p2sq τ.re τ.im|≤Goldberg.Numerics65.err := by
    rw [(r65_poly_squares τ).1] at e2
    exact e2.trans (by norm_num [Goldberg.Numerics65.err])
  have he3 : |‖goldbergS3 τ‖^2-Goldberg.Numerics65.p3sq τ.re τ.im|≤Goldberg.Numerics65.err := by
    rw [(r65_poly_squares τ).2] at e3
    exact e3.trans (by norm_num [Goldberg.Numerics65.err])
  obtain ⟨e2l,e2u⟩ := abs_le.mp he2
  obtain ⟨e3l,e3u⟩ := abs_le.mp he3
  have hp2pos : 0 < Goldberg.Numerics65.p2sq τ.re τ.im-Goldberg.Numerics65.err := by linarith
  have hp3pos : 0 < Goldberg.Numerics65.p3sq τ.re τ.im-Goldberg.Numerics65.err := by linarith
  have hs2pos : 0<‖goldbergS2 τ‖^2 := by linarith
  have hs3pos : 0<‖goldbergS3 τ‖^2 := by linarith
  have hl2 := Real.log_le_log hp2pos (show Goldberg.Numerics65.p2sq τ.re τ.im-Goldberg.Numerics65.err≤‖goldbergS2 τ‖^2 by linarith)
  have hu2 := Real.log_le_log hs2pos (show ‖goldbergS2 τ‖^2 ≤ Goldberg.Numerics65.p2sq τ.re τ.im+Goldberg.Numerics65.err by linarith)
  have hl3 := Real.log_le_log hp3pos (show Goldberg.Numerics65.p3sq τ.re τ.im-Goldberg.Numerics65.err≤‖goldbergS3 τ‖^2 by linarith)
  have hu3 := Real.log_le_log hs3pos (show ‖goldbergS3 τ‖^2 ≤ Goldberg.Numerics65.p3sq τ.re τ.im+Goldberg.Numerics65.err by linarith)
  change lo < Real.log ‖modularLambdaH τ‖ ∧ Real.log ‖modularLambdaH τ‖ < hi
  rw [r55_actual_log τ ht]
  unfold Goldberg.Numerics65.lower at hlo
  unfold Goldberg.Numerics65.upper at hhi
  exact ⟨by linarith only [hlo,hl2,hu3],by linarith only [hhi,hu2,hl3]⟩


end
end NoWanderingDomains

#print axioms Goldberg.r65_S2_truncation
#print axioms Goldberg.r65_S3_truncation
#print axioms NoWanderingDomains.r65_actual_S2
#print axioms NoWanderingDomains.r65_actual_sample_tails
#print axioms NoWanderingDomains.r65_poly_squares
#print axioms NoWanderingDomains.r65_sq_error
#print axioms NoWanderingDomains.r65_poly_norms
#print axioms NoWanderingDomains.r65_actual_log_box
