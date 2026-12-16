import Goldberg.R49ThetaEnvelope

namespace Goldberg
noncomputable section
open scoped BigOperators

/-- Exact finite polynomials actually evaluated at the 22 R50 samples. -/
def r55P2 (q : ℂ) : ℂ := 1+q^2+q^6+q^12
def r55P3 (q : ℂ) : ℂ := 1+2*q+2*q^4+2*q^9

/-- The normalized theta2 polynomial enclosure at every |q| <= .3.
This is the tail of the actual series, not an assumed numerical error. -/
theorem r55_S2_truncation (q : ℂ) (hq : ‖q‖ ≤ 3/10) :
    ‖r49S2 q-r55P2 q‖ ≤ (3/10:ℝ)^20/(1-(3/10:ℝ)^10) := by
  let f : ℕ → ℂ := fun n => q^((n+1)*(n+2))
  have hs0 := (geometric_power_tail q (3/10) 1 2 2
    (fun n => (n+1)*(n+2)) (by norm_num) (by norm_num) hq
    (by norm_num) (by decide) (by intro n; nlinarith [Nat.zero_le n])).1
  have hs : Summable f := by
    apply Summable.of_norm
    simpa [f] using hs0
  have he := hs.sum_add_tsum_nat_add 3
  have hf : (∑ n ∈ Finset.range 3,f n) = q^2+q^6+q^12 := by
    norm_num [Finset.sum_range_succ,f]
  have ht := theta2_tail q (3/10) 3 (by norm_num) (by norm_num) hq
  have hid : r49S2 q-r55P2 q =
      ∑' n : ℕ, q^((3+1+n)*(3+2+n)) := by
    unfold r49S2 r55P2
    change 1+(∑' n : ℕ,f n)-(1+q^2+q^6+q^12)=_
    rw [← he,hf]
    have hfun : (fun n : ℕ => f (n+3)) =
        fun n : ℕ => q^((3+1+n)*(3+2+n)) := by
      funext n
      simp only [f]
      congr 1 <;> omega
    rw [hfun]
    ring
  rw [hid]
  norm_num at ht ⊢
  exact ht

/-- The normalized theta3 polynomial enclosure at every |q| <= .3. -/
theorem r55_S3_truncation (q : ℂ) (hq : ‖q‖ ≤ 3/10) :
    ‖r49S3 q-r55P3 q‖ ≤ 2*(3/10:ℝ)^16/(1-(3/10:ℝ)^9) := by
  let f : ℕ → ℂ := fun n => 2*q^((n+1)^2)
  have hs0 := (geometric_power_tail q (3/10) 2 1 1
    (fun n => (n+1)^2) (by norm_num) (by norm_num) hq
    (by norm_num) (by decide) (by intro n; nlinarith [Nat.zero_le n])).1
  have hs : Summable f := by
    apply Summable.of_norm
    simpa [f] using hs0
  have he := hs.sum_add_tsum_nat_add 3
  have hf : (∑ n ∈ Finset.range 3,f n) = 2*q+2*q^4+2*q^9 := by
    norm_num [Finset.sum_range_succ,f]
  have ht := theta3_tail q (3/10) 3 (by norm_num) (by norm_num) hq
  have hid : r49S3 q-r55P3 q =
      ∑' n : ℕ, (2:ℂ)*q^((3+1+n)^2) := by
    unfold r49S3 r55P3
    change 1+(∑' n : ℕ,f n)-(1+2*q+2*q^4+2*q^9)=_
    rw [← he,hf]
    have hfun : (fun n : ℕ => f (n+3)) =
        fun n : ℕ => (2:ℂ)*q^((3+1+n)^2) := by
      funext n
      simp only [f]
      congr 2 <;> omega
    rw [hfun]
    ring
  rw [hid]
  norm_num at ht ⊢
  exact ht

/-- Complex ball error implies both coordinate enclosures used by
the actual interval evaluator. -/
theorem r55_coordinate_error (z p : ℂ) (e : ℝ) (h : ‖z-p‖ ≤ e) :
    p.re-e ≤ z.re ∧ z.re ≤ p.re+e ∧ p.im-e ≤ z.im ∧ z.im ≤ p.im+e := by
  have hr := (Complex.abs_re_le_norm (z-p)).trans h
  have hi := (Complex.abs_im_le_norm (z-p)).trans h
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  obtain ⟨hl',hu'⟩ := abs_le.mp hi
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end
end Goldberg

#print axioms Goldberg.r55_S2_truncation
#print axioms Goldberg.r55_S3_truncation
#print axioms Goldberg.r55_coordinate_error
