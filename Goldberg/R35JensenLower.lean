import Goldberg.R29Trace14
import Goldberg.R23Analytic

namespace Goldberg
noncomputable section
open scoped BigOperators

/-- A fixed rational enclosure for sqrt(51/2000), used by the
Fourier certificates. -/
def jensenR : ℝ := 159688 / 1000000

theorem jensenR_bounds : 0 < jensenR ∧ jensenR < 1 ∧
    (51/2000 : ℝ) < jensenR^2 := by norm_num [jensenR]

theorem r35_exp_jensen_small : Real.exp (349/600:ℝ) < 179/100 := by
  apply lt_of_le_of_lt (Real.exp_bound' (x := (349/600:ℝ))
    (by norm_num) (by norm_num) (n := 8) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem r35_exp_jensen : Real.exp (349/300:ℝ) < (1+jensenR^2)/(2*jensenR) := by
  calc
    Real.exp (349/300:ℝ) = Real.exp (349/600:ℝ)^2 := by
      rw [← Real.exp_nat_mul]
      congr 1 <;> norm_num
    _ < (179/100:ℝ)^2 :=
      pow_lt_pow_left₀ r35_exp_jensen_small (Real.exp_pos _).le (n := 2) (by decide)
    _ < (1+jensenR^2)/(2*jensenR) := by norm_num [jensenR]

/-- Every distinct pair of marked points in the normalized radius
disk contributes at least 349/300 to the Poisson-Jensen potential.
This is a real analytic logarithm inequality, not a certificate
premise about the value of log. -/
theorem r35_jensen_pair (a b : ℂ)
    (ha : ‖a‖ ≤ jensenR) (hb : ‖b‖ ≤ jensenR)
    (hab : b ≠ a) :
    (349/300:ℝ) < -Real.log ‖(b-a)/(1-star a*b)‖ := by
  have hR := jensenR_bounds
  have hdist := jensen_distance_bound a b jensenR hR.1.le hR.2.1 ha hb
  have hnum : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hden : 0 < ‖1-star a*b‖ := by
    by_contra! h
    have hz : ‖1-star a*b‖=0 := le_antisymm h (norm_nonneg _)
    rw [hz,mul_zero] at hdist
    linarith
  have hratio : ‖(b-a)/(1-star a*b)‖ ≤ 2*jensenR/(1+jensenR^2) := by
    rw [norm_div]
    exact (div_le_iff₀ hden).2 hdist
  have hpos : 0 < ‖(b-a)/(1-star a*b)‖ := by
    rw [norm_div]
    exact div_pos hnum hden
  have he : 2*jensenR/(1+jensenR^2) < Real.exp (-(349/300:ℝ)) := by
    rw [Real.exp_neg,← one_div]
    apply (lt_div_iff₀ (Real.exp_pos _)).2
    have hRpos : 0 < 2*jensenR := by linarith only [hR.1]
    have hh := (lt_div_iff₀ hRpos).1 r35_exp_jensen
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (show 0 < 1+jensenR^2 by positivity)).2
    simpa [mul_comm] using hh
  have hl := (Real.log_lt_iff_lt_exp hpos).2 (hratio.trans_lt he)
  linarith

/-- Summation with arbitrary multiplicities. This is the lower side
of the analytic Jensen comparison for every remaining profile. -/
theorem r35_jensen_mass {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (k : ι → ℕ) (b : ℂ)
    (hb : ‖b‖ ≤ jensenR)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ jensenR)
    (hne : ∀ i ∈ s, b ≠ a i) :
    (349/300:ℝ)*(∑ i ∈ s, (k i:ℝ)) ≤
      ∑ i ∈ s, (k i:ℝ)*(-Real.log ‖(b-a i)/(1-star (a i)*b)‖) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm (349/300:ℝ)]
  exact mul_le_mul_of_nonneg_left (r35_jensen_pair (a i) b (ha i hi) hb (hne i hi)).le
    (Nat.cast_nonneg _)

end
end Goldberg
#print axioms Goldberg.jensenR_bounds
#print axioms Goldberg.r35_exp_jensen_small
#print axioms Goldberg.r35_exp_jensen
#print axioms Goldberg.r35_jensen_pair
#print axioms Goldberg.r35_jensen_mass
