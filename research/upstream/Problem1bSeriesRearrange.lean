import Mathlib

/- Absolute convergence and rearrangement of the exact double series
   occurring in the Jacobi-product bridge. This does not assume the
   modular function equals the product, and does not claim that identity. -/
namespace Goldberg1bSeries
open Filter Set Complex
open scoped Topology BigOperators
set_option maxHeartbeats 1500000

noncomputable def term (q : ℂ) (j k : ℕ) : ℂ :=
  q^((2*j+1)*(2*k+1))/((2*k+1:ℕ):ℂ)

theorem term_norm_bound (q : ℂ) (hq : ‖q‖ < 1) (j k : ℕ) :
    ‖term q j k‖ ≤ ‖q‖^j*‖q‖^k := by
  have hn : j+k ≤ (2*j+1)*(2*k+1) := by nlinarith
  have hden : 1 ≤ ((2*k+1:ℕ):ℝ) := by exact_mod_cast (show 1≤2*k+1 by omega)
  rw [term,norm_div,norm_pow,Complex.norm_natCast]
  have hp := pow_le_pow_of_le_one (norm_nonneg q) hq.le hn
  rw [pow_add] at hp
  have hh : ‖q‖^((2*j+1)*(2*k+1))/((2*k+1:ℕ):ℝ) ≤
      ‖q‖^((2*j+1)*(2*k+1)) :=
    div_le_self (by positivity) hden
  exact hh.trans hp

theorem term_summable_norm (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ×ℕ => ‖term q p.1 p.2‖) := by
  have h := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hprod := h.mul_of_nonneg h (fun n => pow_nonneg (norm_nonneg q) n)
    (fun n => pow_nonneg (norm_nonneg q) n)
  exact hprod.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => term_norm_bound q hq p.1 p.2)

theorem term_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ×ℕ => term q p.1 p.2) :=
  (term_summable_norm q hq).of_norm

theorem term_column_sum (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (∑' j : ℕ, term q j k) =
      q^(2*k+1)/(((2*k+1:ℕ):ℂ)*(1-q^(2*(2*k+1)))) := by
  let m := 2*k+1
  have hm : 0 < m := by dsimp [m]; omega
  have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpow : ‖q^(2*m)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have he (j : ℕ) : term q j k = (q^m/(m:ℂ))*(q^(2*m))^j := by
    unfold term
    change q^((2*j+1)*m)/(m:ℂ)=_
    rw [show (2*j+1)*m=m+(2*m)*j by ring,pow_add,pow_mul]
    ring
  simp_rw [he]
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hpow]
  change q^m/(m:ℂ)*(1-q^(2*m))⁻¹=q^m/((m:ℂ)*(1-q^(2*m)))
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The order exchange is justified by absolute convergence, not a
    formal manipulation of divergent or conditionally convergent sums. -/
theorem odd_double_series (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' j : ℕ, ∑' k : ℕ, term q j k) =
      ∑' k : ℕ, q^(2*k+1)/(((2*k+1:ℕ):ℂ)*(1-q^(2*(2*k+1)))) := by
  calc
    (∑' j : ℕ, ∑' k : ℕ, term q j k) = ∑' k : ℕ, ∑' j : ℕ, term q j k := by
      exact (Summable.tsum_comm (f := fun j k => term q j k) (term_summable q hq)).symm
    _ = _ := tsum_congr (term_column_sum q hq)

end Goldberg1bSeries

#print axioms Goldberg1bSeries.term_norm_bound
#print axioms Goldberg1bSeries.term_summable_norm
#print axioms Goldberg1bSeries.term_column_sum
#print axioms Goldberg1bSeries.odd_double_series
