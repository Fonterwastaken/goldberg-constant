import Problem1bSeriesRearrange

namespace Goldberg1bSeries
open Filter Set Complex
open scoped Topology BigOperators
set_option maxHeartbeats 1500000

noncomputable def Bseries (q : ℂ) : ℂ :=
  Complex.exp (-16 * ∑' k : ℕ,
    q^(2*k+1) / (((2*k+1 : ℕ) : ℂ)*(1-q^(2*(2*k+1)))))

/-- Complex odd logarithmic series. The even terms cancel exactly. -/
theorem odd_log_hasSum (z : ℂ) (hz : ‖z‖<1) :
    HasSum (fun k : ℕ => 2*(z^(2*k+1)/(((2*k+1:ℕ):ℂ))))
      (Complex.log (1+z)-Complex.log (1-z)) := by
  let f (n : ℕ) := -((-z)^(n+1)/((n+1:ℕ):ℂ))+z^(n+1)/((n+1:ℕ):ℂ)
  have he : f ∘ (2 * ·) = fun k : ℕ => 2*(z^(2*k+1)/(((2*k+1:ℕ):ℂ))) := by
    funext k
    dsimp [f,Function.comp_def]
    rw [Odd.neg_pow (⟨k,rfl⟩ : Odd (2*k+1)) z]
    ring
  rw [← he,(mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff]
  · have h1 := (Complex.hasSum_taylorSeries_neg_log' (z:= -z) (by simpa using hz)).neg
    have h2 := Complex.hasSum_taylorSeries_neg_log' hz
    convert h1.add h2 using 1 <;> simp [f,sub_eq_add_neg,add_comm]
  · intro n hn
    rw [range_two_mul,Set.mem_ofPred_eq,← Nat.even_add_one] at hn
    dsimp [f]
    rw [Even.neg_pow hn,neg_add_cancel]

theorem odd_row_sum (q : ℂ) (hq : ‖q‖<1) (j : ℕ) :
    2*(∑' k : ℕ, term q j k)=
      Complex.log (1+q^(2*j+1))-Complex.log (1-q^(2*j+1)) := by
  have hp : ‖q^(2*j+1)‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hh := (odd_log_hasSum _ hp).tsum_eq
  simp only [← pow_mul] at hh
  rw [tsum_mul_left] at hh
  exact hh

theorem odd_power_summable (q : ℂ) (hq : ‖q‖<1) :
    Summable (fun j : ℕ => q^(2*j+1)) := by
  apply (summable_geometric_of_norm_lt_one hq).norm.of_norm_bounded
  intro j
  rw [norm_pow,norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)

theorem odd_one_sub_ne (q : ℂ) (hq : ‖q‖<1) (j : ℕ) :
    1-q^(2*j+1)≠0 := by
  have hp : ‖q^(2*j+1)‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  intro h
  rw [← sub_eq_zero.mp h,norm_one] at hp
  exact lt_irrefl _ hp

theorem odd_one_add_ne (q : ℂ) (hq : ‖q‖<1) (j : ℕ) :
    1+q^(2*j+1)≠0 := by
  have hp : ‖q^(2*j+1)‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  intro h
  have he : q^(2*j+1)=(-1:ℂ) := by linear_combination h
  rw [he,norm_neg,norm_one] at hp
  exact lt_irrefl _ hp

/-- This establishes the exact odd product from the original release
    series; the identification with modular lambda is a separate step. -/
theorem Bseries_product (q : ℂ) (hq : ‖q‖<1) :
    Bseries q =
      ((∏' j : ℕ, (1-q^(2*j+1)))/(∏' j : ℕ, (1+q^(2*j+1))))^8 := by
  let P := fun j : ℕ => Complex.log (1-q^(2*j+1))
  let M := fun j : ℕ => Complex.log (1+q^(2*j+1))
  have hs := odd_power_summable q hq
  have hP : Summable P := by
    simpa [P,sub_eq_add_neg] using Complex.summable_log_one_add_of_summable hs.neg
  have hM : Summable M := Complex.summable_log_one_add_of_summable hs
  have he (j : ℕ) : 2*(∑' k : ℕ,term q j k)=M j-P j := odd_row_sum q hq j
  have hsum : 2*(∑' j : ℕ,∑' k : ℕ,term q j k)=(∑' j : ℕ,M j)-(∑' j : ℕ,P j) := by
    rw [← tsum_mul_left]
    simp_rw [he]
    exact hM.tsum_sub hP
  have heq : -16*(∑' k : ℕ,q^(2*k+1)/(((2*k+1:ℕ):ℂ)*(1-q^(2*(2*k+1)))))=
    (8:ℂ)*((∑' j : ℕ,P j)-(∑' j : ℕ,M j)) := by
    rw [← odd_double_series q hq]
    linear_combination -8*hsum
  unfold Bseries
  rw [heq,show (8:ℂ)=((8:ℕ):ℂ) by norm_num,Complex.exp_nat_mul,Complex.exp_sub,
    Complex.cexp_tsum_eq_tprod (odd_one_sub_ne q hq) hP,
    Complex.cexp_tsum_eq_tprod (odd_one_add_ne q hq) hM]

end Goldberg1bSeries

#print axioms Goldberg1bSeries.odd_log_hasSum
#print axioms Goldberg1bSeries.odd_row_sum
#print axioms Goldberg1bSeries.Bseries_product
