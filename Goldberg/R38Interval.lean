import Goldberg.R21Foundations
import Goldberg.R35ThetaTail

namespace Goldberg
noncomputable section
open scoped BigOperators

/-- Reciprocal enclosure for positive interval endpoints. Negative
intervals are handled by reflecting signs before applying this lemma. -/
theorem r38_interval_inv (l x u : ℝ) (hl : 0<l) (hx : l≤x ∧ x≤u) :
    u⁻¹≤x⁻¹ ∧ x⁻¹≤l⁻¹ := by
  rw [← one_div,← one_div,← one_div]
  exact ⟨one_div_le_one_div_of_le (hl.trans_le hx.1) hx.2,one_div_le_one_div_of_le hl hx.1⟩

theorem r38_interval_sqrt (l x u a b : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hl : a^2≤l) (hu : u≤b^2)
    (hx : l≤x ∧ x≤u) : a≤Real.sqrt x ∧ Real.sqrt x≤b := by
  have hx0 : 0≤x := (sq_nonneg a).trans (hl.trans hx.1)
  exact ⟨(Real.le_sqrt ha hx0).2 (hl.trans hx.1),
    (Real.sqrt_le_iff).2 ⟨hb,hx.2.trans hu⟩⟩

/-- A directly usable logarithm enclosure, avoiding a separate
implementation of the atanh series. Scale the argument by powers
of two until |1-x|≤1/2. -/
theorem r38_log_enclosure (x Q : ℝ) (n : ℕ)
    (hQ : 0≤Q) (hQ1 : Q<1) (hx : |1-x|≤Q) :
    |Real.log x + ∑ j ∈ Finset.range n, (1-x)^(j+1)/((j:ℝ)+1)| ≤
      Q^(n+1)/(1-Q) := by
  have hh : |1-x|<1 := hx.trans_lt hQ1
  have he := Real.abs_log_sub_add_sum_range_le hh n
  have hid : 1-(1-x)=x := by ring
  rw [hid,add_comm] at he
  refine he.trans ?_
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      (sub_pos.mpr hQ1) (by linarith) |>.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (by linarith))

/-- The complex exponential Taylor bound directly encloses both real
and imaginary coordinates. This can replace separate sine and cosine
generators at the sampling points. -/
theorem r38_cexp_enclosure (z : ℂ) (B : ℝ) (n : ℕ)
    (hB : 0≤B) (hz : ‖z‖≤B) (hn : B/(n.succ:ℝ)≤1/2) :
    ‖Complex.exp z-∑ j ∈ Finset.range n,z^j/(j.factorial:ℂ)‖ ≤
      B^n/(n.factorial:ℝ)*2 := by
  have h := Complex.exp_bound' (x := z) (n := n)
    ((div_le_div_of_nonneg_right hz (by positivity)).trans hn)
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity))
    (by norm_num)

end
end Goldberg
#print axioms Goldberg.r38_interval_inv
#print axioms Goldberg.r38_interval_sqrt
#print axioms Goldberg.r38_log_enclosure
#print axioms Goldberg.r38_cexp_enclosure
