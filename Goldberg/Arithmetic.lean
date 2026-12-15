import Goldberg.Bounds
namespace Goldberg
noncomputable section

lemma radical_lower (k : ℕ) (r R d : ℝ)
    (hr : 0 ≤ r) (hR : r ≤ R) (hd : 0 ≤ d)
    (hcert : d^2 ≤ 1-R^(2*k)) : d ≤ Real.sqrt (1-r^(2*k)) := by
  have hp : r^(2*k) ≤ R^(2*k) := pow_le_pow_left₀ hr hR _
  have hs : d^2 ≤ 1-r^(2*k) := by linarith
  have hn : 0 ≤ 1-r^(2*k) := le_trans (sq_nonneg d) hs
  have hsq := Real.sq_sqrt hn
  have hsqrt := Real.sqrt_nonneg (1-r^(2*k))
  by_contra h
  have hlt : Real.sqrt (1-r^(2*k)) < d := lt_of_not_ge h
  have hlt2 := pow_lt_pow_left₀ hlt hsqrt (n := 2) (by decide)
  linarith

theorem r4_numeric (r e : ℝ) (hr : 0 ≤ r) (hR : r ≤ (26/1000 : ℝ))
    (he : 0 < e) (hE : e ≤ (1624/10 : ℝ))
    (hslit : (1+Real.sqrt (1-r^(6:ℕ)))^2 ≤ (r*e)^3) : (977/100000 : ℝ) < r := by
  have hd := radical_lower 3 r (26/1000) (9999/10000) hr hR
    (by norm_num) (by norm_num)
  have hsum : (19999/10000 : ℝ) ≤ 1+Real.sqrt (1-r^(6:ℕ)) := by
    change (9999/10000 : ℝ) ≤ Real.sqrt (1-r^(6:ℕ)) at hd
    linarith
  have hp : (19999/10000 : ℝ)^2 ≤ (1+Real.sqrt (1-r^(6:ℕ)))^2 :=
    pow_le_pow_left₀ (by norm_num) hsum _
  have hf : (1587/1000 : ℝ)^3 ≤ (19999/10000 : ℝ)^2 := by norm_num
  exact power_certificate 3 r e (1624/10) (977/100000) (1587/1000)
    (by decide) hr he hE (by norm_num) (by norm_num) (hf.trans (hp.trans hslit))

theorem r5_numeric (r e : ℝ) (hr : 0 ≤ r) (hR : r ≤ (26/1000 : ℝ))
    (he : 0 < e) (hE : e ≤ (5744/100 : ℝ))
    (hslit : (1+Real.sqrt (1-r^(10:ℕ)))^2 ≤ (r*e)^5) : (2297/100000 : ℝ) < r := by
  have hd := radical_lower 5 r (26/1000) (999999/1000000) hr hR
    (by norm_num) (by norm_num)
  have hsum : (1999999/1000000 : ℝ) ≤ 1+Real.sqrt (1-r^(10:ℕ)) := by
    change (999999/1000000 : ℝ) ≤ Real.sqrt (1-r^(10:ℕ)) at hd
    linarith
  have hp : (1999999/1000000 : ℝ)^2 ≤ (1+Real.sqrt (1-r^(10:ℕ)))^2 :=
    pow_le_pow_left₀ (by norm_num) hsum _
  have hf : (13195/10000 : ℝ)^5 ≤ (1999999/1000000 : ℝ)^2 := by norm_num
  exact power_certificate 5 r e (5744/100) (2297/100000) (13195/10000)
    (by decide) hr he hE (by norm_num) (by norm_num) (hf.trans (hp.trans hslit))
end
end Goldberg
#print axioms Goldberg.r4_numeric
#print axioms Goldberg.r5_numeric
