import R96SourceScalars

namespace Goldberg
open scoped BigOperators
noncomputable section

private def r105_expUpper (x : ℝ) : ℝ :=
  (∑ j∈Finset.range 12,x^j/(j.factorial:ℝ))+
    x^12*13/((Nat.factorial 12:ℝ)*12)

private theorem r105_exp_upper (x : ℝ) (hx : 0≤x) (hx1 : x≤1) :
    Real.exp x≤r105_expUpper x := by
  simpa [r105_expUpper] using
    Real.exp_bound' (x := x) hx hx1 (n := 12) (by decide)

theorem r105_shift21 : Real.exp (2*Real.pi*(15359/100000:ℝ))≤263/100 := by
  have ha : 2*Real.pi*(15359/100000:ℝ)≤2*(3141593/1000000:ℝ)*(15359/100000) := by
    linarith only [Real.pi_lt_d6]
  exact (Real.exp_le_exp.mpr ha).trans
    ((r105_exp_upper _ (by norm_num) (by norm_num)).trans
      (by norm_num [r105_expUpper,Finset.sum_range_succ,Nat.factorial]))

theorem r105_shift32 : Real.exp (2*Real.pi*(5063/100000:ℝ))≤1376/1000 := by
  have ha : 2*Real.pi*(5063/100000:ℝ)≤2*(3141593/1000000:ℝ)*(5063/100000) := by
    linarith only [Real.pi_lt_d6]
  exact (Real.exp_le_exp.mpr ha).trans
    ((r105_exp_upper _ (by norm_num) (by norm_num)).trans
      (by norm_num [r105_expUpper,Finset.sum_range_succ,Nat.factorial]))

theorem r105_decay21 : (82/1000:ℝ)*(263/100)*Real.exp (76/100)≤47/100 := by
  exact (mul_le_mul_of_nonneg_left (r105_exp_upper (76/100) (by norm_num) (by norm_num))
    (by norm_num)).trans (by norm_num [r105_expUpper,Finset.sum_range_succ,Nat.factorial])

theorem r105_decay32 : (208/1000:ℝ)*(1376/1000)*Real.exp (26/100)≤38/100 := by
  exact (mul_le_mul_of_nonneg_left (r105_exp_upper (26/100) (by norm_num) (by norm_num))
    (by norm_num)).trans (by norm_num [r105_expUpper,Finset.sum_range_succ,Nat.factorial])

theorem r105_source_tail32 :
    r96_mass (5063/100000) (159688/1000000) 6≤(4014/1000000000:ℝ) := by
  have hp : Real.pi≤(22/7:ℝ) := by linarith only [Real.pi_lt_d4]
  unfold r96_mass
  calc
    _ ≤ 8*(22/7:ℝ)*(5063/100000)/(1-(159688/1000000:ℝ)^4)*
      ((159688/1000000:ℝ)^7/(1-159688/1000000)+
        (159688/1000000:ℝ)^21/(1-(159688/1000000:ℝ)^3)) := by
        gcongr
    _ ≤ _ := by norm_num

end
end Goldberg

#print axioms Goldberg.r105_shift21
#print axioms Goldberg.r105_shift32
#print axioms Goldberg.r105_decay21
#print axioms Goldberg.r105_decay32
#print axioms Goldberg.r105_source_tail32
