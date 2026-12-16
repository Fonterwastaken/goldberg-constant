import ActualSourceWinding
import R96SourceMass
import Mathlib.Analysis.Real.Pi.Bounds

namespace Goldberg
open Complex NoWanderingDomains
noncomputable section

private def r96_expUpper (x : ℝ) : ℝ :=
  (∑ j∈Finset.range 12,x^j/(j.factorial:ℝ))+
    x^12*13/((Nat.factorial 12:ℝ)*12)

private theorem r96_exp_upper4 (x : ℝ) (hx : 0≤x) (hx4 : x≤4) :
    Real.exp x≤(r96_expUpper (x/4))^4 := by
  have h := Real.exp_bound' (x := x/4) (by linarith) (by linarith)
    (n := 12) (by decide)
  have he : Real.exp x=(Real.exp (x/4))^4 := by
    rw [← Real.exp_nat_mul]
    congr 1 <;> ring
  rw [he]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  simpa [r96_expUpper] using h

theorem r96_log21_lower : (1762747/1000000:ℝ)<Real.log (3+Real.sqrt 8) := by
  apply (Real.lt_log_iff_exp_lt (by positivity)).2
  have hs : (28284271/10000000:ℝ)<Real.sqrt 8 := by
    have hh := Real.sq_sqrt (show (0:ℝ)≤8 by norm_num)
    have h0 := Real.sqrt_nonneg (8:ℝ)
    by_contra! hbad
    have hsq := pow_le_pow_left₀ h0 hbad 2
    norm_num at hsq
    linarith only [hh,hsq]
  have h := r96_exp_upper4 (1762747/1000000) (by norm_num) (by norm_num)
  exact h.trans_lt ((by norm_num [r96_expUpper,Finset.sum_range_succ,Nat.factorial] :
    (r96_expUpper ((1762747/1000000:ℝ)/4))^4<3+28284271/10000000).trans
      (add_lt_add_left hs 3))

theorem r96_log32_lower : (2292431/1000000:ℝ)<Real.log (5+Real.sqrt 24) := by
  apply (Real.lt_log_iff_exp_lt (by positivity)).2
  have hs : (48989794/10000000:ℝ)<Real.sqrt 24 := by
    have hh := Real.sq_sqrt (show (0:ℝ)≤24 by norm_num)
    have h0 := Real.sqrt_nonneg (24:ℝ)
    by_contra! hbad
    have hsq := pow_le_pow_left₀ h0 hbad 2
    norm_num at hsq
    linarith only [hh,hsq]
  have h := r96_exp_upper4 (2292431/1000000) (by norm_num) (by norm_num)
  exact h.trans_lt ((by norm_num [r96_expUpper,Finset.sum_range_succ,Nat.factorial] :
    (r96_expUpper ((2292431/1000000:ℝ)/4))^4<5+48989794/10000000).trans
      (add_lt_add_left hs 5))

theorem r96_log_radius_lower : (3669076/1000000:ℝ)<Real.log (2000/51:ℝ) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).2
  exact (r96_exp_upper4 (3669076/1000000) (by norm_num) (by norm_num)).trans_lt
    (by norm_num [r96_expUpper,Finset.sum_range_succ,Nat.factorial])

private theorem r96_width_upper (L l : ℝ) (hl : 0<l) (hL : l≤L) :
    Real.pi/(4*L)-r73_sourceH (51/2000) ≤
      (3141593/1000000:ℝ)/(4*l)-(3669076/1000000)/(4*(3141593/1000000)) := by
  have hp := Real.pi_lt_d6
  have h1 : Real.pi/(4*L)≤(3141593/1000000:ℝ)/(4*l) := by
    apply (div_le_div_of_nonneg_right hp.le (by linarith : 0≤4*L)).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith only [hL]
  have he : r73_sourceH (51/2000)=Real.log (2000/51:ℝ)/(4*Real.pi) := by
    unfold r73_sourceH
    rw [← Real.log_inv]
    norm_num
  have h2 : (3669076/1000000:ℝ)/(4*(3141593/1000000))≤
      r73_sourceH (51/2000) := by
    rw [he]
    apply (div_le_div_of_nonneg_left (by norm_num)
      (by positivity : 0<4*Real.pi) (by linarith only [hp])).trans
    exact div_le_div_of_nonneg_right r96_log_radius_lower.le (by positivity)
  linarith only [h1,h2]

theorem r96_width21 : r66_H21-r73_sourceH (51/2000)≤(15359/100000:ℝ) := by
  have h := r96_width_upper (Real.log (3+Real.sqrt 8)) (1762747/1000000)
    (by norm_num) r96_log21_lower.le
  unfold r66_H21 r66_L21
  rw [show (2*(2*Real.log (3+Real.sqrt 8)))=4*Real.log (3+Real.sqrt 8) by ring]
  exact h.trans (by norm_num)

theorem r96_width32 : r64_H31-r73_sourceH (51/2000)≤(5063/100000:ℝ) := by
  have h := r96_width_upper (Real.log (5+Real.sqrt 24)) (2292431/1000000)
    (by norm_num) r96_log32_lower.le
  unfold r64_H31 r64_L31
  rw [show (2*(2*Real.log (5+Real.sqrt 24)))=4*Real.log (5+Real.sqrt 24) by ring]
  exact h.trans (by norm_num)

theorem r96_source_radius :
    Real.exp (-(2*Real.pi)*r73_sourceH (51/2000))≤(159688/1000000:ℝ) := by
  let q := Real.exp (-(2*Real.pi)*r73_sourceH (51/2000))
  have hp := Real.exp_pos (-(2*Real.pi)*r73_sourceH (51/2000))
  have he : q^2=(51/2000:ℝ) := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    have ha : (2:ℝ)*(-(2*Real.pi)*r73_sourceH (51/2000))=Real.log (51/2000:ℝ) := by
      unfold r73_sourceH
      field_simp [Real.pi_ne_zero] <;> ring
    rw [ha,Real.exp_log (by norm_num)]
  change q≤_
  change 0<q at hp
  by_contra! hbad
  have hsq := pow_lt_pow_left₀ hbad (by norm_num : (0:ℝ)≤159688/1000000) (n := 2) (by decide)
  norm_num at hsq
  linarith only [hsq,he]

def r96_mass (E R : ℝ) (N : ℕ) : ℝ :=
  8*Real.pi*E/(1-R^4)*(R^(N+1)/(1-R)+R^(3*(N+1))/(1-R^3))

private theorem r96_mass_bound (E R : ℝ) (N : ℕ)
    (hE : 0≤E) (hR : 0≤R) (hR1 : R<1) :
    r96_mass E R N≤
      8*(22/7:ℝ)*E/(1-R^4)*(R^(N+1)/(1-R)+R^(3*(N+1))/(1-R^3)) := by
  have hp : Real.pi≤(22/7:ℝ) := by linarith only [Real.pi_lt_d4]
  unfold r96_mass
  have hd4 : 0<1-R^4 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hR1 hR (n := 4) (by decide))
  have hd3 : 0<1-R^3 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hR1 hR (n := 3) (by decide))
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤8)) hE
  have h' := div_le_div_of_nonneg_right h hd4.le
  exact mul_le_mul_of_nonneg_right h' (by positivity)

theorem r96_G1_mass :
    r96_mass (15359/100000) (159688/1000000) 0<76/100 ∧
    r96_mass (15359/100000) (159688/1000000) 3<3/1000 := by
  constructor
  · exact (r96_mass_bound _ _ 0 (by norm_num) (by norm_num) (by norm_num)).trans_lt (by norm_num)
  · exact (r96_mass_bound _ _ 3 (by norm_num) (by norm_num) (by norm_num)).trans_lt (by norm_num)

theorem r96_G8_mass :
    r96_mass (5063/100000) (159688/1000000) 0<26/100 ∧
    r96_mass (5063/100000) (159688/1000000) 6<1/100000 := by
  constructor
  · exact (r96_mass_bound _ _ 0 (by norm_num) (by norm_num) (by norm_num)).trans_lt (by norm_num)
  · exact (r96_mass_bound _ _ 6 (by norm_num) (by norm_num) (by norm_num)).trans_lt (by norm_num)

end
end Goldberg

#print axioms Goldberg.r96_log21_lower
#print axioms Goldberg.r96_log32_lower
#print axioms Goldberg.r96_log_radius_lower
#print axioms Goldberg.r96_width21
#print axioms Goldberg.r96_width32
#print axioms Goldberg.r96_source_radius
#print axioms Goldberg.r96_G1_mass
#print axioms Goldberg.r96_G8_mass
