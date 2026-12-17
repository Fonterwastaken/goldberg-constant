import R85FullTarget
import R106SourceBoxes
import Goldberg.R88G1Table

namespace Goldberg
open Complex NoWanderingDomains
open scoped BigOperators
noncomputable section

def r107_piLo : ℝ := 314159265358979323846/100000000000000000000
def r107_poly (x : ℝ) : ℝ :=
  ∑ j∈Finset.range 16,(x/4)^j/(j.factorial:ℝ)
def r107_upperExp (x : ℝ) : ℝ :=
  if 0≤x then
    (r107_poly x+(x/4)^16*17/((Nat.factorial 16:ℝ)*16))^4
  else 1/(r107_poly (-x))^4

/-- Rational upper bound for the exponential, including negative
arguments. Reciprocal of the positive Taylor LOWER bound is essential. -/
theorem r107_exp_bound (x : ℝ) (hx : |x|≤4) :
    Real.exp x≤r107_upperExp x := by
  have he (y : ℝ) : Real.exp y=(Real.exp (y/4))^4 := by
    rw [← Real.exp_nat_mul]
    congr 1 <;> ring
  unfold r107_upperExp
  split_ifs with h
  · have hx4 : x≤4 := (abs_le.mp hx).2
    rw [he x]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    simpa [r107_poly,mul_div_assoc] using
      Real.exp_bound' (x := x/4) (by linarith) (by linarith) (n := 16) (by decide)
  · have hy : 0≤-x := by linarith
    have hl : r107_poly (-x)≤Real.exp (-x/4) :=
      Real.sum_le_exp_of_nonneg (by linarith) 16
    have hp : 0<r107_poly (-x) := by
      unfold r107_poly
      apply lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
      calc
        _ = ((-x/4)^0/(Nat.factorial 0:ℝ)) := by norm_num
        _ ≤ _ := Finset.single_le_sum (fun j _ => by positivity)
          (Finset.mem_range.mpr (by decide : 0<16))
    have hb := pow_le_pow_left₀ hp.le hl 4
    have hs : 0<(r107_poly (-x))^4 := pow_pos hp _
    have he' : Real.exp x=1/(Real.exp (-x/4))^4 := by
      calc
        _ = Real.exp (-(-x)) := by congr 1 <;> ring
        _ = _ := by rw [Real.exp_neg,he (-x),one_div]
    rw [he']
    exact one_div_le_one_div_of_le hs hb

/-- Product of pi and a signed exponent uses the correct endpoint. -/
theorem r107_pi_upper (x : ℝ) :
    Real.pi*x≤(if 0≤x then r106_pi else r107_piLo)*x := by
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right
      (show Real.pi≤r106_pi by
        unfold r106_pi
        exact Real.pi_lt_d20.le) h
  · exact mul_le_mul_of_nonpos_right
      (show r107_piLo≤Real.pi by
        unfold r107_piLo
        exact Real.pi_gt_d20.le)
      (le_of_not_ge h)

/-- The phase of the complex mean does not enter the norm. -/
theorem r107_shift_norm (j : ℤ) (c : ℂ) :
    ‖Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*c)‖=
      Real.exp (Real.pi*(-2*(j:ℝ)*c.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im] <;> ring

def r107_endpoint (E : ℝ) (i : Fin 4) (n : ℕ) (neg : Bool) : ℝ :=
  if neg then 2*(n:ℝ)*r106_hi E i else -2*(n:ℝ)*r106_lo E i

def r107_argument (E : ℝ) (i : Fin 4) (n : ℕ) (neg : Bool) : ℝ :=
  let x := r107_endpoint E i n neg
  (if 0≤x then r106_pi else r107_piLo)*x

theorem r107_actual_shift (E : ℝ) (i : Fin 4) (n : ℕ) (neg : Bool) (c : ℂ)
    (hl : r106_lo E i≤c.im) (hh : c.im≤r106_hi E i)
    (hx : |r107_argument E i n neg|≤4) :
    ‖Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(r79_signed neg n:ℂ)*c)‖≤
      r107_upperExp (r107_argument E i n neg) := by
  rw [r107_shift_norm]
  apply le_trans (Real.exp_le_exp.mpr ?_) (r107_exp_bound _ hx)
  have he : -2*(r79_signed neg n:ℝ)*c.im≤r107_endpoint E i n neg := by
    cases neg
    · simp [r79_signed,r107_endpoint]
      have h := mul_le_mul_of_nonpos_left hl (show -2*(n:ℝ)≤0 by positivity)
      linarith only [h]
    · simp only [r79_signed,r107_endpoint,if_true,Int.cast_neg,Int.cast_natCast]
      have h := mul_le_mul_of_nonneg_left hh (show 0≤2*(n:ℝ) by positivity)
      linarith only [h]
  exact (mul_le_mul_of_nonneg_left he Real.pi_pos.le).trans (r107_pi_upper _)

theorem r107_norm_from_real_box (z : ℂ) (l h M : ℝ)
    (hz : z.im=0) (hl : l≤z.re) (hh : z.re≤h) (hM : ‖z‖≤M) :
    ‖z‖≤min (max |l| |h|) M := by
  apply le_min _ hM
  have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hz]
  conv_lhs => rw [he,Complex.norm_real,Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have h := le_max_left |l| |h|
    linarith [neg_abs_le l]
  · exact hh.trans ((le_abs_self h).trans (le_max_right _ _))

def r107_G1_A (s : Bool) (n : ℕ) : ℝ :=
  min (max |(DFT65_21.lowerQ s n:ℝ)| |(DFT65_21.upperQ s n:ℝ)|)
    (1500*(82/1000:ℝ)^n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r107_G1_table (i : Fin 4) (n : ℕ) (hn : 0<n) (hn4 : n≤4) (neg : Bool) :
    |r107_argument (15359/100000) i n neg|≤4 ∧
    r107_G1_A neg n*r107_upperExp (r107_argument (15359/100000) i n neg)*
      (10^9:ℝ)≤((ShortG1.r88_boxA.getD i.val []).getD
        (if neg then 4-n else 4+n) 0:ℝ) := by
  fin_cases i <;> interval_cases n <;> cases neg <;>
    norm_num [r107_G1_A,r107_upperExp,r107_poly,r107_argument,r107_endpoint,
      r107_piLo,r106_pi,r106_lo,r106_hi,DFT65_21.lowerQ,DFT65_21.upperQ,
      ShortG1.r88_boxA,List.getD,Finset.sum_range_succ,Nat.factorial]

/-- Same actual target coefficients and same shift interval as the
source certificate, with no supplied shifted coefficient array. -/
theorem r107_G1_actual_target (g : ℂ → ℂ) (c : ℂ) (i : Fin 4)
    (hl : r106_lo (15359/100000) i≤c.im)
    (hh : c.im≤r106_hi (15359/100000) i)
    (hbox : ∀ s n,0<n → n≤16 →
      (DFT65_21.lowerQ s n:ℝ)≤r79_A g s n ∧
      r79_A g s n≤(DFT65_21.upperQ s n:ℝ))
    (hdec : ∀ j : ℤ,j≠0 → ‖r55_coeff (fun x => g (x:ℂ)) j‖≤1500*(82/1000:ℝ)^j.natAbs)
    (hreal : ∀ j : ℤ,j≠0 → (r55_coeff (fun x => g (x:ℂ)) j).im=0) :
    ∀ n : ℕ,0<n → n≤4 → ∀ neg : Bool,
      ‖r55_coeff (fun x => g (x:ℂ)) (r79_signed neg n)*
        Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(r79_signed neg n:ℂ)*c)‖*
        (10^9:ℝ)≤((ShortG1.r88_boxA.getD i.val []).getD
          (if neg then 4-n else 4+n) 0:ℝ) := by
  intro n hn hn4 neg
  let j := r79_signed neg n
  let z := r55_coeff (fun x => g (x:ℂ)) j
  have hj : j≠0 := by cases neg <;> simp [j,r79_signed,show n≠0 by omega]
  have hnat : j.natAbs=n := by cases neg <;> simp [j,r79_signed]
  have hb := hbox neg n hn (by omega)
  have hd := hdec j hj
  rw [hnat] at hd
  have hz : ‖z‖≤r107_G1_A neg n :=
    r107_norm_from_real_box z _ _ _ (hreal j hj) hb.1 hb.2 hd
  have ht := r107_G1_table i n hn hn4 neg
  have hshift := r107_actual_shift (15359/100000) i n neg c hl hh ht.1
  have hmul := mul_le_mul hz hshift (norm_nonneg _) ((norm_nonneg z).trans hz)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hmul (by norm_num)).trans ht.2

end
end Goldberg

#print axioms Goldberg.r107_exp_bound
#print axioms Goldberg.r107_pi_upper
#print axioms Goldberg.r107_shift_norm
#print axioms Goldberg.r107_actual_shift
#print axioms Goldberg.r107_norm_from_real_box
#print axioms Goldberg.r107_G1_table
#print axioms Goldberg.r107_G1_actual_target
