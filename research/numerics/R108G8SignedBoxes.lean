import R107TargetBoxes
import R104G8Finite

namespace Goldberg
open Complex NoWanderingDomains
noncomputable section

/-- Multiplication of a real interval by a signed scalar. -/
theorem r108_mul_fixed (a x l h : ℝ) (hl : l ≤ x) (hh : x ≤ h) :
    min (a*l) (a*h) ≤ a*x ∧ a*x ≤ max (a*l) (a*h) := by
  by_cases ha : 0 ≤ a
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl ha),
      (mul_le_mul_of_nonneg_left hh ha).trans (le_max_right _ _)⟩
  · have ha' : a ≤ 0 := le_of_not_ge ha
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hh ha'),
      (mul_le_mul_of_nonpos_left hl ha').trans (le_max_left _ _)⟩

def r108_prodLo (l h L H : ℝ) : ℝ :=
  min (min (l*L) (l*H)) (min (h*L) (h*H))
def r108_prodHi (l h L H : ℝ) : ℝ :=
  max (max (l*L) (l*H)) (max (h*L) (h*H))

/-- All four corners, valid even when either interval straddles zero. -/
theorem r108_prod_box (x y l h L H : ℝ)
    (hx : l ≤ x ∧ x ≤ h) (hy : L ≤ y ∧ y ≤ H) :
    r108_prodLo l h L H ≤ x*y ∧ x*y ≤ r108_prodHi l h L H := by
  have h1 := r108_mul_fixed l y L H hy.1 hy.2
  have h2 := r108_mul_fixed h y L H hy.1 hy.2
  have h3 := r108_mul_fixed y x l h hx.1 hx.2
  rw [mul_comm y l, mul_comm y h, mul_comm y x] at h3
  exact ⟨(min_le_min h1.1 h2.1).trans h3.1,
    h3.2.trans (max_le_max h1.2 h2.2)⟩

/-- Intersect the actual real DFT interval with the analytic envelope. -/
theorem r108_actual_A (g : ℂ → ℂ) (s : Bool) (n : ℕ)
    (hn : 0 < n) (hn16 : n ≤ 16)
    (hbox : ∀ s n, 0 < n → n ≤ 16 →
      (DFT65_32.lowerQ s n:ℝ) ≤ r79_A g s n ∧
        r79_A g s n ≤ (DFT65_32.upperQ s n:ℝ))
    (hdec : ∀ j : ℤ, j ≠ 0 →
      ‖r55_coeff (fun x => g (x:ℂ)) j‖ ≤ 640*(208/1000:ℝ)^j.natAbs) :
    max (DFT65_32.lowerQ s n:ℝ) (-640*(208/1000:ℝ)^n) ≤ r79_A g s n ∧
      r79_A g s n ≤ min (DFT65_32.upperQ s n:ℝ) (640*(208/1000:ℝ)^n) := by
  let j := r79_signed s n
  have hj : j ≠ 0 := by cases s <;> simp [j,r79_signed,show n ≠ 0 by omega]
  have hnat : j.natAbs = n := by cases s <;> simp [j,r79_signed]
  have hd := hdec j hj
  rw [hnat] at hd
  have ha : |r79_A g s n| ≤ 640*(208/1000:ℝ)^n :=
    (Complex.abs_re_le_norm (r55_coeff (fun x => g (x:ℂ)) j)).trans hd
  have hb := hbox s n hn hn16
  have hc := abs_le.mp ha
  exact ⟨max_le hb.1 (by linarith only [hc.1]),le_min hb.2 hc.2⟩

/-- The signed Taylor coefficient before multiplication by the phase. -/
def r108_D (A : ℤ → ℝ) (n : ℤ) (k : ℕ) : ℝ :=
  if n=0 then (if k=1 then 3 else 0)
  else if n.natAbs ≤ 10 then (n:ℝ)^k*A n else 0

def r108_K (A : ℤ → ℝ) (n : ℤ) (k : ℕ) : ℝ :=
  r108_D A n k-(A 1/3)*r108_D A (n-1) k

/-- Retain dependence at this entry instead of evaluating A1 twice
as independent intervals. -/
theorem r108_cancel_exact (A : ℤ → ℝ) : r108_K A 1 1 = 0 := by
  norm_num [r108_K,r108_D] <;> ring

/-- The endpoint is not zero merely because D(11,k) is zero. -/
theorem r108_endpoint_exact (A : ℤ → ℝ) (k : ℕ) :
    r108_K A 11 k = -(A 1/3)*((10:ℝ)^k*A 10) := by
  norm_num [r108_K,r108_D] <;> ring

/-- Subtract the signed product enclosure before taking the modulus. -/
theorem r108_difference_box (d e a dl dh el eh al ah : ℝ)
    (hd : dl ≤ d ∧ d ≤ dh) (he : el ≤ e ∧ e ≤ eh)
    (ha : al ≤ a ∧ a ≤ ah) :
    dl-r108_prodHi al ah el eh ≤ d-a*e ∧
      d-a*e ≤ dh-r108_prodLo al ah el eh := by
  have hp := r108_prod_box a e al ah el eh ha he
  exact ⟨sub_le_sub hd.1 hp.2,sub_le_sub hd.2 hp.1⟩

/-- Phase bound for a signed real interval, including negative modes.
This is the input form required by the R104 signed projection. -/
theorem r108_shifted_box (v l h E : ℝ) (c : ℂ) (i : Fin 4)
    (n : ℕ) (neg : Bool) (hv : l ≤ v ∧ v ≤ h)
    (hl : r106_lo E i ≤ c.im) (hh : c.im ≤ r106_hi E i)
    (hx : |r107_argument E i n neg| ≤ 4) :
    ‖(v:ℂ)*Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(r79_signed neg n:ℂ)*c)‖ ≤
      max |l| |h| * r107_upperExp (r107_argument E i n neg) := by
  have hab : |v| ≤ max |l| |h| := by
    apply abs_le.mpr
    constructor
    · have hL := le_max_left |l| |h|
      linarith only [hv.1,hL,neg_abs_le l]
    · exact hv.2.trans ((le_abs_self h).trans (le_max_right _ _))
  have hs := r107_actual_shift E i n neg c hl hh hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul hab hs (norm_nonneg _) ((abs_nonneg v).trans hab)

end
end Goldberg

#print axioms Goldberg.r108_mul_fixed
#print axioms Goldberg.r108_prod_box
#print axioms Goldberg.r108_actual_A
#print axioms Goldberg.r108_cancel_exact
#print axioms Goldberg.r108_endpoint_exact
#print axioms Goldberg.r108_difference_box
#print axioms Goldberg.r108_shifted_box
