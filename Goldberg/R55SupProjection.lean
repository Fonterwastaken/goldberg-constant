import Goldberg.R51Coarse31
import Goldberg.R42AliasTail

namespace Goldberg
namespace R55
noncomputable section

/-- Uniform error suffices for the (3,1) certificate. This is the
scalar comparison with the geometric projection cost, rather than
the stronger Wiener-algebra l1 projection bound. -/
theorem sup_jensen_gap (x A w p : ℝ)
    (hA : A ≤ -17/10) (hw : w≤R51.W) (hp : p≤R51.P)
    (hx : x ≤ A+6*Real.pi*R51.E+w+p+
      (R51.R/(1-R51.R))*(3*R51.U+w)+3*R51.r/(1-R51.r)) :
    x < 16/5 := by
  have hpi : Real.pi < (22/7:ℝ) := by linarith only [Real.pi_lt_d4]
  have hE : 0≤6*R51.E := by norm_num [R51.E]
  have hpi' := mul_le_mul_of_nonneg_right hpi.le hE
  have hw' : w≤14/5 := hw.trans R51.W_lt.le
  have hp' : p≤17/50 := hp.trans R51.P_lt.le
  have hR : 0≤R51.R/(1-R51.R) := by norm_num [R51.R]
  have hm := mul_le_mul_of_nonneg_left (add_le_add_left hw' (3*R51.U)) hR
  have hcap : -(17/10:ℝ)+6*(22/7:ℝ)*R51.E+14/5+17/50+
      (R51.R/(1-R51.R))*(3*R51.U+14/5)+3*R51.r/(1-R51.r)<16/5 := by
    norm_num [R51.E,R51.R,R51.U,R51.r]
  linarith only [hA,hw',hp',hx,hpi',hm,hcap]

/-- Every positive frequency of a bounded perturbation may be
bounded separately. The resulting geometric series, rather than
an l1 norm of its Fourier coefficients, suffices here. -/
theorem sup_projection (f : ℕ → ℂ) (C R : ℝ)
    (hC : 0≤C) (hR : 0≤R) (hR1 : R<1)
    (hf : ∀ n, ‖f n‖≤C) :
    Summable (fun n : ℕ => ‖f n‖*R^(n+1)) ∧
      (∑' n : ℕ, ‖f n‖*R^(n+1))≤C*R/(1-R) := by
  have hg : Summable (fun n : ℕ => (C*R)*R^n) :=
    (summable_geometric_of_lt_one hR hR1).mul_left _
  have hb (n : ℕ) : ‖f n‖*R^(n+1)≤(C*R)*R^n := by
    calc
      _ ≤ C*R^(n+1) := mul_le_mul_of_nonneg_right (hf n) (pow_nonneg hR _)
      _ = _ := by rw [pow_succ]; ring
  have hs : Summable (fun n : ℕ => ‖f n‖*R^(n+1)) :=
    hg.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hR _)) hb
  refine ⟨hs,?_⟩
  calc
    _ ≤ ∑' n : ℕ, (C*R)*R^n := hs.tsum_le_tsum hb hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hR hR1,div_eq_mul_inv]

/-- The extra cost of using a uniform bound instead of the
Wiener-algebra norm does not eliminate the contradiction. -/
theorem sup_exclude_scalar (x A w p : ℝ)
    (hA : A≤ -17/10) (hw : w≤R51.W) (hp : p≤R51.P)
    (hx : x ≤ A+6*Real.pi*R51.E+w+p+
      (R51.R/(1-R51.R))*(3*R51.U+w)+3*R51.r/(1-R51.r))
    (hJ : (349/100:ℝ)≤x) : False := by
  have h := sup_jensen_gap x A w p hA hw hp hx
  linarith

end
end R55
end Goldberg

#print axioms Goldberg.R55.sup_jensen_gap
#print axioms Goldberg.R55.sup_projection
#print axioms Goldberg.R55.sup_exclude_scalar

namespace Goldberg
namespace R55
noncomputable section

/-- Rational bound for the unweighted nonnegative-frequency Bessel
projection. Actual Fourier-Bessel application remains separate. -/
theorem r55s_bessel_projection_square :
    (1-(R51.R:ℝ)^2)*(507/500:ℝ)^2 > 1 := by
  norm_num [R51.R]

/-- The sharper negative moment bound uses 1/j ≤ 1/2 for j≥2.
This scalar inequality is conditional on the actual projection. -/
theorem r55s_jensen_gap (x A w p : ℝ)
    (hA : A ≤ -17/10) (hw : w≤R51.W) (hp : p≤R51.P)
    (hx : x ≤ A+6*Real.pi*R51.E+(507/500)*w+p+
      3*R51.U*R51.R*(507/500)+3*(R51.r+R51.r^2/(2*(1-R51.r)))) :
    x < 265/100 := by
  have hpi : Real.pi < (22/7:ℝ) := by linarith only [Real.pi_lt_d4]
  have hE : 0≤6*R51.E := by norm_num [R51.E]
  have hpi' := mul_le_mul_of_nonneg_right hpi.le hE
  have hw' : w≤14/5 := hw.trans R51.W_lt.le
  have hp' : p≤17/50 := hp.trans R51.P_lt.le
  have hcap : -(17/10:ℝ)+6*(22/7:ℝ)*R51.E+(507/500)*(14/5)+17/50+
      3*R51.U*R51.R*(507/500)+3*(R51.r+R51.r^2/(2*(1-R51.r)))<265/100 := by
    norm_num [R51.E,R51.R,R51.U,R51.r]
  linarith only [hA,hw',hp',hx,hpi',hcap]

end
end R55
end Goldberg

#print axioms Goldberg.R55.r55s_bessel_projection_square
#print axioms Goldberg.R55.r55s_jensen_gap
