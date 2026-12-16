import Goldberg.R35JensenLower

namespace Goldberg
namespace R51
noncomputable section
open scoped BigOperators

/-- Outward-rounded positive and negative mode magnitudes for the
R50 20-point certificate, in units of 1/1000. Their identification
with actual analytic coefficients remains a separate obligation. -/
def pos : List ℕ := [726,178,15,3,1,1,1,1]
def neg : List ℕ := [2313,310,31,5,1,1,1,1]
def R : ℝ := 159688/1000000
def r : ℝ := 51/2000
def E : ℝ := 5063/100000
def U : ℝ := 26/100
def sig : ℝ := 1376/1000
def b : ℝ := 38/100
def tail : ℝ := 640*b^9/(1-b)

def W : ℝ := (∑ j ∈ Finset.range 8,
    ((pos.getD j 0:ℝ)+(neg.getD j 0:ℝ))/1000 *
      sig^(j+1)*((13/10:ℝ)^(j+1)-1)) + 2*tail

def P : ℝ := (∑ j ∈ Finset.range 8,
    (pos.getD j 0:ℝ)/1000 * sig^(j+1)*R^(j+1)) + tail

theorem exp_U : Real.exp U < 13/10 := by
  unfold U
  apply lt_of_le_of_lt (Real.exp_bound' (x := (26/100:ℝ))
    (by norm_num) (by norm_num) (n := 8) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_nU (n : ℕ) : Real.exp ((n:ℝ)*U) ≤ (13/10:ℝ)^n := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_U.le _

theorem W_lt : W < 14/5 := by
  norm_num [W,tail,b,sig,pos,neg,Finset.sum_range_succ,List.getD]

theorem P_lt : P < 17/50 := by
  norm_num [P,tail,b,sig,R,pos,Finset.sum_range_succ,List.getD]

/-- End of the scalar argument. Only the two actual Fourier
majorizations and the constant coefficient box are needed.
No assumption of the final upper bound is made. -/
theorem jensen_gap (x A w p : ℝ)
    (hA : A ≤ -17/10) (hw : w≤W) (hp : p≤P)
    (hx : x ≤ A+6*Real.pi*E+w+p+R*(3*U+w)+3*r/(1-r)) :
    x < 31/10 := by
  have hpi : Real.pi < (22/7:ℝ) := by linarith only [Real.pi_lt_d4]
  have hE : 0≤6*E := by norm_num [E]
  have hpi' := mul_le_mul_of_nonneg_right hpi.le hE
  have hw' : w≤14/5 := hw.trans W_lt.le
  have hp' : p≤17/50 := hp.trans P_lt.le
  have hR : 0≤R := by norm_num [R]
  have hm := mul_le_mul_of_nonneg_left (add_le_add_left hw' (3*U)) hR
  have hcap : -(17/10:ℝ)+6*(22/7:ℝ)*E+14/5+17/50+
      R*(3*U+14/5)+3*r/(1-r)<31/10 := by norm_num [E,R,U,r]
  linarith only [hA,hw',hp',hx,hpi',hm,hcap]

theorem exclude_scalar (x A w p : ℝ)
    (hA : A≤ -17/10) (hw : w≤W) (hp : p≤P)
    (hx : x ≤ A+6*Real.pi*E+w+p+R*(3*U+w)+3*r/(1-r))
    (hJ : (349/100:ℝ)≤x) : False := by
  have h := jensen_gap x A w p hA hw hp hx
  linarith

end
end R51
end Goldberg

#print axioms Goldberg.R51.exp_U
#print axioms Goldberg.R51.exp_nU
#print axioms Goldberg.R51.W_lt
#print axioms Goldberg.R51.P_lt
#print axioms Goldberg.R51.jensen_gap
#print axioms Goldberg.R51.exclude_scalar
