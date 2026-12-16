import Goldberg.R51Coarse31

namespace Goldberg.R51
noncomputable section
open scoped BigOperators

/-- Both signs of the unperturbed target series under harmonic
extension to the normalized radius R. -/
def twoSidedP : ℝ :=
  (∑ j ∈ Finset.range 8,
    ((pos.getD j 0:ℝ)+(neg.getD j 0:ℝ))/1000*(sig*R)^(j+1))+
    2*640*(b*R)^9/(1-b*R)

theorem r77_twoSidedP_lt : twoSidedP<7/10 := by
  norm_num [twoSidedP,pos,neg,sig,R,b,Finset.sum_range_succ,List.getD]

/-- Using the positive Poisson kernel, a uniform boundary error W
contributes at most W, without a Bessel or negative-moment premise.
The analytic identification of this upper bound remains explicit. -/
theorem r77_direct_poisson_gap (J A w p : ℝ)
    (hA : A≤ -17/10) (hw : w≤W) (hp : p≤twoSidedP)
    (hJ : J≤A+6*Real.pi*E+6*U*R/(1-R)+w+p) :
    J<31/10 := by
  have hpi : Real.pi<(22/7:ℝ) := by linarith only [Real.pi_lt_d4]
  have hpi' := mul_le_mul_of_nonneg_right hpi.le
    (show 0≤6*E by norm_num [E])
  have hw' := hw.trans W_lt.le
  have hp' := hp.trans r77_twoSidedP_lt.le
  have hcap : -(17/10:ℝ)+6*(22/7:ℝ)*E+6*U*R/(1-R)+14/5+7/10<31/10 := by
    norm_num [E,U,R]
  linarith only [hA,hw',hp',hJ,hpi',hcap]

end
end Goldberg.R51

#print axioms Goldberg.R51.r77_twoSidedP_lt
#print axioms Goldberg.R51.r77_direct_poisson_gap
