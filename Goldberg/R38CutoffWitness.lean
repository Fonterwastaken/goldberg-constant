import Goldberg.R37MuScalar

namespace Goldberg
noncomputable section

/-- For the cutoff, only one two-point witness is required.
There is no need to identify the infimum with the radius of that
witness or formalize the optimality part of BE Theorem 1.5. -/
theorem r38_cutoff_from_witness (c : Configuration) (H : ℝ)
    (hq : c.q=2) (hH1 : H≤1)
    (hcomp : Real.sqrt 2*(4516288311/6601000000:ℝ)≤H)
    (hc : c.Encloses (Real.tan (Real.pi*(1-H)/4))) :
    μ<(51/2000:ℝ) := by
  exact (two_point_bound c _ hq hc).trans_lt
    (r37_mu_trig_cutoff H (mu_barrier_center.trans_le hcomp) hH1)

end
end Goldberg
#print axioms Goldberg.r38_cutoff_from_witness
