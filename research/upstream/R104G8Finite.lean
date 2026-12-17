import R103G8Jensen
import Goldberg.R104ScaledSoundness

namespace Goldberg
open Complex Metric Set NoWanderingDomains
open scoped BigOperators
noncomputable section

/-- Finite polynomial for the nonnegative Laurent modes. -/
def r104_pos (p : ℕ → ℂ) (M : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (M+1), p j*z^j

/-- Negative modes, indexed from -1. -/
def r104_neg (q : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (N+1), q j*z^(j+1)

def r104_poly (p q : ℕ → ℂ) (M N : ℕ) (z : ℂ) : ℂ :=
  r104_pos p M z+r104_neg q N z⁻¹

def r104_proj (w a : ℂ) (f : ℂ → ℂ) : ℂ :=
  Real.circleAverage (fun z => z*(r103_q w z-a)*f z) 0 1

theorem r104_pos_diff (p : ℕ → ℂ) (M : ℕ) :
    Differentiable ℂ (r104_pos p M) := by
  unfold r104_pos
  apply Differentiable.fun_sum
  intro i hi
  exact (differentiable_const _).mul (differentiable_id.pow i)

theorem r104_neg_diff (q : ℕ → ℂ) (N : ℕ) :
    Differentiable ℂ (r104_neg q N) := by
  unfold r104_neg
  apply Differentiable.fun_sum
  intro i hi
  exact (differentiable_const _).mul (differentiable_id.pow (i+1))

theorem r104_neg_zero (q : ℕ → ℂ) (N : ℕ) :
    r104_neg q N 0=0 := by
  simp [r104_neg]

theorem r104_neg_deriv (q : ℕ → ℂ) (N : ℕ) :
    deriv (r104_neg q N) 0=q 0 := by
  have h (j : ℕ) (hj : j∈Finset.range (N+1)) :
      HasDerivAt (fun z : ℂ => q j*z^(j+1))
        (q j*(((j+1:ℕ):ℂ)*(0:ℂ)^j)) 0 := by
    simpa only [Nat.add_sub_cancel] using
      (hasDerivAt_pow (j+1) (0:ℂ)).const_mul (q j)
  have hd := HasDerivAt.fun_sum h
  change HasDerivAt (r104_neg q N)
    (∑ j∈Finset.range (N+1),q j*(((j+1:ℕ):ℂ)*(0:ℂ)^j)) 0 at hd
  rw [hd.deriv]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hne
    simp [zero_pow hne]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.succ_pos N))).elim

theorem r104_poly_cont (p q : ℕ → ℂ) (M N : ℕ) :
    ContinuousOn (r104_poly p q M N) (sphere (0:ℂ) 1) := by
  unfold r104_poly
  apply (r104_pos_diff p M).continuous.continuousOn.add
  apply (r104_neg_diff q N).continuous.comp_continuousOn
  apply continuousOn_id.inv₀
  intro z hz
  change z≠0
  have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
  exact norm_ne_zero_iff.mp (by rw [hn]; norm_num)

/-- Exact finite evaluation of the same joint kernel as R103.
It retains the signed cancellation before taking any absolute value. -/
theorem r104_poly_projection (p q : ℕ → ℂ) (M N : ℕ) (w a : ℂ)
    (hw : w∈ball (0:ℂ) 1) :
    r104_proj w a (r104_poly p q M N)=
      (p 0-a*q 0)+∑ j∈Finset.range M,p (j+1)*w^(j+1) := by
  let L := r104_pos p M
  let U := r104_neg q N
  let P := r104_poly p q M N
  have hL : DifferentiableOn ℂ L (closedBall (0:ℂ) 1) :=
    (r104_pos_diff p M).differentiableOn
  have hU : DifferentiableOn ℂ U (closedBall (0:ℂ) 1) :=
    (r104_neg_diff q N).differentiableOn
  have hP : ContinuousOn P (sphere (0:ℂ) 1) := r104_poly_cont p q M N
  have hdec : ∀ z∈sphere (0:ℂ) 1,P z=L z+U z⁻¹ := fun _ _ => rfl
  have h := r103_joint_functional P L U w a hL hU hP hdec hw
  change r104_proj w a P=L w+U 0-a*Real.circleAverage (fun z => z*P z) 0 1 at h
  rw [r102_negative_moment P L U hL hU hP hdec] at h
  change r104_proj w a P=r104_pos p M w+r104_neg q N 0-a*deriv (r104_neg q N) 0 at h
  rw [r104_neg_zero,r104_neg_deriv,add_zero] at h
  rw [h]
  unfold r104_pos
  rw [Finset.sum_range_succ']
  simp only [pow_zero,mul_one]
  ring

/-- A genuine uniform error on the circle yields the finite G8
upper bound, with exactly the same signed term p0-a*q0. -/
theorem r104_finite_approx_bound (g : ℂ → ℂ) (p q : ℕ → ℂ)
    (M N : ℕ) (w a : ℂ) (R η B : ℝ)
    (hR : 0≤R) (hR1 : R<1) (hw : ‖w‖≤R)
    (hη : 0≤η) (hB : 0<B)
    (hB2 : 1/(1-‖w‖^2)+‖a‖^2≤B^2)
    (hg : ContinuousOn g (sphere (0:ℂ) 1))
    (herr : ∀ z∈sphere (0:ℂ) 1,‖g z-r104_poly p q M N z‖≤η) :
    (r104_proj w a g).re≤(p 0-a*q 0).re+
      (∑ j∈Finset.range M,‖p (j+1)‖*R^(j+1))+η*B := by
  let P := r104_poly p q M N
  let e : ℂ → ℂ := fun z => g z-P z
  have hP : ContinuousOn P (sphere (0:ℂ) 1) := r104_poly_cont p q M N
  have he : ContinuousOn e (sphere (0:ℂ) 1) := hg.sub hP
  have hw1 := hw.trans_lt hR1
  have hw' : w∈ball (0:ℂ) 1 := by simpa [mem_ball,dist_zero_right] using hw1
  have hk : ContinuousOn (fun z => z*(r103_q w z-a)) (sphere (0:ℂ) 1) :=
    continuous_id.continuousOn.mul ((r103_q_continuous w hw1).sub continuousOn_const)
  have hsplit : r104_proj w a g=r104_proj w a P+r104_proj w a e := by
    unfold r104_proj
    calc
      _ = Real.circleAverage (fun z =>
          z*(r103_q w z-a)*P z+z*(r103_q w z-a)*e z) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z _
        dsimp [e]
        ring
      _ = _ := by
        exact Real.circleAverage_fun_add ((hk.mul hP).circleIntegrable (by norm_num))
          ((hk.mul he).circleIntegrable (by norm_num))
  have hb := r103_joint_error w a e η B hw1 hη hB hB2 he herr
  change ‖r104_proj w a e‖≤η*B at hb
  have hre := (Complex.re_le_norm (r104_proj w a e)).trans hb
  have hsum : (∑ j∈Finset.range M,p (j+1)*w^(j+1)).re≤
      ∑ j∈Finset.range M,‖p (j+1)‖*R^(j+1) := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw (j+1))
      (norm_nonneg _)
  rw [hsplit,r104_poly_projection p q M N w a hw',Complex.add_re,Complex.add_re]
  linarith only [hre,hsum]

/-- The signed finite cancellation identity in R74. n ranges from
-offset to N-1-offset; extend the sum by the shifted upper endpoint.
D N=0, whereas its predecessor is intentionally retained.
The complex phase xi is arbitrary and need not be real. -/
theorem r104_signed_cancellation (N : ℕ) (D : ℕ → ℂ)
    (V : ℤ → ℂ) (xi a : ℂ) (offset : ℤ)
    (hxi : xi≠0) (hD : D N=0) :
    (∑ i∈Finset.range N,D i*xi^((i:ℤ)-offset)*V (offset-(i:ℤ)))-
      (a*xi)*(∑ i∈Finset.range N,D i*xi^((i:ℤ)-offset)*V (offset-(i:ℤ)-1)) =
    ∑ i∈Finset.range (N+1),
      (D i-a*(if i=0 then 0 else D (i-1)))*xi^((i:ℤ)-offset)*V (offset-(i:ℤ)) := by
  let F : ℕ → ℂ := fun i => D i*xi^((i:ℤ)-offset)*V (offset-(i:ℤ))
  let G : ℕ → ℂ := fun i =>
    a*(if i=0 then 0 else D (i-1))*xi^((i:ℤ)-offset)*V (offset-(i:ℤ))
  have hF : (∑ i∈Finset.range (N+1),F i)=∑ i∈Finset.range N,F i := by
    rw [Finset.sum_range_succ]
    simp [F,hD]
  have hG0 : G 0=0 := by simp [G]
  have hG : (∑ i∈Finset.range (N+1),G i)=
      (a*xi)*(∑ i∈Finset.range N,D i*xi^((i:ℤ)-offset)*V (offset-(i:ℤ)-1)) := by
    rw [Finset.sum_range_succ',hG0,add_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hz : ((i+1:ℕ):ℤ)-offset=((i:ℤ)-offset)+1 := by push_cast; ring
    have hv : offset-((i+1:ℕ):ℤ)=offset-(i:ℤ)-1 := by push_cast; ring
    simp only [G,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [hz,hv,zpow_add₀ hxi,zpow_one]
    ring
  calc
    _ = (∑ i∈Finset.range (N+1),F i)-(∑ i∈Finset.range (N+1),G i) := by
      rw [hF,hG] <;> rfl
    _ = ∑ i∈Finset.range (N+1),F i-G i := (Finset.sum_sub_distrib).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [F,G]
      ring

/-- Connect the signed cancellation to the actual exact convolution
recurrence and the same outward-rounded integer products as R74. -/
theorem r104_cancelled_scaled_degree (N : ℕ) (D : ℕ → ℂ)
    (s : Finset ℤ) (U : ℤ → ℂ) (Ub : ℤ → ℕ)
    (scale k : ℕ) (xi a : ℂ) (offset : ℤ) (K : ℕ → ℕ)
    (hs : 0<scale) (hxi : xi≠0) (hD : D N=0)
    (hU : ∀ i,‖U i‖*(scale:ℝ)≤(Ub i:ℝ))
    (hK : ∀ i∈Finset.range (N+1),
      ‖(D i-a*(if i=0 then 0 else D (i-1)))*xi^((i:ℤ)-offset)‖*
        (scale:ℝ)≤(K i:ℝ)) :
    let V := CertificateSoundness.exactCoeff s U k
    ‖(∑ i∈Finset.range N,D i*xi^((i:ℤ)-offset)*V (offset-(i:ℤ)))-
      (a*xi)*(∑ i∈Finset.range N,D i*xi^((i:ℤ)-offset)*V (offset-(i:ℤ)-1))‖*
      (scale:ℝ)≤((∑ i∈Finset.range (N+1),ShortG1.ceilDiv
        (K i*CertificateSoundness.intCoeff s Ub scale k (offset-(i:ℤ))) scale:ℕ):ℝ) := by
  dsimp only
  rw [r104_signed_cancellation N D (CertificateSoundness.exactCoeff s U k)
    xi a offset hxi hD]
  exact CertificateSoundness.r104_taylor_scaled_sum (Finset.range (N+1))
    s U Ub scale k
    (fun i => (D i-a*(if i=0 then 0 else D (i-1)))*xi^((i:ℤ)-offset))
    K (fun i => offset-(i:ℤ)) hs hU hK

end
end Goldberg

#print axioms Goldberg.r104_pos_diff
#print axioms Goldberg.r104_neg_diff
#print axioms Goldberg.r104_neg_zero
#print axioms Goldberg.r104_neg_deriv
#print axioms Goldberg.r104_poly_cont
#print axioms Goldberg.r104_poly_projection
#print axioms Goldberg.r104_finite_approx_bound
#print axioms Goldberg.r104_signed_cancellation

#print axioms Goldberg.r104_cancelled_scaled_degree
