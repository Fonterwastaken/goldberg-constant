import Problem1bBulkUnique

/- Quantitative boundary-selection lemmas. In contrast with convergence
   on fixed compact subsets, these estimates remain valid at moving
   points approaching the boundary. -/
namespace Goldberg1bBoundary
open Complex Set Metric Filter NoWanderingDomains
open scoped Topology
set_option maxHeartbeats 1000000

theorem schwarz_deficit_ratio (t p a : ℝ)
    (ht : 0 ≤ t) (ht1 : t < 1) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : a ≤ (p+t)/(1+p*t)) :
    (1+t)/(1+p*t) ≤ (1-t*a)/(1-t) := by
  have hd : 0 < 1+p*t := by positivity
  have hb := (le_div_iff₀ hd).mp ha
  have hmul := mul_le_mul_of_nonneg_left hb ht
  apply (div_le_div_iff₀ hd (sub_pos.mpr ht1)).mpr
  nlinarith only [hmul]

/-- A moving-point version of Schwarz–Pick. If the image deficit is
    O(1-t), then the difference from the central value goes to zero
    as the central value approaches the unit circle. -/
theorem moving_schwarz_control (u v : ℂ) (t C : ℝ)
    (ht : 0 ≤ t) (ht1 : t < 1) (hC : 0 ≤ C)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hsp : ‖u-v‖ ≤ t*‖1-(starRingEnd ℂ) v*u‖)
    (hdef : 1-‖u‖ ≤ C*(1-t)) :
    ‖u-v‖^2 ≤ 2*C*(1-‖v‖^2) := by
  let a := ‖u‖
  let b := ‖v‖
  let A := ‖u-v‖
  let D := ‖1-(starRingEnd ℂ) v*u‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hID : D^2=A^2+(1-a^2)*(1-b^2) := norm_one_sub_conj_mul_sq u v
  have hs : A^2 ≤ t^2*D^2 := by
    change A ≤ t*D at hsp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsp) (show 0 ≤ t*D+A by positivity)]
  have he : (1-t^2)*A^2 ≤ t^2*(1-a^2)*(1-b^2) := by
    have hh := congrArg (fun x : ℝ => t^2*x) hID
    change t^2*D^2=t^2*(A^2+(1-a^2)*(1-b^2)) at hh
    nlinarith only [hs,hh]
  have ha2 : 0 ≤ 1-a^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+a by positivity)]
  have hb2 : 0 ≤ 1-b^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 1+b by positivity)]
  have hta : t^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht1.le) (show 0 ≤ 1+t by positivity)]
  have hda : 1-a^2 ≤ 2*C*(1-t) := by
    have hh := mul_le_mul_of_nonneg_right (show 1+a ≤ 2 by linarith) (sub_nonneg.mpr hu)
    have hh' := mul_le_mul_of_nonneg_left hdef (show 0 ≤ (2:ℝ) by norm_num)
    nlinarith only [hh,hh']
  have h1 := mul_le_mul_of_nonneg_right hta (mul_nonneg ha2 hb2)
  have h2 := mul_le_mul_of_nonneg_right hda hb2
  have h3 : (1-t)*A^2 ≤ (1-t^2)*A^2 := by
    have hh : 1-t ≤ 1-t^2 := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht1.le)]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have hh : (1-t)*A^2 ≤ (1-t)*(2*C*(1-b^2)) := by
    nlinarith only [h1,h2,h3,he]
  exact le_of_mul_le_mul_left hh (sub_pos.mpr ht1)

/-- The deficit of the factor ω(q)/q is no larger than the total
    deficit of ω(q), without any division by the small quantity. -/
theorem factor_deficit_le (t a : ℝ) (ht : t ≤ 1) (ha : 0 ≤ a) :
    1-a ≤ 1-t*a := by
  linarith [mul_le_mul_of_nonneg_right ht ha]


/-- The factor ω(z)/z has the Schwarz–Pick inequality even in the
    equality case where it is a constant on the unit circle. -/
theorem factor_schwarz_pick (ω : ℂ → ℂ)
    (hd : DifferentiableOn ℂ ω (ball (0:ℂ) 1))
    (hm : MapsTo ω (ball (0:ℂ) 1) (ball (0:ℂ) 1))
    (h0 : ω 0=0) (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
    ‖dslope ω 0 z-dslope ω 0 0‖ ≤
      ‖z‖*‖1-(starRingEnd ℂ) (dslope ω 0 0)*dslope ω 0 z‖ := by
  let G := dslope ω 0
  have hGc : DifferentiableOn ℂ G (ball (0:ℂ) 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).mpr hd
  have hmap : MapsTo ω (ball (0:ℂ) 1) (closedBall (ω 0) 1) := by
    intro w hw
    rw [h0]
    exact ball_subset_closedBall (hm hw)
  have hGbound (w : ℂ) (hw : w∈ball (0:ℂ) 1) : ‖G w‖≤1 := by
    simpa [G] using Complex.norm_dslope_le_div_of_mapsTo_ball hd hmap hw
  by_cases he : ∃ w∈ball (0:ℂ) 1, ‖G w‖=1
  · obtain ⟨w,hw,hwe⟩ := he
    have heq : ‖dslope ω 0 w‖=1/1 := by simpa [G] using hwe
    have hlin := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hd hmap hw heq
    have hloc : ω =ᶠ[𝓝 (0:ℂ)] fun u => u*G w := by
      filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with u hu
      simpa [h0,G,smul_eq_mul] using hlin hu
    have hder := ((hasDerivAt_id (0:ℂ)).mul_const (G w)).congr_of_eventuallyEq hloc
    have hG0 : G 0=G w := by
      change dslope ω 0 0=G w
      rw [dslope_same,hder.deriv]
      simp
    have hGz : G z=G w := by
      by_cases hz0 : z=0
      · rw [hz0,hG0]
      · have hfac : z*G z=ω z := by
          simpa only [G,sub_zero,smul_eq_mul] using sub_smul_dslope_of_zero h0 z
        have hω : ω z=z*G w := by simpa [h0,G,smul_eq_mul] using hlin hz
        exact mul_left_cancel₀ hz0 (hfac.trans hω)
    change ‖G z-G 0‖≤_
    rw [hGz,hG0,sub_self,norm_zero]
    positivity
  · have hGm : MapsTo G (ball (0:ℂ) 1) (ball (0:ℂ) 1) := by
      intro w hw
      apply mem_ball_zero_iff.mpr
      exact lt_of_le_of_ne (hGbound w hw) (fun h => he ⟨w,hw,h⟩)
    have hsp := pseudoDist_schwarzPick hGc hGm hz (mem_ball_self one_pos)
    simpa [G] using hsp

theorem factor_deficit_ratio (ω : ℂ → ℂ)
    (hd : DifferentiableOn ℂ ω (ball (0:ℂ) 1))
    (hm : MapsTo ω (ball (0:ℂ) 1) (ball (0:ℂ) 1))
    (h0 : ω 0=0) (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
    (1+‖z‖)/(1+‖deriv ω 0‖*‖z‖) ≤ (1-‖ω z‖)/(1-‖z‖) := by
  let G := dslope ω 0
  have hmap : MapsTo ω (ball (0:ℂ) 1) (closedBall (ω 0) 1) := by
    intro w hw
    rw [h0]
    exact ball_subset_closedBall (hm hw)
  have hGbound (w : ℂ) (hw : w∈ball (0:ℂ) 1) : ‖G w‖≤1 := by
    simpa [G] using Complex.norm_dslope_le_div_of_mapsTo_ball hd hmap hw
  have hG0 : G 0=deriv ω 0 := dslope_same _ _
  have hfac : z*G z=ω z := by
    simpa only [G,sub_zero,smul_eq_mul] using sub_smul_dslope_of_zero h0 z
  have h := Goldberg1bBulk.pseudo_norm_bound (G z) (G 0) ‖z‖
    (hGbound z hz) (hGbound 0 (mem_ball_self one_pos))
    (norm_nonneg _) (mem_ball_zero_iff.mp hz) (factor_schwarz_pick ω hd hm h0 z hz)
  have hh := schwarz_deficit_ratio ‖z‖ ‖G 0‖ ‖G z‖ (norm_nonneg _)
    (mem_ball_zero_iff.mp hz) (norm_nonneg _) (hGbound 0 (mem_ball_self one_pos)) h
  have hn := congrArg norm hfac
  rw [norm_mul] at hn
  rw [hG0,hn] at hh
  exact hh

end Goldberg1bBoundary

#print axioms Goldberg1bBoundary.schwarz_deficit_ratio
#print axioms Goldberg1bBoundary.moving_schwarz_control
#print axioms Goldberg1bBoundary.factor_deficit_le

#print axioms Goldberg1bBoundary.factor_schwarz_pick
#print axioms Goldberg1bBoundary.factor_deficit_ratio
