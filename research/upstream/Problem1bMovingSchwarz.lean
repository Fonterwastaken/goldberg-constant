import Problem1bBulkUnique

/- Quantitative boundary-selection lemmas. In contrast with convergence
   on fixed compact subsets, these estimates remain valid at moving
   points approaching the boundary. -/
namespace Goldberg1bBoundary
open Complex Set Metric NoWanderingDomains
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

end Goldberg1bBoundary

#print axioms Goldberg1bBoundary.schwarz_deficit_ratio
#print axioms Goldberg1bBoundary.moving_schwarz_control
#print axioms Goldberg1bBoundary.factor_deficit_le
