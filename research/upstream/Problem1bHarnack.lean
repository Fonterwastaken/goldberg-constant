import Mathlib

/- Harnack estimate directly from Mathlib's Schwarz lemma, without a separate
   harmonic representation theorem. All statements are for actual functions. -/
namespace Goldberg1bHarnack
open Set Metric

theorem cayley_norm_lt_one (w : ℂ) (L : ℝ) (hw : 0 < w.re) (hL : 0 < L) :
    ‖(w-(L:ℂ))/(w+(L:ℂ))‖ < 1 := by
  have hn : w+(L:ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hn)]
  have hs : ‖w-(L:ℂ)‖^2 < ‖w+(L:ℂ)‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,sub_zero,add_zero]
    nlinarith [mul_pos hw hL]
  nlinarith [norm_nonneg (w-(L:ℂ)),norm_nonneg (w+(L:ℂ))]

theorem cayley_harnack_scalar (w : ℂ) (L t : ℝ)
    (hw : 0 < w.re) (hL : 0 < L) (ht : 0 ≤ t) (ht1 : t < 1)
    (h : ‖(w-(L:ℂ))/(w+(L:ℂ))‖ ≤ t) :
    L*(1-t) ≤ (1+t)*w.re := by
  have hn : w+(L:ℂ) ≠ 0 := by
    intro h'
    have hh := congrArg Complex.re h'
    simp at hh
    linarith
  rw [norm_div] at h
  have hh := (div_le_iff₀ (norm_pos_iff.mpr hn)).mp h
  have hsq := pow_le_pow_left₀ (norm_nonneg (w-(L:ℂ))) hh 2
  rw [mul_pow] at hsq
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,sub_zero,add_zero] at hsq
  have ht2 : 0 ≤ 1-t^2 := by nlinarith
  have hs : (w.re-L)^2 ≤ (t*(w.re+L))^2 := by
    nlinarith only [hsq,mul_nonneg ht2 (sq_nonneg w.im)]
  have hpos : 0 ≤ t*(w.re+L) := mul_nonneg ht (add_pos hw hL).le
  have hle : L-w.re ≤ t*(w.re+L) := by
    by_contra! hbad
    have hp : 0 < (L-w.re-t*(w.re+L))*(L-w.re+t*(w.re+L)) :=
      mul_pos (sub_pos.mpr hbad) (by linarith)
    nlinarith only [hp,hs]
  linarith

/-- Positive-real-part Harnack estimate on a disk, with exact constant. -/
theorem harnack_lower (H : ℂ → ℂ) (R L : ℝ)
    (hR : 0 < R) (hL : 0 < L)
    (hd : DifferentiableOn ℂ H (ball (0 : ℂ) R))
    (h0 : H 0 = (L:ℂ))
    (hp : ∀ z ∈ ball (0 : ℂ) R, 0 < (H z).re)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
    L ≤ ((R+‖z‖)/(R-‖z‖))*(H z).re := by
  let G : ℂ → ℂ := fun w => (H w-(L:ℂ))/(H w+(L:ℂ))
  have hden (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) : H w+(L:ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    linarith [hp w hw]
  have hg : DifferentiableOn ℂ G (ball (0 : ℂ) R) :=
    (hd.sub_const _).div (hd.add_const _) hden
  have hg0 : G 0 = 0 := by simp [G,h0]
  have hmaps : MapsTo G (ball (0 : ℂ) R) (ball (G 0) 1) := by
    intro w hw
    rw [hg0,mem_ball,dist_zero_right]
    exact cayley_norm_lt_one _ _ (hp w hw) hL
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg (fun w hw => ball_subset_closedBall (hmaps hw)) hz
  simp only [hg0,dist_zero_right] at hs
  have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
  have ht : 0 ≤ ‖z‖/R := div_nonneg (norm_nonneg z) hR.le
  have ht1 : ‖z‖/R < 1 := (div_lt_one hR).mpr hzR
  have hb : ‖(H z-(L:ℂ))/(H z+(L:ℂ))‖ ≤ ‖z‖/R := by
    change ‖G z‖ ≤ _
    simpa [div_eq_mul_inv,mul_comm] using hs
  have hscalar := cayley_harnack_scalar (H z) L (‖z‖/R) (hp z hz) hL ht ht1 hb
  have he1 : 1-‖z‖/R = (R-‖z‖)/R := by field_simp [hR.ne']
  have he2 : 1+‖z‖/R = (R+‖z‖)/R := by field_simp [hR.ne']
  rw [he1,he2] at hscalar
  have hmul := mul_le_mul_of_nonneg_right hscalar hR.le
  have hh : L*(R-‖z‖) ≤ (R+‖z‖)*(H z).re := by
    have hl : L*((R-‖z‖)/R)*R = L*(R-‖z‖) := by field_simp [hR.ne'] <;> ring
    have hr : ((R+‖z‖)/R)*(H z).re*R = (R+‖z‖)*(H z).re := by field_simp [hR.ne'] <;> ring
    rwa [hl,hr] at hmul
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.mpr hzR)).mpr hh

end Goldberg1bHarnack

#print axioms Goldberg1bHarnack.cayley_norm_lt_one
#print axioms Goldberg1bHarnack.cayley_harnack_scalar
#print axioms Goldberg1bHarnack.harnack_lower
