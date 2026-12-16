import ActualSampleTail
import R55PointBounds

namespace NoWanderingDomains
open Complex Goldberg Goldberg.Numerics31
noncomputable section

/-- This is the exact analytic axis used in the (3,1) certificate. -/
def axis31 (x y : ℝ) : ℂ :=
  let t := Complex.I * Complex.exp ((axisL:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I))
  3+(Real.sqrt 6:ℝ)*(t-1)/(1+t)

theorem r55_axis_coords (x y : ℝ) :
    (axis31 x y).re=tauRe x y ∧ (axis31 x y).im=tauIm x y := by
  let t := Complex.I * Complex.exp ((axisL:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I))
  have hr : t.re=axisX x y := by
    simp [t,axisX,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
    <;> ring
  have hi : t.im=axisY x y := by
    simp [t,axisY,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
    <;> ring
  change (3+(Real.sqrt 6:ℝ)*(t-1)/(1+t):ℂ).re=_ ∧
    (3+(Real.sqrt 6:ℝ)*(t-1)/(1+t):ℂ).im=_
  constructor <;>
    simp only [tauRe,tauIm,axisD,Complex.add_re,Complex.add_im,
      Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.normSq_apply,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
      Complex.natCast_re,Complex.natCast_im,hr,hi] <;> norm_num <;> ring

/-- Identify the real and imaginary expressions used by the point
checker with actual complex q powers. -/
theorem r55_qpow_coords (τ : ℂ) (n : ℕ) :
    ((goldbergQ τ)^n).re=qr τ.re τ.im n ∧
    ((goldbergQ τ)^n).im=qi τ.re τ.im n := by
  unfold goldbergQ qr qi
  rw [← Complex.exp_nat_mul,← Real.exp_nat_mul]
  constructor
  · rw [Complex.exp_re]
    congr 1 <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  · rw [Complex.exp_im]
    congr 1 <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem r55_poly_squares (τ : ℂ) :
    ‖r55P2 (goldbergQ τ)‖^2=p2sq τ.re τ.im ∧
    ‖r55P3 (goldbergQ τ)‖^2=p3sq τ.re τ.im := by
  constructor <;> rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  · simp only [r55P2,p2sq,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im,(r55_qpow_coords τ _).1,
      (r55_qpow_coords τ _).2]
    ring
  · simp only [r55P3,p3sq,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.one_re,Complex.one_im,Complex.natCast_re,
      Complex.natCast_im,pow_one,(r55_qpow_coords τ _).1,
      (r55_qpow_coords τ _).2]
    have h := r55_qpow_coords τ 1
    simp only [pow_one] at h
    rw [h.1,h.2]
    norm_num <;> ring

/-- Squared-norm error is controlled uniformly, rather than evaluating
the two infinite series separately at each sample. -/
theorem r55_sq_error (z p : ℂ) (e : ℝ) (he : 0 ≤ e) (he1 : e≤1)
    (h : ‖z-p‖≤e) (hp : ‖p‖≤2) :
    |‖z‖^2-‖p‖^2|≤5*e := by
  have h1 := norm_add_le (z-p) p
  rw [sub_add_cancel] at h1
  have h2 := norm_add_le (p-z) z
  rw [sub_add_cancel,norm_sub_rev] at h2
  have hz : ‖z‖≤3 := by linarith
  have hd : |‖z‖-‖p‖|≤e := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show ‖z‖^2-‖p‖^2=(‖z‖-‖p‖)*(‖z‖+‖p‖) by ring,
    abs_mul,abs_of_nonneg (show 0≤‖z‖+‖p‖ from add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hh := mul_le_mul hd (show ‖z‖+‖p‖≤5 by linarith)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) he
  simpa only [mul_comm e (5:ℝ)] using hh

theorem r55_poly_norms (q : ℂ) (hq : ‖q‖≤3/10) :
    ‖r55P2 q‖≤2 ∧ ‖r55P3 q‖≤2 := by
  have h2 : ‖q‖^2≤(3/10:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h4 : ‖q‖^4≤(3/10:ℝ)^4 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h6 : ‖q‖^6≤(3/10:ℝ)^6 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h9 : ‖q‖^9≤(3/10:ℝ)^9 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have h12 : ‖q‖^12≤(3/10:ℝ)^12 := pow_le_pow_left₀ (norm_nonneg _) hq _
  have hp2 := norm_add_le (1+q^2+q^6) (q^12)
  have hp2' := norm_add_le (1+q^2) (q^6)
  have hp2'' := norm_add_le (1:ℂ) (q^2)
  have hp3 := norm_add_le (1+2*q+2*q^4) (2*q^9)
  have hp3' := norm_add_le (1+2*q) (2*q^4)
  have hp3'' := norm_add_le (1:ℂ) (2*q)
  simp only [norm_pow,norm_mul,norm_one] at hp2 hp2' hp2'' hp3 hp3' hp3''
  norm_num at hp3 hp3' hp3''
  unfold r55P2 r55P3
  exact ⟨by linarith,by linarith⟩

/-- Actual modular lambda sample enclosure, with no numerical input
apart from the independently kernel-checked scalar PointBox. -/
theorem r55_actual_point (x y lo hi : ℝ) (h : PointBox x y lo hi) :
    lo < Real.log ‖modularLambdaH (axis31 x y)‖ ∧
    Real.log ‖modularLambdaH (axis31 x y)‖ < hi := by
  obtain ⟨hIm,hP2,hP3,hlo,hhi⟩ := h
  let τ := axis31 x y
  obtain ⟨hr,him⟩ := r55_axis_coords x y
  have ht : 0<τ.im := by dsimp [τ]; rw [him]; linarith
  have hq : ‖goldbergQ τ‖≤3/10 := by
    unfold goldbergQ
    rw [Complex.norm_exp]
    have he : (((Real.pi:ℂ)*Complex.I*τ).re) = -Real.pi*τ.im := by
      simp [Complex.mul_re,Complex.mul_im]
    rw [he]
    have hv : (39/100:ℝ)≤τ.im := by dsimp [τ]; rw [him]; exact hIm.le
    have hh := mul_le_mul_of_nonpos_left hv (neg_nonpos.mpr Real.pi_pos.le)
    exact (Real.exp_le_exp.mpr hh).trans q_cutoff.le
  obtain ⟨hs2,hs3⟩ := r55_actual_sample_tails τ hq
  obtain ⟨hp2,hp3⟩ := r55_poly_norms (goldbergQ τ) hq
  have ht2 : ‖goldbergS2 τ-r55P2 (goldbergQ τ)‖≤(1/100000000:ℝ) :=
    hs2.trans (by norm_num)
  have ht3 : ‖goldbergS3 τ-r55P3 (goldbergQ τ)‖≤(1/100000000:ℝ) :=
    hs3.trans (by norm_num)
  have e2 := r55_sq_error _ _ (1/100000000) (by norm_num) (by norm_num) ht2 hp2
  have e3 := r55_sq_error _ _ (1/100000000) (by norm_num) (by norm_num) ht3 hp3
  have he2 : |‖goldbergS2 τ‖^2-p2sq (tauRe x y) (tauIm x y)|≤err := by
    rw [(r55_poly_squares τ).1] at e2
    dsimp [τ] at e2
    rw [hr,him] at e2
    exact e2.trans (by norm_num [err])
  have he3 : |‖goldbergS3 τ‖^2-p3sq (tauRe x y) (tauIm x y)|≤err := by
    rw [(r55_poly_squares τ).2] at e3
    dsimp [τ] at e3
    rw [hr,him] at e3
    exact e3.trans (by norm_num [err])
  obtain ⟨e2l,e2u⟩ := abs_le.mp he2
  obtain ⟨e3l,e3u⟩ := abs_le.mp he3
  have hp2pos : 0<p2sq (tauRe x y) (tauIm x y)-err := by linarith
  have hp3pos : 0<p3sq (tauRe x y) (tauIm x y)-err := by linarith
  have hs2pos : 0<‖goldbergS2 τ‖^2 := by linarith
  have hs3pos : 0<‖goldbergS3 τ‖^2 := by linarith
  have hl2 := Real.log_le_log hp2pos (show p2sq (tauRe x y) (tauIm x y)-err≤‖goldbergS2 τ‖^2 by linarith)
  have hu2 := Real.log_le_log hs2pos (show ‖goldbergS2 τ‖^2≤p2sq (tauRe x y) (tauIm x y)+err by linarith)
  have hl3 := Real.log_le_log hp3pos (show p3sq (tauRe x y) (tauIm x y)-err≤‖goldbergS3 τ‖^2 by linarith)
  have hu3 := Real.log_le_log hs3pos (show ‖goldbergS3 τ‖^2≤p3sq (tauRe x y) (tauIm x y)+err by linarith)
  change lo<Real.log ‖modularLambdaH τ‖ ∧ Real.log ‖modularLambdaH τ‖<hi
  rw [r55_actual_log τ ht]
  have hτim : τ.im=tauIm x y := him
  rw [hτim]
  unfold lower at hlo
  unfold upper at hhi
  exact ⟨by linarith only [hlo,hl2,hu3],by linarith only [hhi,hu2,hl3]⟩

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r55_axis_coords
#print axioms NoWanderingDomains.r55_qpow_coords
#print axioms NoWanderingDomains.r55_poly_squares
#print axioms NoWanderingDomains.r55_sq_error
#print axioms NoWanderingDomains.r55_poly_norms
#print axioms NoWanderingDomains.r55_actual_point

theorem NoWanderingDomains.actual_0_0 :
    (-69247/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (0/20) (1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (0/20) (1/20))‖<(-69246/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_0_0
#print axioms NoWanderingDomains.actual_0_0

theorem NoWanderingDomains.actual_0_1 :
    (-66053/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (1/20) (1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (1/20) (1/20))‖<(-66052/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_0_1
#print axioms NoWanderingDomains.actual_0_1

theorem NoWanderingDomains.actual_0_2 :
    (-57469/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (2/20) (1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (2/20) (1/20))‖<(-57468/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_0_2
#print axioms NoWanderingDomains.actual_0_2

theorem NoWanderingDomains.actual_0_3 :
    (-45798/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (3/20) (1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (3/20) (1/20))‖<(-45797/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_0_3
#print axioms NoWanderingDomains.actual_0_3

theorem NoWanderingDomains.actual_0_4 :
    (-33360/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (4/20) (1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (4/20) (1/20))‖<(-33359/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_0_4
#print axioms NoWanderingDomains.actual_0_4

theorem NoWanderingDomains.actual_0_5 :
    (-21756/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (5/20) (1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (5/20) (1/20))‖<(-21755/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_0_5
#print axioms NoWanderingDomains.actual_0_5

theorem NoWanderingDomains.actual_0_6 :
    (-11839/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (6/20) (1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (6/20) (1/20))‖<(-11838/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_0_6
#print axioms NoWanderingDomains.actual_0_6

theorem NoWanderingDomains.actual_0_7 :
    (-3975/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (7/20) (1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (7/20) (1/20))‖<(-3974/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_0_7
#print axioms NoWanderingDomains.actual_0_7

theorem NoWanderingDomains.actual_0_8 :
    (1712/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (8/20) (1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (8/20) (1/20))‖<(1713/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_0_8
#print axioms NoWanderingDomains.actual_0_8

theorem NoWanderingDomains.actual_0_9 :
    (5165/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (9/20) (1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (9/20) (1/20))‖<(5166/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_0_9
#print axioms NoWanderingDomains.actual_0_9

theorem NoWanderingDomains.actual_0_10 :
    (6326/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (10/20) (1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (10/20) (1/20))‖<(6327/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_0_10
#print axioms NoWanderingDomains.actual_0_10

theorem NoWanderingDomains.actual_1_0 :
    (-33159/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (0/20) (-1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (0/20) (-1/20))‖<(-33158/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_1_0
#print axioms NoWanderingDomains.actual_1_0

theorem NoWanderingDomains.actual_1_1 :
    (-32023/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (1/20) (-1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (1/20) (-1/20))‖<(-32022/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_1_1
#print axioms NoWanderingDomains.actual_1_1

theorem NoWanderingDomains.actual_1_2 :
    (-28709/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (2/20) (-1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (2/20) (-1/20))‖<(-28708/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_1_2
#print axioms NoWanderingDomains.actual_1_2

theorem NoWanderingDomains.actual_1_3 :
    (-23508/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (3/20) (-1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (3/20) (-1/20))‖<(-23507/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_1_3
#print axioms NoWanderingDomains.actual_1_3

theorem NoWanderingDomains.actual_1_4 :
    (-16853/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (4/20) (-1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (4/20) (-1/20))‖<(-16852/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_1_4
#print axioms NoWanderingDomains.actual_1_4

theorem NoWanderingDomains.actual_1_5 :
    (-9215/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (5/20) (-1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (5/20) (-1/20))‖<(-9214/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_1_5
#print axioms NoWanderingDomains.actual_1_5

theorem NoWanderingDomains.actual_1_6 :
    (-1050/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (6/20) (-1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (6/20) (-1/20))‖<(-1049/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_1_6
#print axioms NoWanderingDomains.actual_1_6

theorem NoWanderingDomains.actual_1_7 :
    (7085/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (7/20) (-1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (7/20) (-1/20))‖<(7086/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_1_7
#print axioms NoWanderingDomains.actual_1_7

theorem NoWanderingDomains.actual_1_8 :
    (14332/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (8/20) (-1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (8/20) (-1/20))‖<(14333/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_1_8
#print axioms NoWanderingDomains.actual_1_8

theorem NoWanderingDomains.actual_1_9 :
    (19492/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (9/20) (-1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (9/20) (-1/20))‖<(19493/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_1_9
#print axioms NoWanderingDomains.actual_1_9

theorem NoWanderingDomains.actual_1_10 :
    (21382/10000:ℝ)<Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (10/20) (-1/20))‖ ∧
    Real.log ‖NoWanderingDomains.modularLambdaH (NoWanderingDomains.axis31 (10/20) (-1/20))‖<(21383/10000:ℝ) :=
  NoWanderingDomains.r55_actual_point _ _ _ _ Goldberg.Numerics31.point_1_10
#print axioms NoWanderingDomains.actual_1_10

