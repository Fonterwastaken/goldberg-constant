import R102NegativeMoment

namespace Goldberg
open Complex Metric Set NoWanderingDomains
open scoped BigOperators ComplexConjugate
noncomputable section

def r103_q (w z : ℂ) : ℂ := 1/(z-w)

theorem r103_q_continuous (w : ℂ) (hw : ‖w‖<1) :
    ContinuousOn (r103_q w) (sphere (0:ℂ) 1) := by
  unfold r103_q
  apply continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
  intro z hz h
  have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
  change z-w=0 at h
  rw [sub_eq_zero.mp h] at hn
  linarith

/-- This is the vanishing cross term of the joint G8 kernel. -/
theorem r103_q_mean (w : ℂ) (hw : ‖w‖<1) :
    Real.circleAverage (r103_q w) 0 1=0 := by
  have hw' : w∈ball (0:ℂ) 1 := by simpa [mem_ball,dist_zero_right] using hw
  have h := r90_negative_projection (fun z : ℂ => z) w
    differentiableOn_id hw'
  calc
    _ = Real.circleAverage (fun z => z/(z-w)*z⁻¹) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
      have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
      have hd : z-w≠0 := by
        intro he
        rw [sub_eq_zero.mp he] at hn
        linarith
      unfold r103_q
      field_simp [hz0,hd] <;> ring
    _ = 0 := h

/-- Exact squared norm from the already checked R90 kernel average. -/
theorem r103_q_square_mean (w : ℂ) (hw : ‖w‖<1) :
    Real.circleAverage (fun z => ‖r103_q w z‖^2) 0 1=1/(1-‖w‖^2) := by
  calc
    _ = Real.circleAverage (fun z => ‖r90_kernel 1 w z‖) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
      simp only [r103_q,r90_kernel,norm_div,norm_mul,norm_pow,norm_one,
        Complex.ofReal_one,hn,one_mul]
      rw [div_pow,one_pow]
    _ = _ := r90_kernel_average 1 w (by norm_num) hw

/-- Exact joint G8 residual norm. The complex phase of c is unrestricted.
The original kernel is z*(q-c), of the same norm on the unit circle. -/
theorem r103_joint_square_mean (w c : ℂ) (hw : ‖w‖<1) :
    Real.circleAverage (fun z => ‖r103_q w z-c‖^2) 0 1 =
      1/(1-‖w‖^2)+‖c‖^2 := by
  let q := r103_q w
  have hq := r103_q_continuous w hw
  have hi : CircleIntegrable q 0 1 := hq.circleIntegrable (by norm_num)
  let a : ℂ → ℝ := fun z => ‖q z‖^2
  let b : ℂ → ℝ := fun _ => ‖c‖^2
  let d : ℂ → ℝ := fun z => 2*c.re*(q z).re
  let e : ℂ → ℝ := fun z => 2*c.im*(q z).im
  have ha : ContinuousOn a (sphere (0:ℂ) 1) := hq.norm.pow 2
  have hb : ContinuousOn b (sphere (0:ℂ) 1) := continuousOn_const
  have hd : ContinuousOn d (sphere (0:ℂ) 1) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hq)
  have he : ContinuousOn e (sphere (0:ℂ) 1) :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hq)
  have hqre : Real.circleAverage (fun z => (q z).re) 0 1=0 := by
    have h := Complex.reCLM.circleAverage_comp_comm hi
    change _ = Complex.reCLM (Real.circleAverage (r103_q w) 0 1) at h
    rw [r103_q_mean w hw] at h
    simpa [Function.comp_def] using h
  have hqim : Real.circleAverage (fun z => (q z).im) 0 1=0 := by
    have h := Complex.imCLM.circleAverage_comp_comm hi
    change _ = Complex.imCLM (Real.circleAverage (r103_q w) 0 1) at h
    rw [r103_q_mean w hw] at h
    simpa [Function.comp_def] using h
  have hd0 : Real.circleAverage d 0 1=0 := by
    change Real.circleAverage (fun z => (2*c.re) • (q z).re) 0 1=0
    rw [Real.circleAverage_fun_smul,hqre,smul_zero]
  have he0 : Real.circleAverage e 0 1=0 := by
    change Real.circleAverage (fun z => (2*c.im) • (q z).im) 0 1=0
    rw [Real.circleAverage_fun_smul,hqim,smul_zero]
  have hnorm (z : ℂ) : ‖q z-c‖^2=a z+b z-d z-e z := by
    dsimp [a,b,d,e]
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im]
    ring
  calc
    _ = Real.circleAverage (fun z => (a z+b z-d z)-e z) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z _
      exact hnorm z
    _ = Real.circleAverage a 0 1+Real.circleAverage b 0 1-
          Real.circleAverage d 0 1-Real.circleAverage e 0 1 := by
      rw [Real.circleAverage_fun_sub (((ha.add hb).sub hd).circleIntegrable (by norm_num))
        (he.circleIntegrable (by norm_num)),
        Real.circleAverage_fun_sub ((ha.add hb).circleIntegrable (by norm_num)) (hd.circleIntegrable (by norm_num)),
        Real.circleAverage_fun_add (ha.circleIntegrable (by norm_num)) (hb.circleIntegrable (by norm_num))]
    _ = _ := by
      rw [hd0,he0,sub_zero,sub_zero]
      change Real.circleAverage (fun z => ‖r103_q w z‖^2) 0 1+
        Real.circleAverage (fun _ : ℂ => ‖c‖^2) 0 1=_
      rw [r103_q_square_mean w hw,Real.circleAverage_const]

/-- Joint residual estimate, using the elementary pointwise inequality
2 B x <= x^2+B^2 instead of an infinite Bessel projection.
B may be any certified positive upper bound for the L2 norm. -/
theorem r103_joint_error (w c : ℂ) (f : ℂ → ℂ) (η B : ℝ)
    (hw : ‖w‖<1) (hη : 0≤η) (hB : 0<B)
    (hB2 : 1/(1-‖w‖^2)+‖c‖^2≤B^2)
    (hf : ContinuousOn f (sphere (0:ℂ) 1))
    (hbound : ∀ z∈sphere (0:ℂ) 1,‖f z‖≤η) :
    ‖Real.circleAverage (fun z => z*(r103_q w z-c)*f z) 0 1‖≤η*B := by
  let v : ℂ → ℂ := fun z => r103_q w z-c
  have hv : ContinuousOn v (sphere (0:ℂ) 1) :=
    (r103_q_continuous w hw).sub continuousOn_const
  have hnorm : Real.circleAverage (fun z => ‖v z‖) 0 1≤B := by
    let a : ℂ → ℝ := fun z => (2*B)*‖v z‖
    let b : ℂ → ℝ := fun z => ‖v z‖^2+B^2
    have ha : ContinuousOn a (sphere (0:ℂ) 1) := continuousOn_const.mul hv.norm
    have hb : ContinuousOn b (sphere (0:ℂ) 1) := (hv.norm.pow 2).add continuousOn_const
    have hm := Real.circleAverage_mono
      (ha.circleIntegrable (by norm_num)) (hb.circleIntegrable (by norm_num))
      (fun z _ => by dsimp [a,b]; nlinarith only [sq_nonneg (‖v z‖-B)])
    have ha' : Real.circleAverage a 0 1=(2*B)*Real.circleAverage (fun z => ‖v z‖) 0 1 := by
      change Real.circleAverage (fun z => (2*B) • ‖v z‖) 0 1=_
      rw [Real.circleAverage_fun_smul,smul_eq_mul]
    have hb' : Real.circleAverage b 0 1=Real.circleAverage (fun z => ‖v z‖^2) 0 1+B^2 := by
      change Real.circleAverage (fun z => ‖v z‖^2+B^2) 0 1=_
      rw [Real.circleAverage_fun_add ((hv.norm.pow 2).circleIntegrable (by norm_num))
        (continuousOn_const.circleIntegrable (by norm_num)),Real.circleAverage_const]
    rw [ha',hb'] at hm
    change _≤Real.circleAverage (fun z => ‖r103_q w z-c‖^2) 0 1+B^2 at hm
    rw [r103_joint_square_mean w c hw] at hm
    have hh : (2*B)*Real.circleAverage (fun z => ‖v z‖) 0 1≤(2*B)*B := by
      nlinarith only [hm,hB2]
    exact (mul_le_mul_left₀ (show 0<2*B by positivity)).mp hh
  have hcont : ContinuousOn (fun z => ‖z*v z*f z‖) (sphere (0:ℂ) 1) :=
    ((continuous_id.continuousOn.mul hv).mul hf).norm
  have hdom : ContinuousOn (fun z => η*‖v z‖) (sphere (0:ℂ) 1) :=
    continuousOn_const.mul hv.norm
  calc
    _ ≤ Real.circleAverage (fun z => ‖z*v z*f z‖) 0 1 := r90_circleAverage_norm_le _
    _ ≤ Real.circleAverage (fun z => η*‖v z‖) 0 1 := by
      apply Real.circleAverage_mono (hcont.circleIntegrable (by norm_num))
        (hdom.circleIntegrable (by norm_num))
      intro z hz
      have hz' : z∈sphere (0:ℂ) 1 := by simpa using hz
      have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz'
      rw [norm_mul,norm_mul,hn,one_mul,mul_comm η]
      exact mul_le_mul_of_nonneg_left (hbound z hz') (norm_nonneg _)
    _ = η*Real.circleAverage (fun z => ‖v z‖) 0 1 := by
      change Real.circleAverage (fun z => η • ‖v z‖) 0 1=_
      rw [Real.circleAverage_fun_smul,smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm hη

end
end Goldberg

#print axioms Goldberg.r103_q_continuous
#print axioms Goldberg.r103_q_mean
#print axioms Goldberg.r103_q_square_mean
#print axioms Goldberg.r103_joint_square_mean
#print axioms Goldberg.r103_joint_error
