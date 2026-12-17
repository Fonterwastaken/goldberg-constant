import Goldberg.R36StationaryInterior
import Mathlib.Analysis.Complex.AbsMax

namespace Goldberg
noncomputable section
open Metric Set Filter
open scoped Topology

/-- A zero-existence version of Rouche, derived directly from the
maximum modulus principle. No winding number or zero count is needed. -/
theorem r43_perturbation_has_zero (f g : ℂ → ℂ) (R : ℝ) (m : ℂ)
    (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall (0:ℂ) R))
    (hg : DifferentiableOn ℂ g (closedBall (0:ℂ) R))
    (hm : m ∈ ball (0:ℂ) R) (hfm : f m = 0)
    (hb : ∀ z ∈ sphere (0:ℂ) R, ‖g z-f z‖ < ‖f z‖) :
    ∃ z ∈ ball (0:ℂ) R, g z=0 := by
  by_contra! hno
  have hn : ∀ z ∈ closedBall (0:ℂ) R, g z ≠ 0 := by
    intro z hz hzero
    rcases (mem_closedBall.mp hz).lt_or_eq with hlt | heq
    · exact hno z (mem_ball.mpr hlt) hzero
    · have h := hb z (mem_sphere.mpr heq)
      rw [hzero,zero_sub,norm_neg] at h
      exact (lt_irrefl _ h)
  let F : ℂ → ℂ := fun z => Complex.exp (-(f z/g z))
  have hd : DifferentiableOn ℂ F (closedBall (0:ℂ) R) :=
    Complex.differentiable_exp.comp_differentiableOn ((hf.div hg hn).neg)
  have hc : DiffContOnCl ℂ F (ball (0:ℂ) R) :=
    hd.diffContOnCl_ball Subset.rfl
  have hbd : ∀ z ∈ frontier (ball (0:ℂ) R), ‖F z‖ ≤ Real.exp (-(1/2:ℝ)) := by
    intro z hz
    have hzS : z ∈ sphere (0:ℂ) R := frontier_ball_subset_sphere hz
    have hz' : z∈closedBall (0:ℂ) R :=
      mem_closedBall.mpr (mem_sphere.mp hzS).le
    have hgz := hn z hz'
    have hrat : ‖1-f z/g z‖ < ‖f z/g z‖ := by
      rw [show 1-f z/g z=(g z-f z)/g z by field_simp [hgz],norm_div,norm_div]
      exact div_lt_div_of_pos_right (hb z hzS) (norm_pos_iff.mpr hgz)
    have hsq := pow_lt_pow_left₀ hrat (norm_nonneg _) (n := 2) (by decide)
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub] at hsq
    have hre : (1/2:ℝ) < (f z/g z).re := by nlinarith only [hsq]
    change ‖Complex.exp (-(f z/g z))‖ ≤ _
    rw [Complex.norm_exp,Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith only [hre])
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le
    isBounded_ball hc hbd (subset_closure hm)
  have hFm : F m = 1 := by simp [F,hfm]
  rw [hFm,norm_one] at h
  have hh : Real.exp (-(1/2:ℝ))<1 := by rw [Real.exp_lt_one_iff]; norm_num
  exact (not_le_of_gt hh) h

/-- On an outer circle the derivative of a quadratic zero polynomial
dominates its modulus divided by the radius. -/
theorem r43_quadratic_log_lower (a b z : ℂ)
    (hz : 0<‖z‖) (ha : ‖a‖<‖z‖) (hb : ‖b‖<‖z‖) :
    ‖(z-a)*(z-b)‖ ≤ ‖z‖*‖(z-a)+(z-b)‖ := by
  have hza : z-a≠0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [he] at ha
    exact (lt_irrefl _ ha)
  have hzb : z-b≠0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [he] at hb
    exact (lt_irrefl _ hb)
  have hzn : z≠0 := norm_pos_iff.mp hz
  have hh (p : ℂ) (hp : ‖p‖<‖z‖) (hn : z-p≠0) :
      (1/2:ℝ)≤(z/(z-p)).re := by
    have hnorm : ‖p/z‖≤1 := by
      rw [norm_div]
      exact (div_le_one hz).mpr hp.le
    have he : 1-p/z=(z-p)/z := by field_simp [hzn]
    have hn' : 1-p/z≠0 := by rw [he]; exact div_ne_zero hn hzn
    have h := r36_reciprocal_half (p/z) hnorm hn'
    have he' : 1/(1-p/z)=z/(z-p) := by
      rw [he]
      field_simp [hzn,hn]
    rwa [he'] at h
  have h1 := hh a ha hza
  have h2 := hh b hb hzb
  have he : z/(z-a)+z/(z-b)=z*((z-a)+(z-b))/((z-a)*(z-b)) := by
    field_simp [hza,hzb] <;> ring
  have hre : 1≤(z*((z-a)+(z-b))/((z-a)*(z-b))).re := by
    rw [← he,Complex.add_re]
    linarith only [h1,h2]
  have hnorm := hre.trans (Complex.re_le_norm _)
  rw [norm_div,norm_mul] at hnorm
  exact (by simpa using
    (le_div_iff₀ (norm_pos_iff.mpr (mul_ne_zero hza hzb))).mp hnorm)

/-- The required analytic logarithmic-derivative estimate alone forces
a critical point. The proof uses the actual factorization and avoids
formalizing the argument principle for this step. -/
theorem r43_critical_exists (f H : ℂ → ℂ) (a b : ℂ) (R : ℝ)
    (hR : 0<R) (hR1 : R<1) (ha : ‖a‖<R) (hb : ‖b‖<R)
    (hH : DifferentiableOn ℂ H disk)
    (hH0 : ∀ z∈disk,H z≠0)
    (hfac : ∀ z∈disk,f z=(z-a)*(z-b)*H z)
    (hbound : ∀ z∈sphere (0:ℂ) R, R*‖deriv H z/H z‖<1) :
    ∃ d ∈ ball (0:ℂ) R, deriv f d=0 := by
  let P : ℂ → ℂ := fun z => (z-a)+(z-b)
  let G : ℂ → ℂ := fun z => P z+(z-a)*(z-b)*(deriv H z/H z)
  have hsub : closedBall (0:ℂ) R ⊆ disk :=
    closedBall_subset_ball hR1
  have hPd : Differentiable ℂ P :=
    (differentiable_id.sub_const a).add (differentiable_id.sub_const b)
  have hlog : DifferentiableOn ℂ (fun z => deriv H z/H z) disk :=
    (hH.deriv isOpen_ball).div hH hH0
  have hGd : DifferentiableOn ℂ G disk :=
    hPd.differentiableOn.add
      (((differentiable_id.sub_const a).mul (differentiable_id.sub_const b)).differentiableOn.mul hlog)
  let m := (a+b)/2
  have hm : m∈ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right]
    change ‖(a+b)/2‖<R
    rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
    apply (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have hh := norm_add_le a b
    linarith only [hh,ha,hb]
  have hPm : P m=0 := by dsimp [P,m]; ring
  have hpert : ∀ z∈sphere (0:ℂ) R, ‖G z-P z‖<‖P z‖ := by
    intro z hz
    have hzn : ‖z‖=R := by simpa [mem_sphere,dist_zero_right] using hz
    have hl := r43_quadratic_log_lower a b z (by rw [hzn]; exact hR)
      (by rw [hzn]; exact ha) (by rw [hzn]; exact hb)
    change ‖(z-a)*(z-b)‖≤‖z‖*‖P z‖ at hl
    rw [hzn] at hl
    have hprod : 0<‖(z-a)*(z-b)‖ := by
      apply norm_pos_iff.mpr
      apply mul_ne_zero
      · intro he
        have h := sub_eq_zero.mp he
        rw [h] at hzn
        linarith only [hzn,ha]
      · intro he
        have h := sub_eq_zero.mp he
        rw [h] at hzn
        linarith only [hzn,hb]
    have hPpos : 0<‖P z‖ := by
      by_contra! hh
      have hh' := le_antisymm hh (norm_nonneg (P z))
      rw [hh',mul_zero] at hl
      linarith only [hl,hprod]
    change ‖P z+(z-a)*(z-b)*(deriv H z/H z)-P z‖<_
    rw [add_sub_cancel_left,norm_mul]
    calc
      _ ≤ (R*‖P z‖)*‖deriv H z/H z‖ :=
        mul_le_mul_of_nonneg_right hl (norm_nonneg _)
      _ = ‖P z‖*(R*‖deriv H z/H z‖) := by ring
      _ < ‖P z‖*1 := mul_lt_mul_of_pos_left (hbound z hz) hPpos
      _ = _ := mul_one _
  obtain ⟨d,hd,hzero⟩ := r43_perturbation_has_zero P G R m hR
    hPd.differentiableOn (hGd.mono hsub) hm hPm hpert
  have hdd := hsub (ball_subset_closedBall hd)
  have hHdiff := hH.differentiableAt (Metric.isOpen_ball.mem_nhds hdd)
  have h1 : HasDerivAt (fun z : ℂ => z-a) 1 d :=
    (hasDerivAt_id d).sub_const a
  have h2 : HasDerivAt (fun z : ℂ => z-b) 1 d :=
    (hasDerivAt_id d).sub_const b
  have hlocal : f =ᶠ[nhds d] fun z => (z-a)*(z-b)*H z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hdd] with z hz
    exact hfac z hz
  have hder := (((h1.mul h2).mul hHdiff.hasDerivAt).congr_of_eventuallyEq hlocal).deriv
  refine ⟨d,hd,?_⟩
  rw [hder]
  change ((1*(d-b)+(d-a)*1)*H d+(d-a)*(d-b)*deriv H d) = 0
  have hn := hH0 d hdd
  have hh : ((1*(d-b)+(d-a)*1)*H d+(d-a)*(d-b)*deriv H d) = G d*H d := by
    dsimp [G,P]
    field_simp [hn]
    <;> ring
  rw [hh,hzero,zero_mul]

/-- Simple marked fibres contain no critical points. This follows
from the actual local HasOrder witness, not a separate assumption. -/
theorem r43_simple_mark_deriv (f : ℂ → ℂ) (v a : ℂ)
    (h : HasOrder f v a 1) : deriv f a≠0 := by
  obtain ⟨_,e,he,_,H,hH,hH0,hEq⟩ := h
  have ha : a∈ball a e := mem_ball_self he
  have hd := hH.differentiableAt (isOpen_ball.mem_nhds ha)
  have hlocal : f =ᶠ[𝓝 a] fun z => (z-a)*H z+v := by
    filter_upwards [isOpen_ball.mem_nhds ha] with z hz
    have hh := hEq z hz
    simp only [pow_one] at hh
    linear_combination hh
  have h1 : HasDerivAt (fun z : ℂ => z-a) 1 a :=
    (hasDerivAt_id a).sub_const a
  have h2 := ((h1.mul hd.hasDerivAt).add_const v).congr_of_eventuallyEq hlocal
  have h3 := h2.deriv
  simp only [one_mul,sub_self,zero_mul,add_zero] at h3
  rw [h3]
  exact hH0

/-- Under the actual simple-fibre hypotheses, the critical point
constructed by the maximum-modulus proof is outside both fibres. -/
theorem r43_critical_unmarked (c : Configuration) (H : ℂ → ℂ)
    (a b : ℂ) (R : ℝ)
    (hR : 0<R) (hR1 : R<1) (ha : ‖a‖<R) (hb : ‖b‖<R)
    (hH : DifferentiableOn ℂ H disk) (hH0 : ∀ z∈disk,H z≠0)
    (hfac : ∀ z∈disk,c.f z=(z-a)*(z-b)*H z)
    (hbound : ∀ z∈sphere (0:ℂ) R, R*‖deriv H z/H z‖<1)
    (hzero : ∀ z∈c.zeros,c.zeroOrder z=1)
    (hone : ∀ z∈c.ones,c.oneOrder z=1) :
    ∃ d ∈ ball (0:ℂ) R, deriv c.f d=0 ∧ d∉c.zeros ∧ d∉c.ones := by
  obtain ⟨d,hd,hc⟩ := r43_critical_exists c.f H a b R hR hR1 ha hb hH hH0 hfac hbound
  refine ⟨d,hd,hc,?_,?_⟩
  · intro hm
    have h := c.zero_order d hm
    rw [hzero d hm] at h
    exact (r43_simple_mark_deriv c.f 0 d h) hc
  · intro hm
    have h := c.one_order d hm
    rw [hone d hm] at h
    exact (r43_simple_mark_deriv c.f 1 d h) hc

end
end Goldberg

#print axioms Goldberg.r43_perturbation_has_zero
#print axioms Goldberg.r43_quadratic_log_lower
#print axioms Goldberg.r43_critical_exists

#print axioms Goldberg.r43_simple_mark_deriv
#print axioms Goldberg.r43_critical_unmarked
