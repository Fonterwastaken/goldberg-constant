import Goldberg.R45WindingIntegral
import Goldberg.R40Orientation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace Goldberg
noncomputable section
open scoped Topology BigOperators
open Complex Metric Set Filter

/-- The companion winding formula at one, via the exact fibre swap. -/
theorem r46_configuration_one_contour (c : Configuration) (r R : ℝ)
    (hc : c.Encloses r) (hrR : r<R) (hR0 : 0<R) (hR1 : R<1) :
    (∮ z in C(0,R), deriv c.f z / (c.f z-1)) =
      (2*(Real.pi:ℂ)*Complex.I)*(c.oneMass:ℂ) := by
  have h := r45_configuration_zero_contour c.complement r R
    ((c.complement_encloses r).2 hc) hrR hR0 hR1
  have hmass : c.complement.zeroMass=c.oneMass := rfl
  rw [hmass] at h
  rw [← h]
  apply circleIntegral.integral_congr hR0.le
  intro z hz
  have hzd : z∈disk := (closedBall_subset_ball hR1) (sphere_subset_closedBall hz)
  have hd := (c.holomorphic.differentiableAt (isOpen_ball.mem_nhds hzd)).hasDerivAt
  have hder : deriv c.complement.f z = -deriv c.f z := by
    exact (hd.const_sub 1).deriv
  change deriv c.f z/(c.f z-1)=deriv c.complement.f z/(1-c.f z)
  rw [hder,show 1-c.f z=-(c.f z-1) by ring,neg_div_neg_eq]

/-- A single-valued primitive has zero contour integral on a circle.
Only differentiability along the circle and continuity of the
integrand there are needed, not holomorphicity in the interior. -/
theorem r46_primitive_circle (F G : ℂ → ℂ) (R : ℝ) (hR : 0≤R)
    (hF : ∀ z∈sphere (0:ℂ) R, HasDerivAt F (G z) z)
    (hG : ContinuousOn G (sphere (0:ℂ) R)) :
    (∮ z in C(0,R), G z)=0 := by
  let p := circleMap (0:ℂ) R
  let D : ℝ → ℂ := fun t => deriv p t * G (p t)
  have hp (t : ℝ) : p t∈sphere (0:ℂ) R := circleMap_mem_sphere _ hR _
  have hder (t : ℝ) : HasDerivAt (fun t => F (p t)) (D t) t := by
    have hh := (hF (p t) (hp t)).comp t ((hasDerivAt_circleMap 0 R t))
    simpa [D,p,Function.comp_def,deriv_circleMap,mul_comm] using hh
  have hc : ContinuousOn D (Icc 0 (2*Real.pi)) := by
    have hpd : Continuous (deriv p) := by
      dsimp [p]
      simp only [deriv_circleMap]
      exact (continuous_circleMap _ _).mul continuous_const
    exact hpd.continuousOn.mul
      (hG.comp (continuous_circleMap _ _).continuousOn (fun t _ => hp t))
  have hi := hc.intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hder t) hi
  have hend : p (2*Real.pi)=p 0 := by
    dsimp [p,circleMap]
    rw [show ((2*Real.pi:ℝ):ℂ)*Complex.I=2*(Real.pi:ℂ)*Complex.I by push_cast; ring]
    simp [Complex.exp_two_pi_mul_I]
  rw [hend,sub_self] at hh
  change (∫ t in (0:ℝ)..2*Real.pi, deriv p t • G (p t))=0
  simpa [D,smul_eq_mul] using hh

/-- Uniform exclusion of the infinite limit: a configuration with
unequal multiplicities cannot have |f|>1 along an enclosing circle. -/
theorem r46_boundary_not_infinity (c : Configuration) (r R : ℝ)
    (hc : c.Encloses r) (hrR : r<R) (hR0 : 0<R) (hR1 : R<1) :
    ∃ z∈sphere (0:ℂ) R, ‖c.f z‖≤1 := by
  by_contra! hbig
  let F : ℂ → ℂ := fun z => Complex.log (1-1/c.f z)
  let G : ℂ → ℂ := fun z => deriv c.f z/(c.f z-1)-deriv c.f z/c.f z
  have hsub : sphere (0:ℂ) R ⊆ disk :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hR1)
  have hn (z : ℂ) (hz : z∈sphere (0:ℂ) R) :
      c.f z≠0 ∧ c.f z-1≠0 := by
    constructor
    · intro he
      have hh := hbig z hz
      rw [he,norm_zero] at hh
      norm_num at hh
    · intro he
      have hh := hbig z hz
      rw [sub_eq_zero.mp he,norm_one] at hh
      exact (lt_irrefl _ hh)
  have hF (z : ℂ) (hz : z∈sphere (0:ℂ) R) : HasDerivAt F (G z) z := by
    obtain ⟨h0,h1⟩ := hn z hz
    have hnorm : ‖-(1/c.f z)‖<1 := by
      rw [norm_neg,norm_div,norm_one]
      exact (div_lt_one (norm_pos_iff.mpr h0)).2 (hbig z hz)
    have hslit : 1-1/c.f z∈Complex.slitPlane := by
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hnorm
    have hf := (c.holomorphic.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    have hr := (hasDerivAt_const z (1:ℂ)).div hf h0
    have hinner := hr.const_sub 1
    have hlog := (Complex.hasDerivAt_log hslit).comp z hinner
    have he : (1-1/c.f z)≠0 := Complex.slitPlane_ne_zero hslit
    convert hlog using 1
    dsimp [G]
    field_simp [h0,h1,he] <;> ring
  have hcont : ContinuousOn c.f (sphere (0:ℂ) R) :=
    c.holomorphic.continuousOn.mono hsub
  have hd : ContinuousOn (deriv c.f) (sphere (0:ℂ) R) :=
    (c.holomorphic.deriv isOpen_ball).continuousOn.mono hsub
  have ha := hd.div (hcont.sub continuousOn_const) (fun z hz => (hn z hz).2)
  have hb := hd.div hcont (fun z hz => (hn z hz).1)
  have hG : ContinuousOn G (sphere (0:ℂ) R) := ha.sub hb
  have hzero := r46_primitive_circle F G R hR0.le hF hG
  change (∮ z in C(0,R), deriv c.f z/(c.f z-1)-deriv c.f z/c.f z)=0 at hzero
  rw [circleIntegral.integral_sub (ha.circleIntegrable hR0.le) (hb.circleIntegrable hR0.le),
    r46_configuration_one_contour c r R hc hrR hR0 hR1,
    r45_configuration_zero_contour c r R hc hrR hR0 hR1,
    sub_eq_zero] at hzero
  have hpi : (2*(Real.pi:ℂ)*Complex.I)≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hm := mul_left_cancel₀ hpi hzero
  have hmass : c.oneMass=c.zeroMass := by exact_mod_cast hm
  exact c.unequal hmass.symm

end
end Goldberg
#print axioms Goldberg.r46_configuration_one_contour
#print axioms Goldberg.r46_primitive_circle
#print axioms Goldberg.r46_boundary_not_infinity
