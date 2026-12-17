import Goldberg.R34FiniteFactorization

namespace Goldberg
noncomputable section
open scoped BigOperators Topology
open Metric Set Filter Complex

/-- Logarithmic derivative of the actual finite zero polynomial. -/
theorem r45_polynomial_log_deriv (s : Finset ℂ) (k : ℂ → ℕ) (z : ℂ)
    (hz : z∉s) :
    deriv (zeroPolynomial s k) z / zeroPolynomial s k z =
      ∑ a ∈ s, (k a:ℂ)/(z-a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have he : zeroPolynomial ∅ k = (fun _ : ℂ => (1:ℂ)) := by
        funext x; simp [zeroPolynomial]
      simp [he]
  | insert a s ha ih =>
      have hza : z≠a := fun h => hz (by simp [h])
      have hzs : z∉s := fun h => hz (Finset.mem_insert_of_mem h)
      have hp : z-a≠0 := sub_ne_zero.mpr hza
      have hq : zeroPolynomial s k z≠0 := zeroPolynomial_ne s k z hzs
      have he : zeroPolynomial (insert a s) k =
          fun x => (x-a)^k a*zeroPolynomial s k x := by
        funext x; simp [zeroPolynomial,Finset.prod_insert ha]
      have h1 := (((hasDerivAt_id z).sub_const a).pow (k a))
      have h2 := (zeroPolynomial_diff s k z).hasDerivAt
      have hd := (h1.mul h2).deriv
      simp only [id_eq,mul_one] at hd
      change deriv (fun x => (x-a)^k a*zeroPolynomial s k x) z =
        (k a:ℂ)*(z-a)^(k a-1)*zeroPolynomial s k z+
        (z-a)^k a*deriv (zeroPolynomial s k) z at hd
      rw [he,hd,Finset.sum_insert ha,← ih hzs]
      have hpow : (k a:ℂ)*(z-a)^(k a-1)*(z-a) = (k a:ℂ)*(z-a)^k a := by
        cases hk : k a with
        | zero => simp
        | succ n => simp [Nat.succ_sub_one,pow_succ,mul_assoc]
      let P := (z-a)^k a
      let Q := zeroPolynomial s k z
      let D := deriv (zeroPolynomial s k) z
      let A := (k a:ℂ)*(z-a)^(k a-1)
      have hP : P≠0 := pow_ne_zero _ hp
      have hQ : Q≠0 := hq
      have hA : A/P=(k a:ℂ)/(z-a) :=
        (div_eq_div_iff hP hp).2 hpow
      change (A*Q+P*D)/(P*Q)=(k a:ℂ)/(z-a)+D/Q
      rw [← hA]
      field_simp [hP,hQ] <;> ring

/-- The nonvanishing analytic factor contributes no logarithmic
contour integral. This is Cauchy's theorem applied to H'/H. -/
theorem r45_zero_free_contour (H : ℂ → ℂ) (R : ℝ)
    (hR : 0≤R) (hR1 : R<1)
    (hH : DifferentiableOn ℂ H disk) (hH0 : ∀ z∈disk,H z≠0) :
    (∮ z in C(0,R), deriv H z / H z)=0 := by
  have hd := (hH.deriv isOpen_ball).div hH hH0
  have hsub : closedBall (0:ℂ) R ⊆ disk := closedBall_subset_ball hR1
  apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    hR Set.countable_empty (hd.continuousOn.mono hsub)
  intro z hz
  exact hd.differentiableAt (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hz.1)))

/-- Each reciprocal factor has contour integral exactly 2*pi*i. -/
theorem r45_mark_contour (a : ℂ) (R : ℝ) (h : ‖a‖<R) :
    (∮ z in C(0,R), 1/(z-a))=2*(Real.pi:ℂ)*Complex.I := by
  have ha : a∈ball (0:ℂ) R := by simpa [mem_ball,dist_zero_right] using h
  have hh := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
    (s := ∅) (f := fun _ : ℂ => (1:ℂ)) Set.countable_empty ha continuousOn_const
    (fun z _ => differentiableAt_const (1:ℂ))
  simpa using hh

private theorem r45_reciprocal_continuous (a : ℂ) (R : ℝ)
    (h : ‖a‖<R) :
    ContinuousOn (fun z : ℂ => 1/(z-a)) (sphere (0:ℂ) R) := by
  apply continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
  intro z hz
  apply sub_ne_zero.mpr
  intro he
  change z=a at he
  subst z
  have hh : ‖a‖=R := by simpa [mem_sphere,dist_zero_right] using hz
  linarith

/-- Sum of logarithmic pole terms on a circle enclosing every mark.
All multiplicities are retained. -/
theorem r45_marked_sum_contour (s : Finset ℂ) (k : ℂ → ℕ) (R : ℝ)
    (hR : 0≤R) (hs : ∀ a∈s,‖a‖<R) :
    (∮ z in C(0,R), ∑ a ∈ s, (k a:ℂ)/(z-a)) =
      (2*(Real.pi:ℂ)*Complex.I)*((∑ a ∈ s,k a:ℕ):ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a s ha ih =>
      have hA := hs a (Finset.mem_insert_self _ _)
      have hS : ∀ x∈s,‖x‖<R := fun x hx => hs x (Finset.mem_insert_of_mem hx)
      have hcont (p : ℂ) (hp : ‖p‖<R) :
          ContinuousOn (fun z : ℂ => (k p:ℂ)/(z-p)) (sphere (0:ℂ) R) := by
        have h : ContinuousOn (fun z : ℂ => (k p:ℂ)*(1/(z-p))) (sphere (0:ℂ) R) :=
          continuousOn_const.mul (r45_reciprocal_continuous p R hp)
        simpa [div_eq_mul_inv] using
          (h : ContinuousOn (fun z : ℂ => (k p:ℂ)*(1/(z-p))) (sphere (0:ℂ) R))
      have hsum : ContinuousOn (fun z : ℂ => ∑ x ∈ s, (k x:ℂ)/(z-x))
          (sphere (0:ℂ) R) := by
        apply continuousOn_finset_sum
        intro x hx
        exact hcont x (hS x hx)
      simp only [Finset.sum_insert ha]
      rw [circleIntegral.integral_add ((hcont a hA).circleIntegrable hR) (hsum.circleIntegrable hR),
        ih hS]
      have hmark : (∮ z in C(0,R), (k a:ℂ)/(z-a)) =
          (k a:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
        simp_rw [show ∀ z : ℂ, (k a:ℂ)/(z-a)=(k a:ℂ)*(1/(z-a)) by
          intro z; ring]
        rw [circleIntegral.integral_const_mul,r45_mark_contour a R hA]
      rw [hmark]
      push_cast
      ring

/-- Argument principle in the actual finite-fibre Configuration.
This gives the winding integral around zero before converting it to
the modular deck word's abelianization. -/
theorem r45_configuration_zero_contour (c : Configuration) (r R : ℝ)
    (hc : c.Encloses r) (hrR : r<R) (hR0 : 0<R) (hR1 : R<1) :
    (∮ z in C(0,R), deriv c.f z / c.f z) =
      (2*(Real.pi:ℂ)*Complex.I)*(c.zeroMass:ℂ) := by
  classical
  obtain ⟨H,hHd,hH0,hfac⟩ := c.zero_factorization
  have hmarks : ∀ a∈c.zeros, ‖a‖<R := fun a ha => (hc.1 a ha).trans_lt hrR
  have hsub : closedBall (0:ℂ) R ⊆ disk := closedBall_subset_ball hR1
  have hlog := (hHd.deriv isOpen_ball).div hHd hH0
  have hsumcont : ContinuousOn (fun z : ℂ => ∑ a ∈ c.zeros,(c.zeroOrder a:ℂ)/(z-a))
      (sphere (0:ℂ) R) := by
    apply continuousOn_finset_sum
    intro a ha
    apply continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
    intro z hz
    have hzn : ‖z‖=R := by simpa [mem_sphere,dist_zero_right] using hz
    apply sub_ne_zero.mpr
    intro he
    change z=a at he
    rw [he] at hzn
    exact (not_lt_of_ge hzn.ge) (hmarks a ha)
  have hlogcont := hlog.continuousOn.mono (sphere_subset_closedBall.trans hsub)
  calc
    _ = ∮ z in C(0,R), (∑ a ∈ c.zeros,(c.zeroOrder a:ℂ)/(z-a))+deriv H z/H z := by
      apply circleIntegral.integral_congr hR0.le
      intro z hz
      have hzd := hsub (sphere_subset_closedBall hz)
      have hzn : ‖z‖=R := by simpa [mem_sphere,dist_zero_right] using hz
      have hzs : z∉c.zeros := fun h => (not_lt_of_ge hzn.ge) (hmarks z h)
      have hp := zeroPolynomial_ne c.zeros c.zeroOrder z hzs
      have hh := hH0 z hzd
      have hlocal : c.f =ᶠ[𝓝 z] fun w => zeroPolynomial c.zeros c.zeroOrder w * H w := by
        filter_upwards [isOpen_ball.mem_nhds hzd] with w hw
        exact hfac w hw
      have hd := (((zeroPolynomial_diff c.zeros c.zeroOrder z).hasDerivAt.mul
        (hHd.differentiableAt (isOpen_ball.mem_nhds hzd)).hasDerivAt).congr_of_eventuallyEq hlocal).deriv
      change deriv c.f z / c.f z = (∑ a ∈ c.zeros,(c.zeroOrder a:ℂ)/(z-a))+deriv H z/H z
      rw [hd,hfac z hzd,← r45_polynomial_log_deriv c.zeros c.zeroOrder z hzs]
      field_simp [hp,hh] <;> ring
    _ = _ := by
      have hsum := circleIntegral.integral_add (hsumcont.circleIntegrable hR0.le)
        (hlogcont.circleIntegrable hR0.le)
      change (∮ z in C(0,R), (∑ a ∈ c.zeros,(c.zeroOrder a:ℂ)/(z-a))+deriv H z/H z) =
        (∮ z in C(0,R), ∑ a ∈ c.zeros,(c.zeroOrder a:ℂ)/(z-a))+
        (∮ z in C(0,R), deriv H z/H z) at hsum
      rw [hsum,
        r45_marked_sum_contour c.zeros c.zeroOrder R hR0.le hmarks,
        r45_zero_free_contour H R hR0.le hR1 hHd hH0,add_zero]
      rfl

end
end Goldberg
#print axioms Goldberg.r45_polynomial_log_deriv
#print axioms Goldberg.r45_zero_free_contour
#print axioms Goldberg.r45_mark_contour
#print axioms Goldberg.r45_marked_sum_contour
#print axioms Goldberg.r45_configuration_zero_contour
