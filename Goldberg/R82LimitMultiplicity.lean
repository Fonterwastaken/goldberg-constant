import Goldberg.R46InfinityExclusion
import Goldberg.R77Compactness
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace Goldberg
open Complex Metric Set Filter
open scoped BigOperators Topology
noncomputable section

/-- Argument principle without presupposing an admissible configuration.
In particular the finite fibre may be empty; its count is determined
by the actual contour integral. This is needed for constructing a
limit configuration without assuming its nonempty unequal fibres. -/
theorem r82_fibre_contour (f : ℂ → ℂ) (s : Finset ℂ) (k : ℂ → ℕ)
    (hf : DifferentiableOn ℂ f disk)
    (hzeros : ∀ z∈disk,f z=0 ↔ z∈s)
    (horder : ∀ a∈s,HasOrder f 0 a (k a))
    (R : ℝ) (hR0 : 0<R) (hR1 : R<1)
    (hmarks : ∀ a∈s,‖a‖<R) :
    (∮ z in C(0,R),deriv f z/f z)=
      (2*(Real.pi:ℂ)*Complex.I)*((∑ a∈s,k a:ℕ):ℂ) := by
  classical
  obtain ⟨H,hHd,hH0,hfac⟩ := finite_zero_factorization f s k hf hzeros horder
  have hsub : closedBall (0:ℂ) R ⊆ disk := closedBall_subset_ball hR1
  have hlog := (hHd.deriv isOpen_ball).div hHd hH0
  have hsumcont : ContinuousOn (fun z : ℂ => ∑ a ∈ s,(k a:ℂ)/(z-a))
      (sphere (0:ℂ) R) := by
    apply continuousOn_finset_sum
    intro a ha
    apply continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
    intro z hz
    have hzn : ‖z‖=R := by simpa [mem_sphere,dist_zero_right] using hz
    exact sub_ne_zero.mpr (fun he => (not_lt_of_ge (by rw [← he]; exact hzn.ge)) (hmarks a ha))
  have hlogcont := hlog.continuousOn.mono (sphere_subset_closedBall.trans hsub)
  calc
    _ = ∮ z in C(0,R), (∑ a ∈ s,(k a:ℂ)/(z-a))+deriv H z/H z := by
      apply circleIntegral.integral_congr hR0.le
      intro z hz
      have hzd := hsub (sphere_subset_closedBall hz)
      have hzn : ‖z‖=R := by simpa [mem_sphere,dist_zero_right] using hz
      have hzs : z∉s := fun h => (not_lt_of_ge hzn.ge) (hmarks z h)
      have hp := zeroPolynomial_ne s k z hzs
      have hh := hH0 z hzd
      have hlocal : f =ᶠ[𝓝 z] fun w => zeroPolynomial s k w * H w := by
        filter_upwards [isOpen_ball.mem_nhds hzd] with w hw
        exact hfac w hw
      have hd := (((zeroPolynomial_diff s k z).hasDerivAt.mul
        (hHd.differentiableAt (isOpen_ball.mem_nhds hzd)).hasDerivAt).congr_of_eventuallyEq hlocal).deriv
      change deriv f z / f z = (∑ a ∈ s,(k a:ℂ)/(z-a))+deriv H z/H z
      rw [hd,hfac z hzd,← r45_polynomial_log_deriv s k z hzs]
      field_simp [hp,hh] <;> ring
    _ = _ := by
      rw [circleIntegral.integral_add (hsumcont.circleIntegrable hR0.le)
        (hlogcont.circleIntegrable hR0.le),
        r45_marked_sum_contour s k R hR0.le hmarks,
        r45_zero_free_contour H R hR0.le hR1 hHd hH0,add_zero]
      rfl


/-- Nonconstant holomorphic functions admit an actual positive local
order at every marked value. No multiplicity witness is assumed. -/
theorem r82_local_order (f : ℂ → ℂ) (v p : ℂ)
    (hf : DifferentiableOn ℂ f disk) (hp : p∈disk) (hv : f p=v)
    (hne : ∃ q∈disk,f q≠v) : ∃ k : ℕ,HasOrder f v p k := by
  let F : ℂ → ℂ := fun z => f z-v
  have hd : DifferentiableOn ℂ F disk := hf.sub_const v
  have hA : AnalyticOnNhd ℂ F disk := fun z hz =>
    hd.analyticAt (isOpen_ball.mem_nhds hz)
  have hn : ¬ ∀ᶠ z in 𝓝 p,F z=0 := by
    intro he
    have hh := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0:ℂ) 1).isPreconnected hp he
    obtain ⟨q,hq,hqv⟩ := hne
    exact hqv (sub_eq_zero.mp (hh hq))
  obtain ⟨n,g,hg,hg0,he⟩ := ((hA p hp).exists_eventuallyEq_pow_smul_nonzero_iff).2 hn
  have hnpos : 0<n := by
    by_contra! h
    have h0 : n=0 := by omega
    have hh := he.self_of_nhds
    simp [F,hv,h0] at hh
    exact hg0 hh.symm
  have hlocal : ∀ᶠ z in 𝓝 p, z∈disk ∧ AnalyticAt ℂ g z ∧
      f z-v=(z-p)^n*g z := by
    filter_upwards [isOpen_ball.mem_nhds hp,hg.eventually_analyticAt,he] with z hz ha hb
    exact ⟨hz,ha,by simpa [F,smul_eq_mul] using hb⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hlocal
  refine ⟨n,hnpos,δ,hδ,?_,g,?_,hg0,?_⟩
  · exact fun z hz => (hsub hz).1
  · intro z hz
    exact (hsub hz).2.1.differentiableAt.differentiableWithinAt
  · exact fun z hz => (hsub hz).2.2

/-- The actual contour integral is invariant under sufficiently
small uniform perturbation on an enclosing circle. The ratio has
a single-valued logarithm near the circle. No convergence of
derivatives and no assumed equality of multiplicity is required. -/
theorem r82_contour_stable (f g : ℂ → ℂ) (R : ℝ)
    (hR : 0<R) (hR1 : R<1)
    (hf : DifferentiableOn ℂ f disk) (hg : DifferentiableOn ℂ g disk)
    (hf0 : ∀ z∈sphere (0:ℂ) R,f z≠0)
    (hclose : ∀ z∈sphere (0:ℂ) R,‖g z-f z‖<‖f z‖) :
    (∮ z in C(0,R),deriv g z/g z) =
      (∮ z in C(0,R),deriv f z/f z) := by
  let F : ℂ → ℂ := fun z => Complex.log (g z/f z)
  let G : ℂ → ℂ := fun z => deriv g z/g z-deriv f z/f z
  have hsub : sphere (0:ℂ) R ⊆ disk :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hR1)
  have hg0 (z : ℂ) (hz : z∈sphere (0:ℂ) R) : g z≠0 := by
    intro h
    have hh := hclose z hz
    rw [h,zero_sub,norm_neg] at hh
    exact (lt_irrefl _ hh)
  have hder (z : ℂ) (hz : z∈sphere (0:ℂ) R) : HasDerivAt F (G z) z := by
    have hf' := (hf.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    have hg' := (hg.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    have he : g z/f z=1+(g z-f z)/f z := by field_simp [hf0 z hz] <;> ring
    have hn : ‖(g z-f z)/f z‖<1 := by
      rw [norm_div]
      exact (div_lt_one (norm_pos_iff.mpr (hf0 z hz))).2 (hclose z hz)
    have hslit : g z/f z∈Complex.slitPlane := by
      rw [he]
      exact Complex.mem_slitPlane_of_norm_lt_one hn
    have hh := (Complex.hasDerivAt_log hslit).comp z (hg'.div hf' (hf0 z hz))
    convert hh using 1
    dsimp [G]
    field_simp [hf0 z hz,hg0 z hz] <;> ring
  have hfc := hf.continuousOn.mono hsub
  have hgc := hg.continuousOn.mono hsub
  have hfd := (hf.deriv isOpen_ball).continuousOn.mono hsub
  have hgd := (hg.deriv isOpen_ball).continuousOn.mono hsub
  have ha := hgd.div hgc hg0
  have hb := hfd.div hfc hf0
  have hzero := r46_primitive_circle F G R hR.le hder (ha.sub hb)
  change (∮ z in C(0,R),deriv g z/g z-deriv f z/f z)=0 at hzero
  rw [circleIntegral.integral_sub (ha.circleIntegrable hR.le)
    (hb.circleIntegrable hR.le),sub_eq_zero] at hzero
  exact hzero

end
end Goldberg

#print axioms Goldberg.r82_fibre_contour
#print axioms Goldberg.r82_local_order
#print axioms Goldberg.r82_contour_stable
