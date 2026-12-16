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
        r45_zero_free_contour H R hR0.le hR1 hHd hH0,add_zero] <;> rfl


/-- Nonconstant holomorphic functions have an actual positive local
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
  have hdiff := circleIntegral.integral_sub (ha.circleIntegrable hR.le)
    (hb.circleIntegrable hR.le)
  have hdiff' : (∮ z in C(0,R),deriv g z/g z-deriv f z/f z) =
      (∮ z in C(0,R),deriv g z/g z)-(∮ z in C(0,R),deriv f z/f z) := by
    simpa only [Pi.div_apply,Pi.sub_apply] using hdiff
  have hzero' : (∮ z in C(0,R),deriv g z/g z-deriv f z/f z)=0 := hzero
  rw [hdiff'] at hzero'
  exact sub_eq_zero.mp hzero'

/-- Every fibre of a nonconstant holomorphic map contained in a
strictly interior closed disk is finite. The proof uses a finite
subcover of actual neighborhoods isolating the fibre, not a
priori bounds on the number of marked points. -/
theorem r82_finite_fibre (f : ℂ → ℂ) (v : ℂ) (r : ℝ)
    (hr : r<1) (hf : DifferentiableOn ℂ f disk)
    (hne : ∃ q∈disk,f q≠v)
    (henc : ∀ z∈disk,f z=v → ‖z‖≤r) :
    {z : ℂ | z∈disk ∧ f z=v}.Finite := by
  classical
  let F : ℂ → ℂ := fun z => f z-v
  let U : ℂ → Set ℂ := fun x => {z | f z=v → z=x}
  have hA : AnalyticOnNhd ℂ F disk := fun z hz =>
    (hf.sub_const v).analyticAt (isOpen_ball.mem_nhds hz)
  have hn (x : ℂ) (hx : x∈closedBall (0:ℂ) r) : U x∈𝓝 x := by
    have hxd : x∈disk := closedBall_subset_ball hr hx
    rcases (hA x hxd).eventually_eq_zero_or_eventually_ne_zero with he|he
    · exfalso
      have hh := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0:ℂ) 1).isPreconnected hxd he
      obtain ⟨q,hq,hqv⟩ := hne
      exact hqv (sub_eq_zero.mp (hh hq))
    · rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with z hz
      change f z=v → z=x
      intro hv
      by_contra hne'
      exact (hz (by simpa using hne')) (by simp [F,hv])
  obtain ⟨t,ht,hcov⟩ := (isCompact_closedBall (0:ℂ) r).elim_nhds_subcover U hn
  apply t.finite_toSet.subset
  intro z hz
  have hz' : z∈closedBall (0:ℂ) r := by
    rw [mem_closedBall,dist_zero_right]
    exact henc z hz.1 hz.2
  obtain ⟨x,hxt,hzx⟩ := mem_iUnion₂.mp (hcov hz')
  have he : z=x := hzx hz.2
  simpa [he] using hxt

/-- Admissibility of the actual nonconstant holomorphic limit is
recovered from its exterior fibre enclosure and one sufficiently
close member of the sequence. In particular neither nonemptiness
nor inequality of multiplicities of the limit is assumed. -/
theorem r82_limit_configuration (f : ℂ → ℂ) (c : Configuration)
    (r R : ℝ) (hrR : r<R) (hR : 0<R) (hR1 : R<1)
    (hf : DifferentiableOn ℂ f disk)
    (hne : ∀ v : ℂ,∃ q∈disk,f q≠v)
    (henc : ∀ z∈disk,(f z=0 ∨ f z=1) → ‖z‖≤r)
    (hc : c.Encloses r)
    (hclose : ∀ z∈sphere (0:ℂ) R,
      norm (c.f z - f z) < min (norm (f z)) (norm (f z - 1))) :
    ∃ d : Configuration,d.f=f ∧ d.Encloses r ∧
      d.zeroMass=c.zeroMass ∧ d.oneMass=c.oneMass := by
  classical
  have hr : r<1 := hrR.trans hR1
  let s0 := (r82_finite_fibre f 0 r hr hf (hne 0)
    (fun z hz h => henc z hz (Or.inl h))).toFinset
  let s1 := (r82_finite_fibre f 1 r hr hf (hne 1)
    (fun z hz h => henc z hz (Or.inr h))).toFinset
  have hs0 (z : ℂ) : z∈s0 ↔ z∈disk ∧ f z=0 := by simp [s0]
  have hs1 (z : ℂ) : z∈s1 ↔ z∈disk ∧ f z=1 := by simp [s1]
  choose k0 hk0 using fun z (hz : z∈s0) =>
    r82_local_order f 0 z hf ((hs0 z).1 hz).1 ((hs0 z).1 hz).2 (hne 0)
  choose k1 hk1 using fun z (hz : z∈s1) =>
    r82_local_order f 1 z hf ((hs1 z).1 hz).1 ((hs1 z).1 hz).2 (hne 1)
  let m0 : ℂ → ℕ := fun z => if h : z∈s0 then k0 z h else 0
  let m1 : ℂ → ℕ := fun z => if h : z∈s1 then k1 z h else 0
  have hm0 (z : ℂ) (hz : z∈s0) : HasOrder f 0 z (m0 z) := by
    simpa [m0,hz] using hk0 z hz
  have hm1 (z : ℂ) (hz : z∈s1) : HasOrder f 1 z (m1 z) := by
    simpa [m1,hz] using hk1 z hz
  have hmarks0 (z : ℂ) (hz : z∈s0) : ‖z‖≤r :=
    henc z ((hs0 z).1 hz).1 (Or.inl ((hs0 z).1 hz).2)
  have hmarks1 (z : ℂ) (hz : z∈s1) : ‖z‖≤r :=
    henc z ((hs1 z).1 hz).1 (Or.inr ((hs1 z).1 hz).2)
  have hsub : sphere (0:ℂ) R ⊆ disk :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hR1)
  have hf0 (z : ℂ) (hz : z∈sphere (0:ℂ) R) : f z≠0 := by
    intro he
    have hn : ‖z‖=R := by simpa [mem_sphere,dist_zero_right] using hz
    have hh := henc z (hsub hz) (Or.inl he)
    rw [hn] at hh
    exact (not_le_of_gt hrR) hh
  have hf1 (z : ℂ) (hz : z∈sphere (0:ℂ) R) : f z-1≠0 := by
    intro he
    have hn : ‖z‖=R := by simpa [mem_sphere,dist_zero_right] using hz
    have hh := henc z (hsub hz) (Or.inr (sub_eq_zero.mp he))
    rw [hn] at hh
    exact (not_le_of_gt hrR) hh
  have he0 := r82_fibre_contour f s0 m0 hf
    (fun z hz => ⟨fun h => (hs0 z).2 ⟨hz,h⟩,fun h => ((hs0 z).1 h).2⟩)
    hm0 R hR hR1 (fun z hz => (hmarks0 z hz).trans_lt hrR)
  have horder1 (z : ℂ) (hz : z∈s1) :
      HasOrder (fun w => f w-1) 0 z (m1 z) := by
    simpa only [HasOrder,sub_zero] using hm1 z hz
  have he1 := r82_fibre_contour (fun w => f w-1) s1 m1 (hf.sub_const 1)
    (fun z hz => ⟨fun h => (hs1 z).2 ⟨hz,sub_eq_zero.mp h⟩,
      fun h => sub_eq_zero.mpr ((hs1 z).1 h).2⟩)
    horder1 R hR hR1 (fun z hz => (hmarks1 z hz).trans_lt hrR)
  have hstable0 := r82_contour_stable f c.f R hR hR1 hf c.holomorphic hf0
    (fun z hz => (hclose z hz).trans_le (min_le_left _ _))
  have hstable1 := r82_contour_stable (fun w => f w-1) (fun w => c.f w-1)
    R hR hR1 (hf.sub_const 1) (c.holomorphic.sub_const 1) hf1 (by
      intro z hz
      have hh := (hclose z hz).trans_le (min_le_right _ _)
      convert hh using 2 <;> ring)
  have hc0 := r45_configuration_zero_contour c r R hc hrR hR hR1
  have hc1 := r46_configuration_one_contour c r R hc hrR hR hR1
  have hder_sub (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g disk) :
      ∀ z∈sphere (0:ℂ) R,deriv (fun w => g w-1) z=deriv g z :=
    fun z hz => ((hg.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt.sub_const 1).deriv
  have hc1' : (∮ z in C(0,R),deriv (fun w => c.f w-1) z/(c.f z-1))=
      (2*(Real.pi:ℂ)*Complex.I)*(c.oneMass:ℂ) := by
    rw [← hc1]
    apply circleIntegral.integral_congr hR.le
    intro z hz
    change deriv (fun w => c.f w-1) z/(c.f z-1)=deriv c.f z/(c.f z-1)
    rw [hder_sub c.f c.holomorphic z hz]
  rw [hc0,he0] at hstable0
  rw [hc1',he1] at hstable1
  have hpi : (2*(Real.pi:ℂ)*Complex.I)≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hmass0 : (∑ z∈s0,m0 z)=c.zeroMass := by
    have h := mul_left_cancel₀ hpi hstable0
    exact_mod_cast h.symm
  have hmass1 : (∑ z∈s1,m1 z)=c.oneMass := by
    have h := mul_left_cancel₀ hpi hstable1
    exact_mod_cast h.symm
  have hne0 : s0.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rw [he,Finset.sum_empty] at hmass0
    have hcpos := Finset.card_pos.mpr c.zeros_nonempty
    have hc_le := c.zero_card_le_mass
    omega
  have hne1 : s1.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rw [he,Finset.sum_empty] at hmass1
    have hcpos := Finset.card_pos.mpr c.ones_nonempty
    have hc_le := c.one_card_le_mass
    omega
  let d : Configuration :=
    { f := f
      holomorphic := hf
      zeros := s0
      ones := s1
      zeros_nonempty := hne0
      ones_nonempty := hne1
      zeros_spec := hs0
      ones_spec := hs1
      zeroOrder := m0
      oneOrder := m1
      zero_order := hm0
      one_order := hm1
      unequal := by rw [hmass0,hmass1]; exact c.unequal }
  exact ⟨d,rfl,⟨hmarks0,hmarks1⟩,hmass0,hmass1⟩


end
end Goldberg

#print axioms Goldberg.r82_fibre_contour
#print axioms Goldberg.r82_local_order
#print axioms Goldberg.r82_contour_stable

#print axioms Goldberg.r82_finite_fibre
#print axioms Goldberg.r82_limit_configuration
