import Problem1bModular
import Problem1bNomeDescent
import Problem1bPeriodicLift
import AnnulusLift

/- Actual cyclic subordination for a centered omitted-value function.
   No logarithmic-product identity is needed. The local branch is matched
   to a universal lift by a clopen argument, not by an assumed monodromy. -/
namespace NoWanderingDomains
open Complex Metric Set Filter
open scoped Topology

private theorem centered_local_branch (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (h0 : f 0 = 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ S : Set ℂ, IsOpen S ∧
      InjOn goldbergCyclicB S ∧ ∃ V : ℂ → ℂ,
        ContinuousOn V (ball (0 : ℂ) r) ∧ V 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) r, V z ∈ S ∧ ‖V z‖ < 1 ∧ goldbergCyclicB (V z) = f z) := by
  classical
  have hA := goldberg_cyclicB_holomorphic.analyticAt
    (Metric.isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1)))
  have hs : HasStrictDerivAt goldbergCyclicB (-(16 : ℂ)) 0 := by
    simpa [goldberg_cyclicB_deriv_zero.deriv] using hA.hasStrictDerivAt
  have hsF := hs.hasStrictFDerivAt_equiv (by norm_num : -(16 : ℂ) ≠ 0)
  let e := hsF.toOpenPartialHomeomorph goldbergCyclicB
  have he : (e : ℂ → ℂ) = goldbergCyclicB := hsF.toOpenPartialHomeomorph_coe
  have he0 : (0 : ℂ) ∈ e.source := hsF.mem_toOpenPartialHomeomorph_source
  have he1 : (1 : ℂ) ∈ e.target := by
    have h := hsF.image_mem_toOpenPartialHomeomorph_target
    simpa [goldberg_cyclicB_zero] using h
  have hInv : e.symm (1 : ℂ) = 0 := by
    have h := e.left_inv he0
    rw [he,goldberg_cyclicB_zero] at h
    exact h
  let V : ℂ → ℂ := fun z => e.symm (f z)
  have hV0 : V 0 = 0 := by simp [V,h0,hInv]
  have hfcont : ContinuousAt f 0 :=
    (hd.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1)))).continuousAt
  have hVcont : ContinuousAt V 0 := by
    have hh : ContinuousAt e.symm (f 0) := by rw [h0]; exact e.symm.continuousAt he1
    exact hh.comp hfcont
  have ht : ∀ᶠ z : ℂ in 𝓝 0, f z ∈ e.target :=
    hfcont.eventually (e.open_target.mem_nhds (by rw [h0]; exact he1))
  have hv : ∀ᶠ z : ℂ in 𝓝 0, V z ∈ ball (0 : ℂ) 1 :=
    hVcont.eventually (Metric.isOpen_ball.mem_nhds (by rw [hV0]; exact mem_ball_self one_pos))
  obtain ⟨d,hdpos,hdmem⟩ := Metric.eventually_nhds_iff.mp (ht.and hv)
  let r := min (d/2) (1/2)
  have hr : 0 < r := lt_min (half_pos hdpos) (by norm_num)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hmem (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
      f z ∈ e.target ∧ V z ∈ ball (0 : ℂ) 1 :=
    hdmem (lt_trans hz (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hdpos)))
  refine ⟨r,hr,hr1,e.source,e.open_source,?_,V,?_,hV0,?_⟩
  · rw [← he]
    exact e.injOn
  · exact e.continuousOn_symm.comp (hd.continuousOn.mono (ball_subset_ball hr1.le))
      (fun z hz => (hmem z hz).1)
  · intro z hz
    obtain ⟨htz,hvz⟩ := hmem z hz
    have hright := e.right_inv htz
    rw [he] at hright
    exact ⟨e.symm.map_source htz,mem_ball_zero_iff.mp hvz,hright⟩

/-- Two continuous lifts agreeing at one point agree on the entire
    preconnected source if one of them lies in an open injectivity chart.
    This is exactly the local-to-global matching needed at the cusp. -/
theorem goldberg_local_chart_match {U S : Set ℂ} {B W V : ℂ → ℂ}
    (hU : IsPreconnected U) (hS : IsOpen S) (hinj : InjOn B S)
    (hW : ContinuousOn W U) (hV : ContinuousOn V U)
    (hm : MapsTo V U S) (he : ∀ z ∈ U, B (W z) = B (V z))
    {c : ℂ} (hc : c ∈ U) (hcv : W c = V c) :
    ∀ z ∈ U, W z = V z := by
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  let W' : U → ℂ := fun z => W z
  let V' : U → ℂ := fun z => V z
  have hW' : Continuous W' := continuousOn_iff_continuous_domRestrict.mp hW
  have hV' : Continuous V' := continuousOn_iff_continuous_domRestrict.mp hV
  let E : Set U := {z | W' z = V' z}
  have hE : E = W' ⁻¹' S := by
    ext z
    constructor
    · intro hz
      change W' z = V' z at hz
      change W' z ∈ S
      rw [hz]
      exact hm z.property
    · intro hz
      exact hinj hz (hm z.property) (he z z.property)
  have hopen : IsOpen E := by rw [hE]; exact hS.preimage hW'
  have hclosed : IsClosed E := isClosed_eq hW' hV'
  have huniv : E = univ := (show IsClopen E from ⟨hclosed,hopen⟩).eq_univ
    ⟨⟨c,hc⟩,hcv⟩
  intro z hz
  have hh : (⟨z,hz⟩ : U) ∈ E := by rw [huniv]; trivial
  exact hh

/-- Subordination on the unit disk with its only 1-point at the origin.
    A simple 1-point is not required: the local inverse of B automatically
    preserves the multiplicity. -/
theorem goldberg_centered_subordination (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (h0 : f 0 = 1)
    (hn : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0)
    (h1 : ∀ z ∈ ball (0 : ℂ) 1, f z = 1 → z = 0) :
    ∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω (ball (0 : ℂ) 1) ∧
      MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧ ω 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, goldbergCyclicB (ω z) = f z := by
  classical
  obtain ⟨r,hr,hr1,S,hS,hinj,V,hV,hV0,hVprop⟩ := centered_local_branch f hd h0
  let Q : ℂ → ℂ := Function.Periodic.qParam 2
  have hQhol : Differentiable ℂ Q := fun z => Function.Periodic.differentiable_qParam (h := 2) z
  have hQne (z : ℂ) : Q z ≠ 0 := Function.Periodic.qParam_ne_zero (h := 2) z
  have hQunit (z : ℂ) (hz : 0 < z.im) : Q z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (Function.Periodic.norm_qParam_lt_one (by norm_num : (0 : ℝ) < 2) hz)
  let A : ℝ := -Real.log r / Real.pi + 1
  have hApos : 0 < A := by
    dsimp [A]
    have hl := Real.log_neg hr hr1
    have hp : 0 < -Real.log r / Real.pi := div_pos (neg_pos.mpr hl) Real.pi_pos
    linarith
  let U : Set ℂ := {z | 0 < z.im}
  let Uhi : Set ℂ := {z | A < z.im}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUconv : Convex ℝ U := convex_halfSpace_im_gt 0
  have hhiU : Uhi ⊆ U := fun _ hz => hApos.trans hz
  have hQsmall (z : ℂ) (hz : z ∈ Uhi) : Q z ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    change ‖Function.Periodic.qParam 2 z‖ < r
    rw [Function.Periodic.norm_qParam]
    rw [← Real.exp_log hr]
    apply Real.exp_lt_exp.mpr
    change -2 * Real.pi * z.im / 2 < Real.log r
    have hmul := mul_lt_mul_of_pos_left (show A < z.im from hz) Real.pi_pos
    have hAe : Real.pi * A = -Real.log r + Real.pi := by
      dsimp [A]; field_simp [Real.pi_ne_zero] <;> ring
    rw [hAe] at hmul
    linarith [Real.pi_pos]
  let c : ℂ := ((A+1 : ℝ) : ℂ)*Complex.I
  have hcim : c.im = A+1 := by simp [c,Complex.mul_im]
  have hchi : c ∈ Uhi := by change A < c.im; rw [hcim]; linarith
  have hc : c ∈ U := hhiU hchi
  have hVc := hVprop (Q c) (hQsmall c hchi)
  have hVne : V (Q c) ≠ 0 := by
    intro he
    have h := hVc.2.2
    rw [he,goldberg_cyclicB_zero] at h
    exact hQne c (h1 (Q c) (hQunit c hc) h.symm)
  let τ₀ := Function.Periodic.invQParam 2 (V (Q c))
  have hτ₀ : 0 < τ₀.im := goldberg_invQParam_im_pos hVne hVc.2.1
  let e₀ := halfPlaneToCayley τ₀
  have he₀ : e₀ ∈ ball (0 : ℂ) 1 := halfPlaneToCayley_mem_ball hτ₀
  let g : ℂ → ℂ := fun z => 1-f (Q z)
  have hg : DifferentiableOn ℂ g U :=
    (hd.comp hQhol.differentiableOn (fun z hz => hQunit z hz)).const_sub 1
  have hgn (z : ℂ) (hz : z ∈ U) : g z ≠ 0 ∧ g z ≠ 1 := by
    constructor
    · intro he
      exact hQne z (h1 (Q z) (hQunit z hz) (by dsimp [g] at he; linear_combination -he))
    · intro he
      exact hn (Q z) (hQunit z hz) (by dsimp [g] at he; linear_combination -he)
  have heq : modularLambda e₀ = g c := by
    change modularLambdaH (cayleyToHalfPlane (halfPlaneToCayley τ₀)) = 1-f (Q c)
    rw [cayleyToHalfPlane_halfPlaneToCayley hτ₀]
    have he := hVc.2.2
    unfold goldbergCyclicB at he
    rw [goldberg_cusp_eq_lambda hVne] at he
    change modularLambdaH τ₀ = _
    linear_combination -he
  obtain ⟨F,hF,hFm,hFe,hFc⟩ := goldberg_lambda_lift_convex hUopen hUconv hg hgn hc he₀ heq
  let W : ℂ → ℂ := fun z => Q (cayleyToHalfPlane (F z))
  have hCay : DifferentiableOn ℂ cayleyToHalfPlane (ball (0 : ℂ) 1) := by
    intro z hz
    unfold cayleyToHalfPlane
    fun_prop (disch := exact one_sub_ne_zero_of_mem_ball hz)
  have hW : DifferentiableOn ℂ W U :=
    hQhol.differentiableOn.comp (hCay.comp hF hFm) (fun _ _ => mem_univ _)
  have hWunit (z : ℂ) (hz : z ∈ U) : ‖W z‖ < 1 :=
    mem_ball_zero_iff.mp (hQunit _ (cayleyToHalfPlane_im_pos (hFm hz)))
  have hWB (z : ℂ) (hz : z ∈ U) : goldbergCyclicB (W z) = f (Q z) := by
    unfold goldbergCyclicB
    change 1-modularLambdaH_cusp (Function.Periodic.qParam 2 (cayleyToHalfPlane (F z))) = _
    rw [modularLambdaH_cusp_qParam]
    change 1-modularLambda (F z) = f (Q z)
    rw [hFe z hz]
    dsimp [g]
    ring
  have hWc : W c = V (Q c) := by
    change Q (cayleyToHalfPlane (F c)) = _
    rw [hFc]
    change Q (cayleyToHalfPlane (halfPlaneToCayley τ₀)) = _
    rw [cayleyToHalfPlane_halfPlaneToCayley hτ₀]
    exact Function.Periodic.qParam_right_inv (by norm_num : (2 : ℝ) ≠ 0) hVne
  have hmatch : ∀ z ∈ Uhi, W z = V (Q z) :=
    goldberg_local_chart_match (convex_halfSpace_im_gt A).isPreconnected hS hinj
      (hW.continuousOn.mono hhiU)
      (hV.comp hQhol.continuous.continuousOn hQsmall)
      (fun z hz => (hVprop (Q z) (hQsmall z hz)).1)
      (fun z hz => (hWB z (hhiU hz)).trans (hVprop (Q z) (hQsmall z hz)).2.2.symm)
      hchi hWc
  have hperiod : ∀ z ∈ U, W (z+2) = W z :=
    Goldberg1bPeriodicLift.periodic_of_local_nome W V A hW hmatch
  let W' := Goldberg1bNome.extend W
  have hW'hol : DifferentiableOn ℂ W' U := Goldberg1bNome.extend_holomorphic W hW
  have hW'period : Function.Periodic W' (2 : ℂ) := Goldberg1bNome.extend_periodic W hperiod
  have hW'eq (z : ℂ) (hz : z ∈ U) : W' z = W z := if_pos hz
  have hVcont : ContinuousAt V 0 := hV.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hQt : Tendsto Q Goldberg1bNome.Iinf (𝓝 (0 : ℂ)) := by
    exact (Function.Periodic.qParam_tendsto (by norm_num : (0 : ℝ) < 2)).mono_right nhdsWithin_le_nhds
  have hVt : Tendsto (fun z => V (Q z)) Goldberg1bNome.Iinf (𝓝 0) := by
    rw [← hV0]
    exact hVcont.tendsto.comp hQt
  have hev : ∀ᶠ z : ℂ in Goldberg1bNome.Iinf, A < z.im :=
    Filter.eventually_comap.mpr ((eventually_gt_atTop A).mono (by rintro t ht z rfl; exact ht))
  have hW't : Tendsto W' Goldberg1bNome.Iinf (𝓝 0) := by
    refine hVt.congr' ?_
    filter_upwards [hev] with z hz
    exact ((hW'eq z (hApos.trans hz)).trans (hmatch z hz)).symm
  obtain ⟨ω,hω,hωm,hω0,hωeq⟩ := Goldberg1bNome.periodic_nome_descent W'
    hW'period hW'hol (fun z hz => by rw [hW'eq z hz]; exact hWunit z hz) hW't
  refine ⟨ω,hω,hωm,hω0,?_⟩
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    rw [hω0,goldberg_cyclicB_zero,h0]
  · let τ := Function.Periodic.invQParam 2 z
    have hτ : 0 < τ.im := goldberg_invQParam_im_pos hz0 (mem_ball_zero_iff.mp hz)
    have hQτ : Q τ = z := Function.Periodic.qParam_right_inv (by norm_num : (2 : ℝ) ≠ 0) hz0
    have hωτ := hωeq τ hτ
    change ω (Q τ) = W' τ at hωτ
    rw [hQτ,hW'eq τ hτ] at hωτ
    rw [hωτ,hWB τ hτ,hQτ]

end NoWanderingDomains

#print axioms NoWanderingDomains.goldberg_local_chart_match
#print axioms NoWanderingDomains.goldberg_centered_subordination
