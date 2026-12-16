/-
Convex-domain logarithm proof adapted from the pinned upstream
NoWanderingDomains/NormalFamilies/StrongMontel/ModularLift.lean,
Copyright (c) 2026 Will (Ziang) Li, Apache-2.0,
revision 0a6497b0cc9ed39a6a705bf013449635894b56d0.
-/
import StripWidth

namespace NoWanderingDomains
open Complex Set Filter
open scoped Topology
noncomputable section

/-- A nonzero holomorphic function on an open convex domain has a
holomorphic logarithm. This extends the upstream ball theorem. -/
theorem r61_convex_log {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ}
    (hU : IsOpen U) (hC : Convex ℝ U) (hc : c∈U)
    (hd : DifferentiableOn ℂ f U) (hf : ∀ z∈U, f z≠0) :
    ∃ K : ℂ → ℂ, DifferentiableOn ℂ K U ∧
      ∀ z∈U, Complex.exp (K z)=f z := by
  have hderiv_diff : DifferentiableOn ℂ (deriv f) U :=
    ((hd.analyticOnNhd hU).deriv).differentiableOn
  have hh_diff : DifferentiableOn ℂ (fun z => deriv f z / f z) U :=
    hderiv_diff.div hd hf
  let Lg : ℂ → ℂ := Complex.starPrimitive c fun z => deriv f z / f z
  have hLg_deriv : ∀ z∈U, HasDerivAt Lg (deriv f z / f z) z :=
    fun z hz => Complex.hasDerivAt_starPrimitive hU (hC.starConvex hc) hh_diff hz
  have hLg_diff : DifferentiableOn ℂ Lg U :=
    fun z hz => (hLg_deriv z hz).differentiableAt.differentiableWithinAt
  have hq_deriv : ∀ z∈U, HasDerivAt (fun y => Complex.exp (Lg y) / f y) 0 z := by
    intro z hz
    have hfz : f z≠0 := hf z hz
    have hfd : HasDerivAt f (deriv f z) z :=
      (hd.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hexp : HasDerivAt (fun y => Complex.exp (Lg y))
        (Complex.exp (Lg z)*(deriv f z/f z)) z := (hLg_deriv z hz).cexp
    have hq := hexp.div hfd hfz
    have hv : (Complex.exp (Lg z)*(deriv f z/f z)*f z-
        Complex.exp (Lg z)*deriv f z)/f z^2=0 := by
      rw [mul_assoc,div_mul_cancel₀ _ hfz,sub_self,zero_div]
    rwa [hv] at hq
  have hqd : DifferentiableOn ℂ (fun y => Complex.exp (Lg y)/f y) U :=
    fun z hz => (hq_deriv z hz).differentiableAt.differentiableWithinAt
  have hqf : ∀ z∈U, fderivWithin ℂ (fun y => Complex.exp (Lg y)/f y) U z=0 := by
    intro z hz
    have h0 : HasFDerivAt (fun y => Complex.exp (Lg y)/f y)
        (0 : ℂ →L[ℂ] ℂ) z := by
      have hh := (hq_deriv z hz).hasFDerivAt
      rwa [ContinuousLinearMap.toSpanSingleton_zero] at hh
    exact h0.hasFDerivWithinAt.fderivWithin (hU.uniqueDiffWithinAt hz)
  have hconst : ∀ z∈U, Complex.exp (Lg z)/f z=Complex.exp (Lg c)/f c :=
    fun z hz => hC.is_const_of_fderivWithin_eq_zero hqd hqf hz hc
  refine ⟨fun z => Lg z-Lg c+Complex.log (f c),?_,?_⟩
  · exact (hLg_diff.sub_const (Lg c)).add_const (Complex.log (f c))
  · intro z hz
    have hfz := hf z hz
    have hfc := hf c hc
    have hec := Complex.exp_ne_zero (Lg c)
    have h1 : Complex.exp (Lg z)*f c=Complex.exp (Lg c)*f z := by
      have hh := hconst z hz
      rwa [div_eq_div_iff hfz hfc] at hh
    rw [Complex.exp_add,Complex.exp_sub,Complex.exp_log hfc,
      div_mul_eq_mul_div,div_eq_iff hec,h1]
    ring

/-- The actual periodic holomorphic function determines a single
integer log increment; subtracting it gives a periodic logarithm
with the correct real part. No chosen symmetric branch or winding
premise is needed. -/
theorem r61_periodic_log {h : ℝ} (hh : 0<h) (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (goldberg_horizStrip h))
    (hf : ∀ z∈goldberg_horizStrip h,f z≠0)
    (hp : ∀ z∈goldberg_horizStrip h,f (z+1)=f z) :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip h) ∧
      (∀ z∈goldberg_horizStrip h,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip h,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=f z) ∧
      (∀ z∈goldberg_horizStrip h,
        (g z).re=Real.log ‖f z‖+2*Real.pi*(k:ℝ)*z.im) := by
  let U := goldberg_horizStrip h
  have hU : IsOpen U := goldberg_horizStrip_open h
  have hC : Convex ℝ U := goldberg_horizStrip_convex h
  have h0 : (0:ℂ)∈U := by change -h<(0:ℂ).im ∧ (0:ℂ).im<h; simp; linarith
  have hs : ∀ z∈U,z+1∈U := by
    intro z hz
    change -h<z.im ∧ z.im<h at hz
    change -h<(z+1).im ∧ (z+1).im<h
    simpa using hz
  obtain ⟨K,hK,hKe⟩ := r61_convex_log hU hC h0 hd hf
  let D : ℂ → ℂ := fun z => K (z+1)-K z
  have hDd : DifferentiableOn ℂ D U := by
    exact (hK.comp (differentiableOn_id.add_const 1) hs).sub hK
  have hDe : ∀ z∈U,Complex.exp (D z)=1 := by
    intro z hz
    dsimp [D]
    rw [Complex.exp_sub,hKe _ (hs _ hz),hKe _ hz,hp _ hz,div_self (hf _ hz)]
  have hDder : ∀ z∈U, HasDerivAt D 0 z := by
    intro z hz
    have hd0 := (hDd.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have he : (fun w => Complex.exp (D w)) =ᶠ[𝓝 z] (fun _ : ℂ => (1:ℂ)) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact hDe w hw
    have hzero : HasDerivAt (fun w => Complex.exp (D w)) 0 z :=
      (hasDerivAt_const z (1:ℂ)).congr_of_eventuallyEq he
    have hval := hd0.cexp.unique hzero
    have hdv : deriv D z=0 := (mul_eq_zero.mp hval).resolve_left (Complex.exp_ne_zero _)
    simpa only [hdv] using hd0
  have hDfd : ∀ z∈U,fderivWithin ℂ D U z=0 := by
    intro z hz
    have hfd := (hDder z hz).hasFDerivAt
    rw [ContinuousLinearMap.toSpanSingleton_zero] at hfd
    exact hfd.hasFDerivWithinAt.fderivWithin (hU.uniqueDiffWithinAt hz)
  have hDconst : ∀ z∈U,D z=D 0 :=
    fun z hz => hC.is_const_of_fderivWithin_eq_zero hDd hDfd hz h0
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp (hDe 0 h0)
  let a : ℂ := (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)
  let g : ℂ → ℂ := fun z => K z-a*z
  refine ⟨k,g,hK.sub ((differentiableOn_const a).mul differentiableOn_id),?_,?_,?_⟩
  · intro z hz
    have hdiff : K (z+1)-K z=a := (hDconst z hz).trans hk
    dsimp [g]
    linear_combination hdiff
  · intro z hz
    have he : g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z=K z := by
      dsimp [g,a]; ring
    rw [he,hKe z hz]
  · intro z hz
    have hn := congrArg (fun w : ℂ => ‖w‖) (hKe z hz)
    change ‖Complex.exp (K z)‖=‖f z‖ at hn
    rw [Complex.norm_exp] at hn
    have hre : (K z).re=Real.log ‖f z‖ := by rw [← hn,Real.log_exp]
    simp [g,a,Complex.sub_re,Complex.mul_re,Complex.mul_im,hre] <;> ring <;> simp

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r61_convex_log
#print axioms NoWanderingDomains.r61_periodic_log
