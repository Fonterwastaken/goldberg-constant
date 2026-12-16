import Problem1bBulkConvergence
import Problem1bBoundaryCoordinates
import Problem1bRaySelection

namespace Goldberg1bPortable
open Filter Set Metric Complex NoWanderingDomains Goldberg1bBoundary
open scoped Topology
set_option maxHeartbeats 1500000

theorem extreme_delta_zero (S : ExtremeSequence) :
    Tendsto S.delta atTop (𝓝 0) := by
  change Tendsto (fun n => 1-‖S.b n‖) atTop (𝓝 0)
  simpa only [sub_self] using
    (tendsto_const_nhds (x:=(1:ℝ))).sub (extreme_outer_norm_tends_one S)

def DiameterLift (S : ExtremeSequence) (c : ℝ) (A : CenteredMaps) : Prop :=
  ∀ᶠ n in atTop, ∀ q∈diskU,
    S.f n (diameterA c ‖S.b n‖ q)=goldbergCyclicB (A.ω n q)

theorem extreme_diameter_lift (S : ExtremeSequence) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ A : CenteredMaps, DiameterLift S c A := by
  classical
  let P (n : ℕ) (ω : ℂ → ℂ) : Prop :=
    DifferentiableOn ℂ ω diskU ∧ MapsTo ω diskU diskU ∧ ω 0=0 ∧
    ∀ q∈diskU, S.f n (diameterA c ‖S.b n‖ q)=goldbergCyclicB (ω q)
  have he : ∀ᶠ n in atTop, ∃ ω, P n ω := by
    filter_upwards [extreme_ordered_escape S c hc hc1] with n hn
    have hhol : DifferentiableOn ℂ (S.f n) (ball (0:ℂ) 1) := by
      rw [← disk_eq_ball]; exact (S.admissible n).1.1
    have hzero : ∀ z∈ball (0:ℂ) 1, S.f n z=0 → z=0 := by
      rw [← disk_eq_ball]; exact (S.admissible n).1.2.2.2.2.1
    have h1 : S.f n (‖S.b n‖:ℂ)=1 := by rw [← S.rotated n]; exact S.b_one n
    have hex : ∀ z∈ball (0:ℂ) 1, c<‖z‖ → S.f n z=1 → z=(‖S.b n‖:ℂ) := by
      intro z hz hcz hz1
      rcases S.exhaust n z (by rwa [disk_eq_ball]) hz1 with h|h
      · rw [h] at hcz; linarith [hn.1]
      · rw [h]; exact S.rotated n
    exact goldberg_diameter_lift c ‖S.b n‖ hc hn.2 (S.b_mem n) (S.f n) hhol hzero h1 hex
  let ω (n : ℕ) : ℂ → ℂ := if h : ∃ ω, P n ω then Classical.choose h else id
  have hω (n : ℕ) : DifferentiableOn ℂ (ω n) diskU ∧ MapsTo (ω n) diskU diskU ∧ ω n 0=0 := by
    dsimp only [ω]
    split_ifs with h
    · exact ⟨(Classical.choose_spec h).1,(Classical.choose_spec h).2.1,(Classical.choose_spec h).2.2.1⟩
    · exact ⟨differentiable_id.differentiableOn,mapsTo_id _,rfl⟩
  let A : CenteredMaps := ⟨ω,fun n => (hω n).1,fun n => (hω n).2.1,fun n => (hω n).2.2⟩
  refine ⟨A,?_⟩
  filter_upwards [he] with n hn
  change ∀ q∈diskU, S.f n (diameterA c ‖S.b n‖ q)=goldbergCyclicB (ω n q)
  dsimp only [ω]
  rw [dif_pos hn]
  exact (Classical.choose_spec hn).2.2.2

noncomputable def rayQ (c s x : ℝ) : ℝ :=
  ((1-s)*(x-c)-(s-c)*(1-x))/((1-s)*(x-c)+(s-c)*(1-x))

theorem rayQ_geometry (c s x : ℝ) (hc : 0 < c) (hcx : c < x)
    (hxs : x < s) (hs : s < 1) :
    -1 < rayQ c s x ∧ rayQ c s x < 0 ∧
    diameterQ c s (x:ℂ)=(rayQ c s x:ℂ) ∧
    1+rayQ c s x=2*(1-s)*(x-c)/((1-s)*(x-c)+(s-c)*(1-x)) := by
  have ha : 0 < (1-s)*(x-c) := mul_pos (sub_pos.mpr hs) (sub_pos.mpr hcx)
  have hb : 0 < (s-c)*(1-x) := mul_pos (sub_pos.mpr (hcx.trans hxs)) (sub_pos.mpr (hxs.trans hs))
  have hd : 0 < (1-s)*(x-c)+(s-c)*(1-x) := add_pos ha hb
  have hab : (1-s)*(x-c)-(s-c)*(1-x)= (x-s)*(1-c) := by ring
  have hneg : (x-s)*(1-c)<0 := mul_neg_of_neg_of_pos (sub_neg.mpr hxs) (sub_pos.mpr (hcx.trans (hxs.trans hs)))
  refine ⟨?_,?_,?_,?_⟩
  · unfold rayQ
    apply (lt_div_iff₀ hd).mpr
    linarith
  · unfold rayQ
    rw [hab]
    exact div_neg_of_neg_of_pos hneg hd
  · unfold diameterQ rayQ
    push_cast
    rfl
  · unfold rayQ
    field_simp [hd.ne'] <;> ring

/-- Actual ray coefficient computed from the bulk limit, with no free
    asymptotic assumption about the selected modular map. -/
theorem extreme_ray_data (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (c x : ℝ) (hc : 0 < c) (hcx : c < x) (hx : x < 1)
    (A : CenteredMaps) (hA : DiameterLift S c A) :
    RayData A (fun n => diameterQ c ‖S.b n‖ (x:ℂ))
      (Real.pi^2*(2*(x-c)/((1-c)*(1+x)))) := by
  let s := fun n => ‖S.b n‖
  let D := fun n => (1-s n)*(x-c)+(s n-c)*(1-x)
  let d := (1-c)*(1-x)
  have hd : 0 < d := mul_pos (sub_pos.mpr (hcx.trans hx)) (sub_pos.mpr hx)
  have hs := extreme_outer_norm_tends_one S
  have hδ := extreme_delta_zero S
  have hD : Tendsto D atTop (𝓝 d) := by
    have hh := (hδ.mul (tendsto_const_nhds (x:=x-c))).add
      ((hs.sub (tendsto_const_nhds (x:=c))).mul (tendsto_const_nhds (x:=1-x)))
    simpa [D,d,s,ExtremeSequence.delta] using hh
  have hxs := (tendsto_order.mp hs).1 x hx
  have hgeom : ∀ᶠ n in atTop, -1<rayQ c (s n) x ∧ rayQ c (s n) x<0 ∧
      diameterQ c (s n) (x:ℂ)=(rayQ c (s n) x:ℂ) ∧
      1+rayQ c (s n) x=2*(1-s n)*(x-c)/D n := by
    filter_upwards [hxs] with n hn
    exact rayQ_geometry c (s n) x hc hcx hn (S.b_mem n)
  have hqU : ∀ᶠ n in atTop, diameterQ c (s n) (x:ℂ)∈diskU := by
    filter_upwards [hgeom] with n hn
    rw [hn.2.2.1]
    change (rayQ c (s n) x:ℂ)∈ball (0:ℂ) 1
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact ⟨hn.1,hn.2.1.trans one_pos⟩
  refine ⟨hqU,?_,?_⟩
  · have hh : Tendsto (fun n => (2*(1-s n)*(x-c))/D n) atTop (𝓝 0) := by
      have hh := (((tendsto_const_nhds (x:=(2:ℝ))).mul hδ).mul
        (tendsto_const_nhds (x:=x-c))).div hD hd.ne'
      change Tendsto (fun n => (2*S.delta n*(x-c))/D n) atTop (𝓝 ((2*0*(x-c))/d)) at hh
      simpa [s,ExtremeSequence.delta] using hh
    have hh' : Tendsto (fun n => rayQ c (s n) x) atTop (𝓝 (-1)) := by
      have hsub : Tendsto (fun n => 2*(1-s n)*(x-c)/D n-1) atTop (𝓝 (-1)) := by
        simpa only [zero_sub] using hh.sub (tendsto_const_nhds (x:=(1:ℝ)))
      apply hsub.congr'
      filter_upwards [hgeom] with n hn
      linarith only [hn.2.2.2]
    have hC : Tendsto (fun n => (rayQ c (s n) x:ℂ)) atTop (𝓝 (-1:ℂ)) := by
      simpa only [Function.comp_def,Complex.ofReal_neg,Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hh'
    apply hC.congr'
    filter_upwards [hgeom] with n hn
    exact hn.2.2.1.symm
  · have hxU : (x:ℂ)∈disk := by simpa [disk,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc.trans hcx)] using hx
    have hbulk := (extreme_bulk_profile S H hH).tendsto_at hxU
    have hreal : Tendsto (fun n => (normalizedLog S H n (x:ℂ)).re) atTop
        (𝓝 ((1-x)/(1+x))) := by
      have hh := Complex.continuous_re.continuousAt.tendsto.comp hbulk
      have he : (((1:ℂ)-(x:ℂ))/(1+(x:ℂ))).re=(1-x)/(1+x) := by
        rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_add,← Complex.ofReal_div,Complex.ofReal_re]
      rw [he] at hh
      exact hh
    have hlog : Tendsto (fun n => S.delta n*Real.log ‖S.f n (x:ℂ)‖) atTop
        (𝓝 (Real.pi^2*((1-x)/(1+x)))) := by
      have hh := ((extreme_delta_log_limit S).mul hreal).add
        (hδ.mul (tendsto_const_nhds (x:=Real.log x)))
      simp only [zero_mul,add_zero] at hh
      apply hh.congr'
      filter_upwards [(Filter.tendsto_atTop.mp (extreme_log_diverges S)) 1] with n hn
      have hL : S.L n≠0 := by linarith
      have hlogF : Real.log ‖S.f n (x:ℂ)‖=Real.log x+(H n (x:ℂ)).re := by
        rw [hH.2.1 n _ hxU,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc.trans hcx),
          Real.log_mul (hc.trans hcx).ne' (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)),Complex.norm_exp,Real.log_exp]
      rw [hlogF,normalizedLog_re]
      field_simp [hL] <;> ring
    have htarget := ((tendsto_const_nhds (x:=2*(x-c))).div hD hd.ne').mul hlog
    have hconst : 2*(x-c)/d*(Real.pi^2*((1-x)/(1+x)))=
        Real.pi^2*(2*(x-c)/((1-c)*(1+x))) := by
      dsimp [d]
      field_simp [show 1-c≠0 by linarith,show 1-x≠0 by linarith,show 1+x≠0 by linarith] <;> ring
    rw [hconst] at htarget
    apply htarget.congr'
    filter_upwards [hgeom,hqU,hA,hxs] with n hn hq hA' hxs'
    let q := diameterQ c (s n) (x:ℂ)
    have hden : 0<D n := add_pos (mul_pos (sub_pos.mpr (S.b_mem n)) (sub_pos.mpr hcx))
      (mul_pos (sub_pos.mpr (hcx.trans hxs')) (sub_pos.mpr hx))
    have hdenC : ((1-s n:ℝ):ℂ)*((x:ℂ)-(c:ℂ))+((s n-c:ℝ):ℂ)*(1-(x:ℂ))≠0 := by
      exact_mod_cast hden.ne'
    have hInv := diameterQ_inverse c (s n) hc (hcx.trans hxs') (S.b_mem n) (x:ℂ) hdenC hq
    have hEq := hA' q hq
    change S.f n (diameterA c (s n) q)=goldbergCyclicB (A.ω n q) at hEq
    rw [hInv] at hEq
    have hnorm : 1-‖q‖=2*(1-s n)*(x-c)/D n := by
      dsimp only [q]
      rw [hn.2.2.1,Complex.norm_real,Real.norm_eq_abs,abs_of_neg hn.2.1,sub_neg_eq_add,hn.2.2.2]
    change 2*(x-c)/D n*(S.delta n*Real.log ‖S.f n (x:ℂ)‖)=
      (1-‖q‖)*Real.log ‖goldbergCyclicB (A.ω n q)‖
    rw [← hEq,hnorm]
    dsimp [ExtremeSequence.delta,s]
    ring

end Goldberg1bPortable

#print axioms Goldberg1bPortable.extreme_diameter_lift
#print axioms Goldberg1bPortable.rayQ_geometry
#print axioms Goldberg1bPortable.extreme_ray_data
