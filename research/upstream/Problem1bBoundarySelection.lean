import Problem1bActualRays
import Problem1bCriticalScale

namespace Goldberg1bBoundary
open Filter Set Metric Complex NoWanderingDomains
open scoped Topology
set_option maxHeartbeats 1500000

/-- Turn modulus saturation and pole selection into actual phase
    convergence of the derivative at the center. -/
theorem center_phase_limit (A : CenteredMaps) (q : ℕ → ℂ) (l : ℝ)
    (h : RayData A q l) (hl : Real.pi^2/4<l)
    (hp : Tendsto (fun n => ‖deriv (A.ω n) 0‖) atTop (𝓝 1)) :
    Tendsto (fun n => deriv (A.ω n) 0) atTop (𝓝 1) := by
  let G (n : ℕ) := dslope (A.ω n) 0
  have hp' : Tendsto (fun n => ‖G n 0‖) atTop (𝓝 1) := by simpa [G,dslope_same] using hp
  have hpol := ray_pole_limit A q l h hl
  have hGq : Tendsto (fun n => G n (q n)) atTop (𝓝 1) := by
    have hh := hpol.div h.2.1 (by norm_num : (-1:ℂ)≠0)
    norm_num at hh
    apply hh.congr'
    filter_upwards [h.2.1.eventually_ne (by norm_num : (-1:ℂ)≠0)] with n hn
    have hfac := A.factor_mul n (q n)
    change q n*G n (q n)=A.ω n (q n) at hfac
    apply (div_eq_iff hn).mpr
    rw [mul_comm]
    exact hfac.symm
  have hlp : 0 < l := (by positivity : 0<Real.pi^2/4).trans hl
  let D := Real.pi^2/l+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hDl : Real.pi^2<D*l := by dsimp [D]; field_simp [hlp.ne']; linarith
  have hdef := ray_deficit_bound A q l D h hD hDl
  have hdist : Tendsto (fun n => G n (q n)-G n 0) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    have hR : Tendsto (fun n => 2*D*(1-‖G n 0‖^2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=2*D)).mul
        ((tendsto_const_nhds (x:=(1:ℝ))).sub (hp'.pow 2))
    filter_upwards [h.1,hdef,(tendsto_order.mp hR).2 (e^2) (sq_pos_of_pos he)] with n hn hdn hsmall
    have ht := mem_ball_zero_iff.mp hn
    have hGn := A.factor_bound n (q n) hn
    have hG0 := A.factor_bound n 0 (mem_ball_self one_pos)
    have hfac := A.factor_mul n (q n)
    have hnorm := congrArg norm hfac
    rw [norm_mul] at hnorm
    have hdef' : 1-‖G n (q n)‖≤D*(1-‖q n‖) := by
      have hh := factor_deficit_le ‖q n‖ ‖G n (q n)‖ ht.le (norm_nonneg _)
      change ‖q n‖*‖G n (q n)‖=‖A.ω n (q n)‖ at hnorm
      rw [hnorm] at hh
      exact hh.trans hdn
    have hsp := factor_schwarz_pick (A.ω n) (A.hol n) (A.maps n) (A.zero n) (q n) hn
    have hh := moving_schwarz_control (G n (q n)) (G n 0) ‖q n‖ D
      (norm_nonneg _) ht hD.le hGn hG0 hsp hdef'
    rw [dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hh.trans_lt hsmall)
  have hh := hGq.sub hdist
  simp only [sub_zero] at hh
  apply hh.congr'
  filter_upwards with n
  change G n (q n)-(G n (q n)-G n 0)=deriv (A.ω n) 0
  rw [show G n 0=deriv (A.ω n) 0 from dslope_same _ _]
  ring

/-- From the selected central derivative, local uniform convergence
    of the whole sequence follows by quantitative Schwarz–Pick. -/
theorem maps_identity_limit (A : CenteredMaps)
    (h : Tendsto (fun n => deriv (A.ω n) 0) atTop (𝓝 1)) :
    TendstoLocallyUniformlyOn A.ω id atTop diskU := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen diskU from isOpen_ball)]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with hE|hN
  · simp [hE,tendstoUniformlyOn_iff_tendstoUniformlyOnFilter]
  obtain ⟨z₀,hz₀,hmax⟩ := hK.exists_isMaxOn hN continuous_norm.continuousOn
  let r := ‖z₀‖
  have hr : 0≤r := norm_nonneg _
  have hr1 : r<1 := mem_ball_zero_iff.mp (hKU hz₀)
  let C := 1/(1-r)
  have hC : 0<C := div_pos one_pos (sub_pos.mpr hr1)
  have hG0 : Tendsto (fun n => dslope (A.ω n) 0 0) atTop (𝓝 1) := by simpa only [dslope_same] using h
  have hR : Tendsto (fun n => 2*C*(1-‖dslope (A.ω n) 0 0‖^2)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => ‖dslope (A.ω n) 0 0‖) atTop (𝓝 1) := by simpa using hG0.norm
    simpa using (tendsto_const_nhds (x:=2*C)).mul
      ((tendsto_const_nhds (x:=(1:ℝ))).sub (hh.pow 2))
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  have hcent := Metric.tendsto_nhds.mp hG0 (e/2) (half_pos he)
  filter_upwards [hcent,(tendsto_order.mp hR).2 ((e/2)^2) (sq_pos_of_pos (half_pos he))] with n hn hsmall z hz
  let u := dslope (A.ω n) 0 z
  let v := dslope (A.ω n) 0 0
  have hzU := hKU hz
  have hzn : ‖z‖<1 := mem_ball_zero_iff.mp hzU
  have hzr : ‖z‖≤r := hmax hz
  have hv := A.factor_bound n 0 (mem_ball_self one_pos)
  have hu := A.factor_bound n z hzU
  have hdef : 1-‖u‖≤C*(1-‖z‖) := by
    have hh : 1≤C*(1-‖z‖) := by
      dsimp [C]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
      linarith only [hzr]
    linarith [norm_nonneg u]
  have hsp := factor_schwarz_pick (A.ω n) (A.hol n) (A.maps n) (A.zero n) z hzU
  have hcontrol := moving_schwarz_control u v ‖z‖ C (norm_nonneg _) hzn hC.le hu hv hsp hdef
  have huv : ‖u-v‖<e/2 := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hcontrol.trans_lt hsmall)
  have hv1 : ‖v-1‖<e/2 := by simpa [dist_eq_norm,v] using hn
  have hu1 : ‖u-1‖<e := by
    have hh := norm_add_le (u-v) (v-1)
    rw [show u-v+(v-1)=u-1 by ring] at hh
    linarith
  have hfac := A.factor_mul n z
  change z*u=A.ω n z at hfac
  rw [dist_eq_norm,id_eq,← hfac,show z-z*u=z*(1-u) by ring,norm_mul]
  have hh := mul_le_mul_of_nonneg_right hzn.le (norm_nonneg (1-u))
  rw [one_mul] at hh
  exact hh.trans_lt (by simpa [norm_sub_rev] using hu1)

end Goldberg1bBoundary

namespace Goldberg1bPortable
open Filter Set Metric Complex NoWanderingDomains Goldberg1bBoundary
open scoped Topology

/-- Actual subordination maps converge to the identity. -/
theorem extreme_diameter_identity (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (A : CenteredMaps) (hA : DiameterLift S c A) :
    TendstoLocallyUniformlyOn A.ω id atTop diskU := by
  let k (x : ℝ) := Real.pi^2*(2*(x-c)/((1-c)*(1+x)))
  have hlim : Tendsto k (𝓝 1) (𝓝 (Real.pi^2)) := by
    have hh : ContinuousAt k 1 := by
      unfold k
      fun_prop (disch := positivity)
    have he : k 1=Real.pi^2 := by
      unfold k
      field_simp [show 1-c≠0 by linarith] <;> ring
    rw [← he]
    exact hh.tendsto
  have hrays : ∀ e : ℝ, 0 < e → ∃ q l, Real.pi^2-e < l ∧ RayData A q l := by
    intro e he
    have hh := (tendsto_order.mp hlim).1 (Real.pi^2-e) (by linarith)
    obtain ⟨d,hd,hdb⟩ := Metric.eventually_nhds_iff.mp hh
    let x := 1-min (d/2) ((1-c)/2)
    have hxc : c<x := by
      dsimp [x]
      linarith [min_le_right (d/2) ((1-c)/2)]
    have hx : x<1 := by dsimp [x]; linarith [lt_min (half_pos hd) (half_pos (sub_pos.mpr hc1))]
    have hdist : dist x 1<d := by
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx)]
      dsimp [x]
      linarith [min_le_left (d/2) ((1-c)/2)]
    exact ⟨_,k x,hdb hdist,extreme_ray_data S H hH c x hc hxc hx A hA⟩
  have hp := ray_derivative_saturation A hrays
  obtain ⟨q,l,hl,hq⟩ := hrays (Real.pi^2/2) (by positivity)
  have hl' : Real.pi^2/4<l := by linarith [sq_pos_of_pos Real.pi_pos]
  exact maps_identity_limit A (center_phase_limit A q l hq hl' hp)

end Goldberg1bPortable

#print axioms Goldberg1bBoundary.center_phase_limit
#print axioms Goldberg1bBoundary.maps_identity_limit
#print axioms Goldberg1bPortable.extreme_diameter_identity
