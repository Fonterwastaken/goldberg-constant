import Problem1bSubordination
import Problem1bGlobalGrowth

/- Upper estimate on the actual diameter disk, with all coordinate changes
   explicit. This is the geometric part of the global sharp upper bound. -/
namespace NoWanderingDomains
open Complex Metric Set

noncomputable def realDiskAut (t : ℝ) (z : ℂ) : ℂ := (z+(t:ℂ))/(1+(t:ℂ)*z)

theorem realDiskAut_den (t : ℝ) (ht : |t| < 1) {z : ℂ} (hz : z∈ball (0:ℂ) 1) :
    1+(t:ℂ)*z ≠ 0 := by
  intro h
  have hh : (t:ℂ)*z = -1 := by linear_combination h
  have hn := congrArg norm hh
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg,norm_one] at hn
  have hlt : |t| * ‖z‖ < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg t) ht (mem_ball_zero_iff.mp hz).le
  linarith

theorem realDiskAut_maps (t : ℝ) (ht : |t| < 1) :
    MapsTo (realDiskAut t) (ball (0:ℂ) 1) (ball (0:ℂ) 1) := by
  intro z hz
  have hden := realDiskAut_den t ht hz
  have htl := (abs_lt.mp ht).1
  have htu := (abs_lt.mp ht).2
  have ht2 : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr htu) (show 0 < 1+t by linarith)]
  have hz2 : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z,mem_ball_zero_iff.mp hz]
  have h := norm_one_sub_conj_mul_sq z (-(t:ℂ))
  have hc : (starRingEnd ℂ) (-(t:ℂ)) = -(t:ℂ) := by simp
  rw [hc,neg_mul,sub_neg_eq_add,sub_neg_eq_add,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  rw [mem_ball_zero_iff,realDiskAut,norm_div,div_lt_one (norm_pos_iff.mpr hden)]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  nlinarith [mul_pos hz2 ht2]

theorem realDiskAut_holomorphic (t : ℝ) (ht : |t| < 1) :
    DifferentiableOn ℂ (realDiskAut t) (ball (0:ℂ) 1) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold realDiskAut
  exact ((differentiable_id.differentiableAt).add_const _).div
    ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
    (realDiskAut_den t ht hz)

theorem realDiskAut_center (t : ℝ) : realDiskAut t 0 = (t:ℂ) := by simp [realDiskAut]

theorem realDiskAut_preimage_center (t : ℝ) (ht : |t| < 1) {z : ℂ}
    (hz : z∈ball (0:ℂ) 1) (he : realDiskAut t z = (t:ℂ)) : z = 0 := by
  have hh := (div_eq_iff (realDiskAut_den t ht hz)).mp he
  have hprod : z*(1-(t:ℂ)^2)=0 := by linear_combination hh
  have hne : 1-(t:ℂ)^2 ≠ 0 := by
    intro heq
    have ht2 : t^2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr (abs_lt.mp ht).2) (show 0 < 1+t by linarith [(abs_lt.mp ht).1])]
    have heq' : ((1-t^2:ℝ):ℂ) = 0 := by exact_mod_cast heq
    have hr : 1-t^2 = 0 := by exact_mod_cast heq'
    linarith
  exact (mul_eq_zero.mp hprod).resolve_right hne

/-- Sharp global bound on an individual normalized disk map with its
    only 1-point at the center. -/
theorem goldberg_centered_log_bound (C : ℝ)
    (hC : ∀ q : ℂ, ‖q‖ <  1 → Real.log ‖goldbergCyclicB q‖ ≤ Real.pi^2/(1-‖q‖)+C)
    (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (ball (0:ℂ) 1))
    (h0 : f 0=1) (hn : ∀ z∈ball (0:ℂ) 1, f z≠0)
    (h1 : ∀ z∈ball (0:ℂ) 1, f z=1 → z=0)
    (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
    Real.log ‖f z‖ ≤ Real.pi^2/(1-‖z‖)+C := by
  obtain ⟨ω,hω,hωm,hω0,hωeq⟩ := goldberg_centered_subordination f hd h0 hn h1
  have hq : ‖ω z‖ <  1 := mem_ball_zero_iff.mp (hωm hz)
  have hz1 : ‖z‖ <  1 := mem_ball_zero_iff.mp hz
  have hmap : MapsTo ω (ball (0:ℂ) 1) (ball (ω 0) 1) := by simpa [hω0] using hωm
  have hnorm := Complex.dist_le_div_mul_dist_of_mapsTo_ball hω (fun w hw => ball_subset_closedBall (hmap hw)) hz
  simp [hω0,dist_zero_right] at hnorm
  rw [← hωeq z hz]
  have hh := hC (ω z) hq
  have hle : Real.pi^2/(1-‖ω z‖) ≤ Real.pi^2/(1-‖z‖) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hz1) (by linarith)
  linarith

/-- Diameter-disk estimate, evaluated at any fixed real x between c and
    the outer point radius s. No asymptotic or normal family hypothesis. -/
set_option maxHeartbeats 2000000 in
theorem goldberg_diameter_log_bound (C c x s : ℝ)
    (hC : ∀ q : ℂ, ‖q‖ <  1 → Real.log ‖goldbergCyclicB q‖ ≤ Real.pi^2/(1-‖q‖)+C)
    (hc : 0 < c) (hcx : c < x) (hxs : x < s) (hs : s< 1)
    (u : ℂ) (hu : ‖u‖=1) (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (ball (0:ℂ) 1))
    (hn : ∀ z∈ball (0:ℂ) 1, f z=0 → z=0)
    (h1 : f (u*(s:ℂ))=1)
    (hex : ∀ z∈ball (0:ℂ) 1, c < ‖z‖ → f z=1 → z=u*(s:ℂ)) :
    (1-s)*Real.log ‖f (u*(x:ℂ))‖ ≤
      Real.pi^2*((s-c)*(1-x)/(x-c)+(1-s))/2+(1-s)*C := by
  let m := (1+c)/2
  let k := (1-c)/2
  have hk : 0 < k := by dsimp [k]; linarith
  have hm : 0 < m := by dsimp [m]; linarith
  have hmk1 : m+k=1 := by dsimp [m,k]; ring
  have hmkc : m-k=c := by dsimp [m,k]; ring
  let t := (s-m)/k
  let v := (x-m)/k
  have htlo : -1 < t := (lt_div_iff₀ hk).mpr (by linarith)
  have htup : t< 1 := (div_lt_one hk).mpr (by linarith)
  have hvlo : -1 < v := (lt_div_iff₀ hk).mpr (by linarith)
  have hvup : v< 1 := (div_lt_one hk).mpr (by linarith)
  have hvt : v < t := (div_lt_div_iff_of_pos_right hk).mpr (by linarith)
  have ht : |t| <  1 := abs_lt.mpr ⟨htlo,htup⟩
  have hv : |v| <  1 := abs_lt.mpr ⟨hvlo,hvup⟩
  have hkv : k*v=x-m := by dsimp [v]; field_simp [hk.ne']
  have hkt : k*t=s-m := by dsimp [t]; field_simp [hk.ne']
  have hden : 0 < 1-t*v := by
    have hh : |t| * |v| <  1 := mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg t) ht hv.le
    rw [← abs_mul] at hh
    linarith [le_abs_self (t*v)]
  let w := (v-t)/(1-t*v)
  have hwneg : w < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hvt) hden
  have hwlo : -1 < w := by
    apply (lt_div_iff₀ hden).mpr
    nlinarith [mul_pos (show 0 < 1-t by linarith) (show 0 < 1+v by linarith)]
  have hwU : (w:ℂ)∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact ⟨hwlo,hwneg.trans one_pos⟩
  let A : ℂ → ℂ := fun z => u*((m:ℂ)+(k:ℂ)*realDiskAut t z)
  have hu0 : u≠0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hAmap (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
      A z∈ball (0:ℂ) 1 ∧ c < ‖A z‖ := by
    have hq := mem_ball_zero_iff.mp (realDiskAut_maps t ht hz)
    have hupper := norm_add_le (m:ℂ) ((k:ℂ)*realDiskAut t z)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk] at hupper
    have hlower := norm_sub_norm_le (m:ℂ) (-((k:ℂ)*realDiskAut t z))
    simp only [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,
      abs_of_pos hm,sub_neg_eq_add] at hlower
    have hn : ‖A z‖=‖(m:ℂ)+(k:ℂ)*realDiskAut t z‖ := by
      dsimp [A]; rw [norm_mul,hu,one_mul]
    rw [mem_ball_zero_iff,hn]
    constructor <;> nlinarith [mul_pos hk (sub_pos.mpr hq)]
  have hAd : DifferentiableOn ℂ A (ball (0:ℂ) 1) :=
    (((realDiskAut_holomorphic t ht).const_mul (k:ℂ)).const_add (m:ℂ)).const_mul u
  have hA0 : A 0=u*(s:ℂ) := by
    dsimp [A]; rw [realDiskAut_center,← Complex.ofReal_mul,← Complex.ofReal_add]
    rw [show m+k*t=s by linarith]
  have hApre (z : ℂ) (hz : z∈ball (0:ℂ) 1) (he : A z=u*(s:ℂ)) : z=0 := by
    apply realDiskAut_preimage_center t ht hz
    have hh : (m:ℂ)+(k:ℂ)*realDiskAut t z=(s:ℂ) :=
      mul_left_cancel₀ hu0 he
    have hkC : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
    have hktC : (k:ℂ)*(t:ℂ)=(s:ℂ)-(m:ℂ) := by exact_mod_cast hkt
    apply mul_left_cancel₀ hkC
    linear_combination hh-hktC
  have hAw : A (w:ℂ)=u*(x:ℂ) := by
    have hdw : 1+t*w≠0 := by
      intro he
      have hh := realDiskAut_den t ht hwU
      apply hh
      exact_mod_cast he
    have hcoord : (w+t)/(1+t*w)=v := by
      apply (div_eq_iff hdw).mpr
      dsimp [w]
      have hden' : 1-v*t ≠ 0 := by simpa [mul_comm] using hden.ne'
      field_simp [hden.ne',hden'] <;> ring
    have hcoordC : realDiskAut t (w:ℂ)=(v:ℂ) := by
      unfold realDiskAut
      exact_mod_cast hcoord
    dsimp [A]
    rw [hcoordC,← Complex.ofReal_mul,← Complex.ofReal_add]
    rw [show m+k*v=x by linarith]
  let F : ℂ → ℂ := f ∘ A
  have hFd : DifferentiableOn ℂ F (ball (0:ℂ) 1) := hd.comp hAd (fun z hz => (hAmap z hz).1)
  have hF0 : F 0=1 := by dsimp [F]; rw [hA0,h1]
  have hFn (z : ℂ) (hz : z∈ball (0:ℂ) 1) : F z≠0 := by
    intro he
    have hzero := hn _ (hAmap z hz).1 he
    have h := (hAmap z hz).2
    rw [hzero,norm_zero] at h
    linarith
  have hF1 (z : ℂ) (hz : z∈ball (0:ℂ) 1) (he : F z=1) : z=0 :=
    hApre z hz (hex _ (hAmap z hz).1 (hAmap z hz).2 he)
  have hb := goldberg_centered_log_bound C hC F hFd hF0 hFn hF1 (w:ℂ) hwU
  change Real.log ‖f (A (w:ℂ))‖ ≤ _ at hb
  rw [hAw,Complex.norm_real,Real.norm_eq_abs,abs_of_neg hwneg] at hb
  have hδ : 0 < 1-s := sub_pos.mpr hs
  have hwp : 0 < 1+w := by linarith
  have hfactor : (1-s)/(1+w)=((s-c)*(1-x)/(x-c)+(1-s))/2 := by
    have hxc : x-c≠0 := sub_ne_zero.mpr hcx.ne'
    have htm : 1-t≠0 := sub_ne_zero.mpr htup.ne'
    have hvp : 1+v≠0 := by linarith
    have hδeq : 1-s=k*(1-t) := by linarith only [hkt,hmk1]
    have hxcEq : x-c=k*(1+v) := by linarith only [hkv,hmkc]
    have hscEq : s-c=k*(1+t) := by linarith only [hkt,hmkc]
    have h1xEq : 1-x=k*(1-v) := by linarith only [hkv,hmk1]
    have hweq : 1+w=(1-t)*(1+v)/(1-t*v) := by
      dsimp [w]
      have hden' : 1-v*t ≠ 0 := by simpa [mul_comm] using hden.ne'
      field_simp [hden.ne',hden'] <;> ring
    rw [hδeq,hxcEq,hscEq,h1xEq,hweq]
    have hden' : 1-v*t ≠ 0 := by simpa [mul_comm] using hden.ne'
    have htm' : 1-t ≠ 0 := by linarith
    field_simp [hden.ne',hden',hk.ne',htm',hvp] <;> ring
  have hmul := mul_le_mul_of_nonneg_left hb hδ.le
  have heq : (1-s)*(Real.pi^2/(1- -w)+C)=
      Real.pi^2*((s-c)*(1-x)/(x-c)+(1-s))/2+(1-s)*C := by
    rw [show (1:ℝ)- -w=1+w by ring]
    calc
      (1-s)*(Real.pi^2/(1+w)+C) = Real.pi^2*((1-s)/(1+w))+(1-s)*C := by ring
      _ = _ := by rw [hfactor]; ring
  rwa [heq] at hmul

end NoWanderingDomains

#print axioms NoWanderingDomains.realDiskAut_maps
#print axioms NoWanderingDomains.realDiskAut_preimage_center
#print axioms NoWanderingDomains.goldberg_centered_log_bound
#print axioms NoWanderingDomains.goldberg_diameter_log_bound
