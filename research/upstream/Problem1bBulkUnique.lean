import Problem1bSchottky
import Problem1bHarnack

/- Exact uniqueness of the normalized bulk profile. This lemma isolates
   the limiting Schwarz–Pick equality argument from sequential compactness. -/
namespace Goldberg1bBulk
open Complex Set Metric Filter NoWanderingDomains
open scoped Topology

set_option maxHeartbeats 1500000

/-- Scalar pseudohyperbolic estimate, derived from the exact norm identity. -/
theorem pseudo_norm_bound (u v : ℂ) (x : ℝ)
    (hu : ‖u‖≤1) (hv : ‖v‖≤1) (hx : 0≤x) (hx1 : x<1)
    (h : ‖u-v‖≤x*‖1-(starRingEnd ℂ) v*u‖) :
    ‖u‖≤(‖v‖+x)/(1+‖v‖*x) := by
  let a := ‖u‖
  let b := ‖v‖
  let D := ‖1-(starRingEnd ℂ) v*u‖
  let A := ‖u-v‖
  have ha : 0≤a := norm_nonneg _
  have hb : 0≤b := norm_nonneg _
  have hA : 0≤A := norm_nonneg _
  have hD : 0≤D := norm_nonneg _
  have hID : D^2=A^2+(1-a^2)*(1-b^2) := norm_one_sub_conj_mul_sq u v
  have hsq : A^2≤x^2*D^2 := by
    change A≤x*D at h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤x*D+A by positivity)]
  have htri1 : a-b≤A := norm_sub_norm_le u v
  have htri2 : b-a≤A := by simpa [norm_sub_rev] using norm_sub_norm_le v u
  have htri : (a-b)^2≤A^2 := by
    nlinarith only [mul_nonneg (show 0≤A-(a-b) by linarith) (show 0≤A+(a-b) by linarith)]
  have hx2 : 0≤1-x^2 := by nlinarith [mul_nonneg hx (show 0≤1-x by linarith)]
  have hh := mul_le_mul_of_nonneg_left htri hx2
  have hi : (a-b)^2≤x^2*(1-a*b)^2 := by
    have hm := congrArg (fun y : ℝ => x^2*y) hID
    change x^2*D^2=x^2*(A^2+(1-a^2)*(1-b^2)) at hm
    nlinarith only [hh,hsq,hm]
  have hab : 0≤1-a*b := by
    have hmul := mul_le_mul hu hv hb zero_le_one
    linarith
  have hle : a-b≤x*(1-a*b) := by
    by_contra! hbad
    have hp := mul_pos (sub_pos.mpr hbad)
      (show 0<a-b+x*(1-a*b) by linarith [mul_nonneg hx hab])
    nlinarith only [hp,hi]
  apply (le_div_iff₀ (show 0<1+b*x by positivity)).mpr
  nlinarith only [hle]

/-- If a positive-real holomorphic function normalized at zero satisfies
    the sharp upper ray envelope, it is the unique Cayley profile. -/
theorem unique_bulk_profile (H : ℂ → ℂ)
    (hd : DifferentiableOn ℂ H (ball (0:ℂ) 1))
    (h0 : H 0=1) (hp : ∀ z∈ball (0:ℂ) 1, 0≤(H z).re)
    (hRay : ∀ x : ℝ, 0<x → x<1 → (H (x:ℂ)).re≤(1-x)/(2*x)) :
    EqOn H (fun z => (1-z)/(1+z)) (ball (0:ℂ) 1) := by
  let F : ℂ → ℂ := fun z => (1-H z)/(1+H z)
  have hden (z : ℂ) (hz : z∈ball (0:ℂ) 1) : 1+H z≠0 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    linarith [hp z hz]
  have hFd : DifferentiableOn ℂ F (ball (0:ℂ) 1) :=
    (hd.const_sub 1).div (hd.const_add 1) hden
  have hF0 : F 0=0 := by simp [F,h0]
  have hFm : MapsTo F (ball (0:ℂ) 1) (closedBall (0:ℂ) 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    change ‖(1-H z)/(1+H z)‖≤1
    rw [norm_div,div_le_one (norm_pos_iff.mpr (hden z hz))]
    have hs : ‖1-H z‖^2≤‖1+H z‖^2 := by
      simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
        Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im,
        Complex.one_re,Complex.one_im,zero_sub,zero_add]
      nlinarith only [hp z hz]
    nlinarith [norm_nonneg (1-H z),norm_nonneg (1+H z)]
  have hFbound (z : ℂ) (hz : z∈ball (0:ℂ) 1) : ‖F z‖≤‖z‖ :=
    Complex.norm_le_norm_of_mapsTo_ball hFd hFm hF0 (mem_ball_zero_iff.mp hz)
  let G := dslope F 0
  have hGd : DifferentiableOn ℂ G (ball (0:ℂ) 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).mpr hFd
  have hGm (z : ℂ) (hz : z∈ball (0:ℂ) 1) : ‖G z‖≤1 := by
    have hm : MapsTo F (ball (0:ℂ) 1) (closedBall (F 0) 1) := by rwa [hF0]
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hFd hm hz
  have hGmul (z : ℂ) : z*G z=F z := by
    simpa only [G,sub_zero,smul_eq_mul] using sub_smul_dslope_of_zero hF0 z
  let p := ‖G 0‖
  have hp0 : 0≤p := norm_nonneg _
  have hp1 : p≤1 := hGm 0 (mem_ball_self one_pos)
  have hRe_identity (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
      1-‖F z‖^2=(H z).re*‖1+F z‖^2 := by
    have hh : H z=(1-F z)/(1+F z) := by
      unfold F
      have hn := hden z hz
      have hn' : 1+(1-H z)/(1+H z)≠0 := by
        intro he
        have hh := (eq_div_iff hn).mp (show -(1:ℂ)=(1-H z)/(1+H z) by linear_combination -he)
        have hbad : (2:ℂ)=0 := by linear_combination -hh
        exact (by norm_num : (2:ℂ)≠0) hbad
      field_simp [hn,hn'] <;> ring
    have hFne : 1+F z≠0 := by
      intro he
      have hEq : F z= -1 := by linear_combination he
      have hb := hFbound z hz
      rw [hEq,norm_neg,norm_one] at hb
      exact (not_le_of_gt (mem_ball_zero_iff.mp hz)) hb
    have hsq : 0<‖1+F z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hFne)
    rw [hh]
    have hreal : ((1-F z)/(1+F z)).re=(1-‖F z‖^2)/‖1+F z‖^2 := by
      rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
      simp only [Complex.div_re,Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im,
        Complex.one_re,Complex.one_im,zero_sub,zero_add,Complex.normSq_apply]
      ring
    rw [hreal,div_mul_cancel₀ _ hsq.ne']
  have hRayForce (x : ℝ) (hx : 0<x) (hx1 : x<1) (b : ℝ) (hb : 0≤b) (hb1 : b≤1)
      (hFx : ‖F (x:ℂ)‖≤x*(b+x)/(1+b*x)) :
      x^2+2*(1-b)*x≤1 := by
    have hxU : (x:ℂ)∈ball (0:ℂ) 1 := by simpa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] using hx1
    let a := ‖F (x:ℂ)‖
    have ha : 0≤a := norm_nonneg _
    have ha1 : a<1 := (hFbound _ hxU).trans_lt (mem_ball_zero_iff.mp hxU)
    have htri : ‖1+F (x:ℂ)‖≤1+a := by simpa [a] using norm_add_le (1:ℂ) (F (x:ℂ))
    have hsq := pow_le_pow_left₀ (norm_nonneg (1+F (x:ℂ))) htri 2
    have hreal := hRe_identity _ hxU
    have hmul := mul_le_mul_of_nonneg_left hsq (hp _ hxU)
    have hlo : (1-a)/(1+a)≤(H (x:ℂ)).re := by
      apply (div_le_iff₀ (show 0<1+a by positivity)).mpr
      by_contra! hbad
      have hh := mul_lt_mul_of_pos_right hbad (show 0<1+a by positivity)
      change 1-a^2=(H (x:ℂ)).re*‖1+F (x:ℂ)‖^2 at hreal
      nlinarith only [hh,hreal,hmul]
    have hlow : (1-x^2)/(1+2*b*x+x^2)≤(1-a)/(1+a) := by
      have hden : 0<1+b*x := by positivity
      have hden2 : 0<1+2*b*x+x^2 := by positivity
      have h : a*(1+b*x)≤x*(b+x) := (le_div_iff₀ hden).mp hFx
      apply (div_le_div_iff₀ hden2 (show 0<1+a by positivity)).mpr
      nlinarith only [h]
    have hray := hlow.trans (hlo.trans (hRay x hx hx1))
    have hr := (div_le_div_iff₀ (show 0<1+2*b*x+x^2 by positivity) (show 0<2*x by positivity)).mp hray
    by_contra! hbad
    have hh := mul_pos (sub_pos.mpr hbad) (sub_pos.mpr hx1)
    nlinarith only [hh,hr]
  have hpEq : p=1 := by
    by_contra hne
    have hplt : p<1 := lt_of_le_of_ne hp1 hne
    have hGstrict (z : ℂ) (hz : z∈ball (0:ℂ) 1) : ‖G z‖<1 := by
      by_contra! hbad
      have he : ‖dslope F 0 z‖=1/1 := by simpa [G] using le_antisymm (hGm z hz) hbad
      have hm : MapsTo F (ball (0:ℂ) 1) (closedBall (F 0) 1) := by rwa [hF0]
      have hlin := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hFd hm hz he
      have hlocal : F =ᶠ[𝓝 (0:ℂ)] fun w => w*G z := by
        filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with w hw
        simpa [hF0,G,smul_eq_mul] using hlin hw
      have hder := ((hasDerivAt_id (0:ℂ)).mul_const (G z)).congr_of_eventuallyEq hlocal
      have hG0 : G 0=G z := by
        change dslope F 0 0 = G z
        rw [dslope_same,hder.deriv]
        simp
      change ‖G 0‖<1 at hplt
      rw [hG0] at hplt
      exact (not_lt_of_ge hbad) hplt
    let x := (1+p)/2
    have hx : 0<x := by dsimp [x]; linarith
    have hx1 : x<1 := by dsimp [x]; linarith
    have hxU : (x:ℂ)∈ball (0:ℂ) 1 := by simpa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] using hx1
    have hmap : MapsTo G (ball (0:ℂ) 1) (ball (0:ℂ) 1) := fun z hz => mem_ball_zero_iff.mpr (hGstrict z hz)
    have hsp := pseudoDist_schwarzPick hGd hmap hxU (mem_ball_self one_pos)
    simp only [map_zero,zero_mul,mul_zero,sub_zero,norm_one,one_mul,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at hsp
    have hb := pseudo_norm_bound (G (x:ℂ)) (G 0) x (hGm _ hxU) hp1 hx.le hx1 hsp
    have hFx : ‖F (x:ℂ)‖≤x*(p+x)/(1+p*x) := by
      rw [← hGmul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
      simpa only [p,mul_div_assoc] using mul_le_mul_of_nonneg_left hb hx.le
    have h := hRayForce x hx hx1 p hp0 hp1 hFx
    dsimp [x] at h
    nlinarith only [h,mul_pos (sub_pos.mpr hplt) (show 0<1+3*p by positivity)]
  have hm : MapsTo F (ball (0:ℂ) 1) (closedBall (F 0) 1) := by rwa [hF0]
  have he : ‖dslope F 0 0‖=1/1 := by simpa [p,G] using hpEq
  have hlin := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hFd hm (mem_ball_self one_pos) he
  let v := G 0
  have hv : ‖v‖=1 := hpEq
  have hFlinear (z : ℂ) (hz : z∈ball (0:ℂ) 1) : F z=z*v := by
    simpa [hF0,G,v,smul_eq_mul] using hlin hz
  have hvre : v.re≤1 := (le_abs_self _).trans ((Complex.abs_re_le_norm v).trans_eq hv)
  have hvreEq : v.re=1 := by
    by_contra hne
    let b := max v.re 0
    have hb : 0≤b := le_max_right _ _
    have hb1 : b<1 := max_lt (lt_of_le_of_ne hvre hne) zero_lt_one
    let x := (1+b)/2
    have hx : 0<x := by dsimp [x]; linarith
    have hx1 : x<1 := by dsimp [x]; linarith
    have hxU : (x:ℂ)∈ball (0:ℂ) 1 := by simpa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] using hx1
    have hnorm : ‖F (x:ℂ)‖=x := by rw [hFlinear _ hxU,norm_mul,hv,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
    have hnorm2 : ‖1+F (x:ℂ)‖^2=1+2*x*v.re+x^2 := by
      rw [hFlinear _ hxU,← Complex.normSq_eq_norm_sq]
      have hh : v.re^2+v.im^2=1 := by
        have h := Complex.normSq_eq_norm_sq v
        rw [hv,Complex.normSq_apply] at h
        nlinarith
      simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero]
      have hmul := congrArg (fun y : ℝ => x^2*y) hh
      change x^2*(v.re^2+v.im^2)=x^2*1 at hmul
      nlinarith only [hmul]
    have h := hRe_identity _ hxU
    rw [hnorm,hnorm2] at h
    have hden : 0≤1+2*x*v.re+x^2 := by rw [← hnorm2]; positivity
    have hh := mul_le_mul_of_nonneg_right (hRay x hx hx1) hden
    rw [← h] at hh
    have hh' := mul_le_mul_of_nonneg_right hh (show 0≤2*x by positivity)
    have hcancel : (1-x)/(2*x)*(1+2*x*v.re+x^2)*(2*x)=(1-x)*(1+2*x*v.re+x^2) := by
      field_simp [hx.ne'] <;> ring
    rw [hcancel] at hh'
    have hforce : x^2+2*(1-v.re)*x≤1 := by
      by_contra! hbad
      nlinarith only [hh',mul_pos (sub_pos.mpr hbad) (sub_pos.mpr hx1)]
    have hbv : v.re≤b := le_max_left _ _
    have hforce' : x^2+2*(1-b)*x≤1 := by nlinarith only [hforce,mul_nonneg (sub_nonneg.mpr hbv) hx.le]
    dsimp [x] at hforce'
    nlinarith only [hforce',mul_pos (sub_pos.mpr hb1) (show 0<1+3*b by positivity)]
  have hvEq : v=1 := by
    have hh := Complex.normSq_eq_norm_sq v
    rw [Complex.normSq_apply,hv,hvreEq] at hh
    have hi : v.im=0 := by nlinarith only [hh]
    exact Complex.ext (by simpa using hvreEq) (by simpa using hi)
  intro z hz
  have hFz : F z=z := by rw [hFlinear z hz,hvEq,mul_one]
  have hden' : 1+z≠0 := by
    intro he
    have hz' : z= -1 := by linear_combination he
    have hn := mem_ball_zero_iff.mp hz
    rw [hz',norm_neg,norm_one] at hn
    linarith
  have he := (div_eq_iff (hden z hz)).mp (show (1-H z)/(1+H z)=z from hFz)
  apply (eq_div_iff hden').mpr
  linear_combination -he

end Goldberg1bBulk

#print axioms Goldberg1bBulk.pseudo_norm_bound
#print axioms Goldberg1bBulk.unique_bulk_profile
