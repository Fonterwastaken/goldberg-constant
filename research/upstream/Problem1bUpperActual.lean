import Problem1bActualClass
import Problem1bDiameterBound
import Problem1bHarnack

/- The sharp upper half of the extremal problem, on the same portable
   counted class and actual supremum, with an explicit finite cutoff. -/
set_option maxHeartbeats 3000000

namespace Goldberg1bPortable
open Filter Set Metric Complex NoWanderingDomains
open scoped Topology

theorem disk_eq_ball : disk = ball (0:ℂ) 1 := by
  ext z
  simp [disk,mem_ball,dist_zero_right]

/-- Harnack bound on the actual derivative from smallness of the
    reciprocal factor. -/
theorem derivative_harnack_from_smallness (f : ℂ → ℂ) (hf : Admissible f)
    (R x : ℝ) (hx : 0 < x) (hxR : x < R) (hR : R < 1)
    (u : ℂ) (hu : ‖u‖=1)
    (hsmall : ∀ z∈closedBall (0:ℂ) R, ‖reciprocalFactor f z‖ ≤ 1/2) :
    Real.log ‖deriv f 0‖ ≤ (R+x)/(R-x) *
      (Real.log ‖f (u*(x:ℂ))‖-Real.log x) := by
  obtain ⟨hd,hn,hEq,h0⟩ := simple_zero_factorization f hf
  have hd' : DifferentiableOn ℂ (factor f) (ball (0:ℂ) 1) := by rwa [← disk_eq_ball]
  obtain ⟨H,hH,hHe⟩ := exists_log_of_ball_of_ne_zero hd'
    (fun z hz => hn z (by rwa [disk_eq_ball]))
  let G : ℂ → ℂ := fun z => H z-((H 0).im:ℂ)*Complex.I
  let L := Real.log ‖deriv f 0‖
  have hRp : 0 < R := hx.trans hxR
  have hRe (z : ℂ) (hz : z∈disk) : (H z).re = Real.log ‖factor f z‖ := by
    rw [← hHe z (by rwa [← disk_eq_ball]),Complex.norm_exp,Real.log_exp]
  have h0U : (0:ℂ)∈disk := by simp [disk]
  have hL : (H 0).re=L := by rw [hRe 0 h0U,h0]
  have hG0 : G 0=(L:ℂ) := by
    apply Complex.ext
    · simp [G,Complex.sub_re,Complex.mul_re,hL]
    · simp [G,Complex.sub_im,Complex.mul_im]
  have hGRe (z : ℂ) : (G z).re=(H z).re := by simp [G,Complex.sub_re,Complex.mul_re]
  have hp (z : ℂ) (hz : z∈ball (0:ℂ) R) : 0 < (G z).re := by
    have hzU : z∈disk := by rw [disk_eq_ball]; exact ball_subset_ball hR.le hz
    have hs := hsmall z (ball_subset_closedBall hz)
    change ‖(factor f z)⁻¹‖ ≤ 1/2 at hs
    rw [norm_inv,← one_div] at hs
    have hp := norm_pos_iff.mpr (hn z hzU)
    have h2 := (div_le_iff₀ hp).mp hs
    rw [hGRe,hRe z hzU]
    exact Real.log_pos (by linarith)
  have hLp : 0 < L := by
    have hh := hp 0 (mem_ball_self hRp)
    rwa [hG0,Complex.ofReal_re] at hh
  have hGd : DifferentiableOn ℂ G (ball (0:ℂ) R) :=
    (hH.mono (ball_subset_ball hR.le)).sub_const _
  have hxnorm : ‖u*(x:ℂ)‖=x := by
    rw [norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  have hxin : u*(x:ℂ)∈ball (0:ℂ) R := by rw [mem_ball_zero_iff,hxnorm]; exact hxR
  have hxinU : u*(x:ℂ)∈disk := by rw [disk_eq_ball]; exact ball_subset_ball hR.le hxin
  have hh := Goldberg1bHarnack.harnack_lower G R L hRp hLp hGd hG0 hp (u*(x:ℂ)) hxin
  have hlog : Real.log ‖f (u*(x:ℂ))‖ = Real.log x+(H (u*(x:ℂ))).re := by
    rw [hEq _ hxinU,norm_mul,hxnorm,Real.log_mul hx.ne' (norm_ne_zero_iff.mpr (hn _ hxinU)),
      ← hRe _ hxinU]
  rw [hxnorm,hGRe] at hh
  have he : Real.log ‖f (u*(x:ℂ))‖-Real.log x = (H (u*(x:ℂ))).re := by linarith
  rw [he]
  exact hh

/-- Sharp upper estimate for every admissible function whose outer point
    is at most r, for all r sufficiently near one. -/
theorem upper_actual (e : ℝ) (he : 0 < e) :
    ∃ R₀ : ℝ, R₀ < 1 ∧ ∀ r : ℝ, R₀ < r → r < 1 →
      ∀ f : ℂ → ℂ, RadiusClass r f →
        (1-r)*Real.log ‖deriv f 0‖ ≤ Real.pi^2+e := by
  obtain ⟨C,hC,hCb⟩ := goldberg_global_q_bound
  let K := Real.pi^2
  have hK : 0 < K := by dsimp [K]; positivity
  let t := min (1/8:ℝ) (e/(20*K))
  have ht : 0 < t := lt_min (by norm_num) (div_pos he (by positivity))
  have ht8 : t ≤ 1/8 := min_le_left _ _
  have htE : t ≤ e/(20*K) := min_le_right _ _
  let c : ℝ := 1/2
  let x := 1-t
  let R := 1-t^2
  have hc : 0 < c := by norm_num [c]
  have hcx : c < x := by dsimp [c,x]; linarith
  have hx : 0 < x := hc.trans hcx
  have hx1 : x < 1 := by dsimp [x]; linarith
  have hxR : x < R := by dsimp [x,R]; nlinarith [mul_pos ht (show 0 < 1-t by linarith)]
  have hR : R < 1 := by dsimp [R]; nlinarith [sq_pos_of_pos ht]
  let A := (R+x)/(R-x)
  have hA : 0 < A := div_pos (by linarith) (sub_pos.mpr hxR)
  let P := K*(1-c)*(1-x)/(2*(x-c))
  have hAP : A*P ≤ K+e/2 := by
    have hAt : A=(2+t)/t := by
      dsimp [A,R,x]
      have hden : 1-t^2-(1-t)≠0 := by nlinarith [mul_pos ht (show 0 < 1-t by linarith)]
      field_simp [hden,ht.ne'] <;> ring
    have hPt : P=K*t/(2-4*t) := by
      dsimp only [P,c,x]
      have hden : 2-4*t≠0 := by linarith
      have hden' : 2*(1-t-1/2)≠0 := by linarith
      apply (div_eq_div_iff hden' hden).mpr
      ring
    rw [hAt,hPt]
    have hden : 0 < 2-4*t := by linarith
    have heq : (2+t)/t*(K*t/(2-4*t)) = K+5*K*t/(2-4*t) := by
      calc
        (2+t)/t*(K*t/(2-4*t)) = K*(2+t)/(2-4*t) := by field_simp [ht.ne'] <;> ring
        _ = K+5*K*t/(2-4*t) := by
          apply (div_eq_iff hden.ne').mpr
          rw [add_mul,div_mul_cancel₀ _ hden.ne']
          ring
    rw [heq]
    have hkt := (le_div_iff₀ (show 0 < 20*K by positivity)).mp htE
    have hle : 5*K*t/(2-4*t) ≤ e/2 := by
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg he.le (show 0 ≤ 1/8-t by linarith)]
    linarith
  let E := K/2+C-Real.log x
  have hE : 0 < E := by
    dsimp [E]
    linarith [Real.log_nonpos hx.le hx1.le]
  let d := min ((1-x)/2) (e/(2*A*E))
  have hd : 0 < d := lt_min (half_pos (sub_pos.mpr hx1)) (div_pos he (by positivity))
  have hdx : d ≤ (1-x)/2 := min_le_left _ _
  have hdE : d ≤ e/(2*A*E) := min_le_right _ _
  let s₀ := 1-d
  have hxs₀ : x < s₀ := by dsimp [s₀]; linarith
  have hs₀ : 0 < s₀ := hx.trans hxs₀
  have hs₀1 : s₀ < 1 := by dsimp [s₀]; linarith
  obtain ⟨D₁,hD₁,hescape₁⟩ := admissible_global_escape c hc (by norm_num [c])
  obtain ⟨D₂,hD₂,hescape₂⟩ := admissible_global_escape s₀ hs₀ hs₀1
  obtain ⟨D₃,hD₃,hsmall⟩ := admissible_global_smallness R (1/2) (hx.trans hxR) hR (by norm_num)
  let D := max 2 (max D₁ (max D₂ D₃))
  have hD2 : 2 ≤ D := le_max_left _ _
  have hDpos : 0 < D := by linarith
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hD₁D : D₁ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD₂D : D₂ ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hD₃D : D₃ ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let d₀ := min (1/2:ℝ) (e/(Real.log D+1))
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (div_pos he (by linarith))
  refine ⟨1-d₀,by linarith,?_⟩
  intro r hr hr1 f hf
  have hδr : 0 < 1-r := sub_pos.mpr hr1
  by_cases hlarge : D < ‖deriv f 0‖
  · obtain ⟨a,b,ha,hbc,hbU,ha1,hb1,_,_,hex⟩ := hescape₁ f hf.1 (hD₁D.trans_lt hlarge)
    obtain ⟨a',b',ha',hb',hb'U,ha'1,hb'1,_,_,_⟩ := hescape₂ f hf.1 (hD₂D.trans_lt hlarge)
    have hb'eq : b'=b := by
      rcases (hex b' hb'U).mp hb'1 with h | h
      · rw [h] at hb'
        linarith
      · exact h
    let s := ‖b‖
    have hsx : x < s := by rw [hb'eq] at hb'; exact hxs₀.trans hb'
    have hsb : s₀ < s := by rwa [hb'eq] at hb'
    have hs1 : s < 1 := hbU
    have hsp : 0 < s := hx.trans hsx
    have hsδ : 0 < 1-s := sub_pos.mpr hs1
    have hsδd : 1-s ≤ d := by dsimp [s₀] at hsb; linarith
    let u := b/(s:ℂ)
    have hsC : (s:ℂ)≠0 := by exact_mod_cast hsp.ne'
    have hu : ‖u‖=1 := by
      dsimp [u]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsp]
      exact div_self hsp.ne'
    have hub : u*(s:ℂ)=b := by dsimp [u]; field_simp [hsC]
    have hF : DifferentiableOn ℂ f (ball (0:ℂ) 1) := by rw [← disk_eq_ball]; exact hf.1.1
    have hf0 : ∀ z∈ball (0:ℂ) 1, f z=0 → z=0 := by rw [← disk_eq_ball]; exact hf.1.2.2.2.2.1
    have h1 : f (u*(s:ℂ))=1 := by rw [hub,hb1]
    have houter : ∀ z∈ball (0:ℂ) 1, c < ‖z‖ → f z=1 → z=u*(s:ℂ) := by
      intro z hz hcz hz1
      rw [hub]
      rcases (hex z (by rwa [disk_eq_ball])).mp hz1 with h | h
      · rw [h] at hcz; linarith
      · exact h
    have hdiam := goldberg_diameter_log_bound C c x s hCb hc hcx hsx hs1 u hu f hF hf0 h1 houter
    have hh := derivative_harnack_from_smallness f hf.1 R x hx hxR hR u hu
      (hsmall f hf.1 (hD₃D.trans_lt hlarge))
    change Real.log ‖deriv f 0‖ ≤ A*(Real.log ‖f (u*(x:ℂ))‖-Real.log x) at hh
    have hdiam' : (1-s)*Real.log ‖f (u*(x:ℂ))‖ ≤ P+(1-s)*(K/2+C) := by
      have h1x : 0 ≤ 1-x := hx1.le |> sub_nonneg.mpr
      have hxc : 0 < x-c := sub_pos.mpr hcx
      have hsc : (s-c)*(1-x)/(x-c) ≤ (1-c)*(1-x)/(x-c) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h1x) hxc.le
      change (1-s)*Real.log ‖f (u*(x:ℂ))‖ ≤ K*((s-c)*(1-x)/(x-c)+(1-s))/2+(1-s)*C at hdiam
      have hh := mul_le_mul_of_nonneg_left hsc (show 0≤K/2 by positivity)
      have hP : P = K/2*((1-c)*(1-x)/(x-c)) := by
        dsimp only [P]
        field_simp [hxc.ne'] <;> ring
      calc
        _ ≤ K*((s-c)*(1-x)/(x-c)+(1-s))/2+(1-s)*C := hdiam
        _ = K/2*((s-c)*(1-x)/(x-c))+(1-s)*(K/2+C) := by ring
        _ ≤ K/2*((1-c)*(1-x)/(x-c))+(1-s)*(K/2+C) := by simpa only [add_comm] using add_le_add_right hh ((1-s)*(K/2+C))
        _ = P+(1-s)*(K/2+C) := by rw [hP]
    have hscaled := mul_le_mul_of_nonneg_left hh hsδ.le
    have hlog := Real.log_nonneg (by linarith : 1 ≤ ‖deriv f 0‖)
    have hsr : s ≤ r := hf.2 b hbU hb1
    have hscale : (1-r)*Real.log ‖deriv f 0‖ ≤ (1-s)*Real.log ‖deriv f 0‖ :=
      mul_le_mul_of_nonneg_right (by linarith) hlog
    have hErr : A*((1-s)*E) ≤ e/2 := by
      have hd' := (le_div_iff₀ (show 0 < 2*A*E by positivity)).mp hdE
      have hh' := mul_le_mul_of_nonneg_right hsδd (mul_nonneg hA.le hE.le)
      nlinarith
    have hbound : (1-s)*Real.log ‖deriv f 0‖ ≤ A*P+A*((1-s)*E) := by
      have hh' := mul_le_mul_of_nonneg_left hdiam' hA.le
      dsimp [E]
      nlinarith
    exact hscale.trans (by linarith)
  · have hnorm : 0 < ‖deriv f 0‖ := norm_pos_iff.mpr hf.1.2.2.1
    have hh := Real.log_le_log hnorm (le_of_not_gt hlarge)
    have hδ : 1-r ≤ d₀ := by linarith
    have hδ' : d₀ ≤ e/(Real.log D+1) := min_le_right _ _
    have hmul := (le_div_iff₀ (show 0 < Real.log D+1 by linarith)).mp (hδ.trans hδ')
    have hbound := mul_le_mul_of_nonneg_left hh hδr.le
    nlinarith

/-- One-sided sharp upper estimate for the actual supremum, not merely
    individual test functions. -/
theorem supremum_upper_actual (e : ℝ) (he : 0 < e) :
    ∃ R₀ : ℝ, R₀ < 1 ∧ ∀ r : ℝ, R₀ < r → r < 1 →
      (Values r).Nonempty →
      (1-r)*Real.log (M r) ≤ Real.pi^2+e := by
  obtain ⟨R₀,hR₀,h⟩ := upper_actual e he
  refine ⟨R₀,hR₀,?_⟩
  intro r hr hr1 hne
  have hδ : 0 < 1-r := sub_pos.mpr hr1
  have hbound : ∀ d∈Values r, d ≤ Real.exp ((Real.pi^2+e)/(1-r)) := by
    rintro d ⟨f,hf,rfl⟩
    have hp : 0 < ‖deriv f 0‖ := norm_pos_iff.mpr hf.1.2.2.1
    have hh : Real.log ‖deriv f 0‖ ≤ (Real.pi^2+e)/(1-r) :=
      (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact h r hr hr1 f hf)
    rw [← Real.exp_log hp]
    exact Real.exp_le_exp.mpr hh
  have hb : BddAbove (Values r) := ⟨_,hbound⟩
  obtain ⟨d,hd⟩ := hne
  obtain ⟨f,hf,hdf⟩ := hd
  have hM : 0 < M r := by
    apply lt_of_lt_of_le _ (le_csSup hb (show d∈Values r from ⟨f,hf,hdf⟩))
    rw [hdf]
    exact norm_pos_iff.mpr hf.1.2.2.1
  have hh := Real.log_le_log hM (csSup_le ⟨d,⟨f,hf,hdf⟩⟩ hbound)
  rw [Real.log_exp] at hh
  have h := (le_div_iff₀ hδ).mp hh
  linarith

end Goldberg1bPortable

#print axioms Goldberg1bPortable.derivative_harnack_from_smallness
#print axioms Goldberg1bPortable.upper_actual
#print axioms Goldberg1bPortable.supremum_upper_actual
