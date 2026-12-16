import Problem1bMovingSchwarz
import Problem1bPhaseNome

namespace Goldberg1bBoundary
open Complex Set Metric Filter NoWanderingDomains
open scoped Topology
set_option maxHeartbeats 1500000

def diskU : Set ℂ := ball 0 1

structure CenteredMaps where
  ω : ℕ → ℂ → ℂ
  hol : ∀ n, DifferentiableOn ℂ (ω n) diskU
  maps : ∀ n, MapsTo (ω n) diskU diskU
  zero : ∀ n, ω n 0=0

theorem CenteredMaps.factor_bound (A : CenteredMaps) (n : ℕ) (z : ℂ) (hz : z∈diskU) :
    ‖dslope (A.ω n) 0 z‖≤1 := by
  have hm : MapsTo (A.ω n) (ball (0:ℂ) 1) (closedBall (A.ω n 0) 1) := by
    intro w hw
    rw [A.zero n]
    exact ball_subset_closedBall (A.maps n hw)
  simpa using Complex.norm_dslope_le_div_of_mapsTo_ball (A.hol n) hm hz

theorem CenteredMaps.factor_mul (A : CenteredMaps) (n : ℕ) (z : ℂ) :
    z*dslope (A.ω n) 0 z=A.ω n z := by
  simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope_of_zero (A.zero n) z

theorem CenteredMaps.norm_le (A : CenteredMaps) (n : ℕ) (z : ℂ) (hz : z∈diskU) :
    ‖A.ω n z‖≤‖z‖ := by
  rw [← A.factor_mul n z,norm_mul]
  simpa using mul_le_mul_of_nonneg_left (A.factor_bound n z hz) (norm_nonneg z)

def RayData (A : CenteredMaps) (q : ℕ → ℂ) (l : ℝ) : Prop :=
  (∀ᶠ n in atTop, q n∈diskU) ∧
  Tendsto q atTop (𝓝 (-1)) ∧
  Tendsto (fun n => (1-‖q n‖)*Real.log ‖goldbergCyclicB (A.ω n (q n))‖)
    atTop (𝓝 l)

/-- A positive logarithmic growth coefficient forces the image deficit
    to be controlled by the original moving-point deficit. -/
theorem ray_deficit_bound (A : CenteredMaps) (q : ℕ → ℂ) (l D : ℝ)
    (h : RayData A q l) (hD : 0 < D) (hDl : Real.pi^2 < D*l) :
    ∀ᶠ n in atTop, 1-‖A.ω n (q n)‖≤D*(1-‖q n‖) := by
  obtain ⟨C,hC,hgrowth⟩ := goldberg_global_q_bound
  have hgap : Real.pi^2/D < l := (div_lt_iff₀ hD).mpr (by simpa only [mul_comm] using hDl)
  let e := (l-Real.pi^2/D)/2
  have he : 0 < e := half_pos (sub_pos.mpr hgap)
  have ht := h.2.1.norm
  have ht1 : Tendsto (fun n => ‖q n‖) atTop (𝓝 1) := by simpa using ht
  have herror : Tendsto (fun n => (1-‖q n‖)*C) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub ht1).mul (tendsto_const_nhds (x:=C))
  have hl := (tendsto_order.mp h.2.2).1 (l-e) (by linarith)
  filter_upwards [h.1,hl,(tendsto_order.mp herror).2 e he] with n hn hln hen
  have htpos : 0 < 1-‖q n‖ := sub_pos.mpr (mem_ball_zero_iff.mp hn)
  have hu : ‖A.ω n (q n)‖ < 1 := mem_ball_zero_iff.mp (A.maps n hn)
  have hupos : 0 < 1-‖A.ω n (q n)‖ := sub_pos.mpr hu
  by_contra! hbad
  have hbound := hgrowth (A.ω n (q n)) hu
  have hmul := mul_le_mul_of_nonneg_left hbound htpos.le
  have hmain : (1-‖q n‖)*(Real.pi^2/(1-‖A.ω n (q n)‖))≤Real.pi^2/D := by
    calc
      _ = ((1-‖q n‖)*D/(1-‖A.ω n (q n)‖))*(Real.pi^2/D) := by field_simp [hD.ne'] <;> ring
      _ ≤ 1*(Real.pi^2/D) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (sq_nonneg _) hD.le)
        exact (div_le_one hupos).mpr (by linarith)
      _ = _ := one_mul _
  dsimp [e] at hln hen
  nlinarith only [hmul,hmain,hln,hen]

/-- Every sequence of centered maps that realizes coefficients arbitrarily
    close to π² on some rays must have derivative modulus tending to one.
    The ray is allowed to depend on the requested coefficient. -/
theorem ray_derivative_saturation (A : CenteredMaps)
    (hrays : ∀ e : ℝ, 0 < e → ∃ q l, Real.pi^2-e < l ∧ RayData A q l) :
    Tendsto (fun n => ‖deriv (A.ω n) 0‖) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro p hp
    let b := max p 0
    have hb : 0 ≤ b := le_max_right _ _
    have hb1 : b < 1 := max_lt hp zero_lt_one
    let D := (1+2/(1+b))/2
    have hD1 : 1 < D := by
      have hh := (lt_div_iff₀ (show 0<1+b by positivity)).mpr (show 1*(1+b)<2 by linarith)
      dsimp [D]; linarith
    have hDb : D*(1+b)<2 := by
      dsimp [D]
      have heq : (1+2/(1+b))*(1+b)=3+b := by field_simp [show 1+b≠0 by positivity]; ring
      nlinarith only [heq,hb1]
    let e := Real.pi^2*(D-1)/(2*D)
    have he : 0 < e := div_pos (mul_pos (sq_pos_of_pos Real.pi_pos) (sub_pos.mpr hD1)) (by positivity)
    obtain ⟨q,l,hl,hq⟩ := hrays e he
    have hDl : Real.pi^2 < D*l := by
      have heq : e*(2*D)=Real.pi^2*(D-1) := by dsimp [e]; field_simp [show D≠0 by linarith]
      have hh := mul_lt_mul_of_pos_left hl (show 0<D by linarith)
      nlinarith only [heq,hh,mul_pos (sq_pos_of_pos Real.pi_pos) (sub_pos.mpr hD1)]
    have hlim : Tendsto (fun n => 1+‖q n‖-D*(1+b*‖q n‖)) atTop (𝓝 (2-D*(1+b))) := by
      have ht : Tendsto (fun n => ‖q n‖) atTop (𝓝 1) := by simpa using hq.2.1.norm
      convert ((tendsto_const_nhds (x:=(1:ℝ))).add ht).sub
        ((tendsto_const_nhds (x:=D)).mul ((tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=b)).mul ht))) using 1 <;> simp <;> ring
    filter_upwards [hq.1,ray_deficit_bound A q l D hq (by linarith) hDl,
      (tendsto_order.mp hlim).1 0 (sub_pos.mpr hDb)] with n hn hdef hgap
    have hr := factor_deficit_ratio (A.ω n) (A.hol n) (A.maps n) (A.zero n) (q n) hn
    have hd : 0 < 1-‖q n‖ := sub_pos.mpr (mem_ball_zero_iff.mp hn)
    have hDle : (1-‖A.ω n (q n)‖)/(1-‖q n‖)≤D := (div_le_iff₀ hd).mpr hdef
    have hh := (div_le_iff₀ (show 0<1+‖deriv (A.ω n) 0‖*‖q n‖ by positivity)).mp (hr.trans hDle)
    by_contra! hbad
    have hb' : ‖deriv (A.ω n) 0‖≤b := hbad.trans (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_right hb' (norm_nonneg (q n))
    have hmul' := mul_le_mul_of_nonneg_left hmul (show 0≤D by linarith)
    linarith only [hh,hmul',hgap]
  · intro p hp
    exact Eventually.of_forall (fun n => (show ‖deriv (A.ω n) 0‖≤1 by
      simpa only [dslope_same] using A.factor_bound n 0 (mem_ball_self one_pos)).trans_lt hp)

/-- If a ray has coefficient strictly greater than π²/4, the moving
    image must converge to the pole cusp, not just to the unit circle. -/
theorem ray_pole_limit (A : CenteredMaps) (q : ℕ → ℂ) (l : ℝ)
    (h : RayData A q l) (hl : Real.pi^2/4<l) :
    Tendsto (fun n => A.ω n (q n)) atTop (𝓝 (-1)) := by
  let u := fun n => A.ω n (q n)
  have ht : Tendsto (fun n => ‖q n‖) atTop (𝓝 1) := by simpa using h.2.1.norm
  have hlp : 0 < l := (by positivity : 0<Real.pi^2/4).trans hl
  let D := Real.pi^2/l+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hDl : Real.pi^2<D*l := by dsimp [D]; field_simp [hlp.ne']; linarith
  have hdef := ray_deficit_bound A q l D h hD hDl
  have hnorm : Tendsto (fun n => ‖u n‖) atTop (𝓝 1) := by
    rw [tendsto_order]
    constructor
    · intro p hp
      have hh : Tendsto (fun n => D*(1-‖q n‖)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x:=D)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub ht)
      filter_upwards [hdef,(tendsto_order.mp hh).2 (1-p) (sub_pos.mpr hp)] with n hn hsmall
      change 1-‖u n‖≤_ at hn
      linarith
    · intro p hp
      filter_upwards [h.1] with n hn
      exact (mem_ball_zero_iff.mp (A.maps n hn)).trans hp
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hbad
  have hfreq : ∃ᶠ n in atTop, ε≤dist (u n) (-1) := by
    simpa only [Filter.Frequently,not_le] using hbad
  let K := closedBall (0:ℂ) 1 \ ball (-1:ℂ) ε
  have hK : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_closedBall.inter isOpen_ball.isClosed_compl) (fun z hz => hz.1)
  have hfreqK : ∃ᶠ n in atTop, u n∈K := by
    refine (hfreq.and_eventually h.1).mono ?_
    rintro n ⟨hn,hqn⟩
    exact ⟨mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (A.maps n hqn)).le,
      fun hh => (not_lt_of_ge hn) (mem_ball.mp hh)⟩
  obtain ⟨ζ,hζ,φ,hφ,hlim⟩ := hK.tendsto_subseq' hfreqK
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hnζ : ‖ζ‖=1 := tendsto_nhds_unique hlim.norm (hnorm.comp hφt)
  have hzeta : ζ≠ -1 := by intro he; exact hζ.2 (he ▸ mem_ball_self hε)
  have hqU : ∀ᶠ n in atTop, ‖u (φ n)‖<1 :=
    hφt.eventually (h.1.mono (fun n hn => mem_ball_zero_iff.mp (A.maps n hn)))
  let e := (l-Real.pi^2/4)/3
  have he : 0 < e := div_pos (sub_pos.mpr hl) (by norm_num)
  have hgap := goldberg_nonpole_eventual hnζ hzeta hlim hqU e he
  have hlarge := hφt.eventually ((tendsto_order.mp h.2.2).1 (l-e) (by linarith))
  have hbound := hφt.eventually h.1
  have hh : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hgap,hlarge,hbound] with n hn hln hqn
    have hpos : 0<1-‖q (φ n)‖ := sub_pos.mpr (mem_ball_zero_iff.mp hqn)
    have hlog : 0≤Real.log ‖goldbergCyclicB (u (φ n))‖ := by
      by_contra! hneg
      change l-e<(1-‖q (φ n)‖)*Real.log ‖goldbergCyclicB (u (φ n))‖ at hln
      have hh := mul_neg_of_pos_of_neg hpos hneg
      dsimp [e] at hln
      linarith [sq_nonneg Real.pi]
    have hnormle := A.norm_le (φ n) (q (φ n)) hqn
    have hmul := mul_le_mul_of_nonneg_right (show 1-‖q (φ n)‖≤1-‖u (φ n)‖ by linarith) hlog
    change l-e<(1-‖q (φ n)‖)*Real.log ‖goldbergCyclicB (u (φ n))‖ at hln
    change (1-‖u (φ n)‖)*Real.log ‖goldbergCyclicB (u (φ n))‖≤Real.pi^2/4+e at hn
    dsimp [e] at hn hln
    linarith only [hmul,hn,hln,hl]
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hh
  exact hN N le_rfl

end Goldberg1bBoundary

#print axioms Goldberg1bBoundary.ray_deficit_bound
#print axioms Goldberg1bBoundary.ray_derivative_saturation
#print axioms Goldberg1bBoundary.ray_pole_limit
