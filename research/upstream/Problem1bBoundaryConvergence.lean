import Problem1bBoundarySelection
import Problem1bLocalUniform

namespace Goldberg1bPortable
open Filter Set Metric Complex NoWanderingDomains Goldberg1bBoundary
open scoped Topology
set_option maxHeartbeats 1500000

def halfU : Set ℂ := {w | 0<w.re}
theorem halfU_open : IsOpen halfU := isOpen_lt continuous_const Complex.continuous_re

noncomputable def boundaryPhysical (S : ExtremeSequence) (n : ℕ) (w : ℂ) : ℂ :=
  1-(S.delta n:ℂ)*w

noncomputable def boundaryCoordinate (S : ExtremeSequence) (n : ℕ) (w : ℂ) : ℂ :=
  diameterQ (1/2) ‖S.b n‖ (boundaryPhysical S n w)

noncomputable def boundaryLimit (w : ℂ) : ℂ := goldbergCyclicB ((1-w)/(1+w))

theorem boundary_coefficient_limit (S : ExtremeSequence) :
    Tendsto (fun n => 1-4*S.delta n) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=(4:ℝ))).mul (extreme_delta_zero S))

theorem boundary_coordinate_den (S : ExtremeSequence) :
    ∀ᶠ n in atTop, ∀ w∈halfU,
      1+((1-4*S.delta n:ℝ):ℂ)*w≠0 := by
  filter_upwards [(tendsto_order.mp (boundary_coefficient_limit S)).1 (0:ℝ) zero_lt_one] with n hn
  intro w hw he
  have hh := congrArg Complex.re he
  simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re] at hh
  have hpos : 0<(1-4*S.delta n)*w.re := mul_pos hn hw
  linarith

theorem boundary_coordinate_eq (S : ExtremeSequence) :
    ∀ᶠ n in atTop, ∀ w∈halfU,
      boundaryCoordinate S n w=(1-w)/(1+((1-4*S.delta n:ℝ):ℂ)*w) := by
  filter_upwards [boundary_coordinate_den S] with n hn
  intro w hw
  have he : 1-2*(1-‖S.b n‖)/(1-(1/2:ℝ))=1-4*S.delta n := by
    dsimp [ExtremeSequence.delta]; ring
  have hden := hn w hw
  have hh := diameterQ_boundary_identity (1/2) ‖S.b n‖ (by norm_num) (S.b_mem n) w
  rw [he] at hh
  exact hh hden

theorem boundary_coordinate_limit (S : ExtremeSequence) :
    TendstoLocallyUniformlyOn (boundaryCoordinate S) (fun w => (1-w)/(1+w)) atTop halfU := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact halfU_open]
  intro K hKU hK
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (id : ℂ → ℂ) K)
  let M := max C 1
  have hM : 0<M := one_pos.trans_le (le_max_right _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  have hd := (tendsto_order.mp (extreme_delta_zero S)).2
    (e/(8*M*(1+M))) (by positivity)
  filter_upwards [hd,boundary_coordinate_eq S,
    (tendsto_order.mp (boundary_coefficient_limit S)).1 (0:ℝ) zero_lt_one] with n hn heq hp w hw
  have hwU := hKU hw
  have hwpos : 0<w.re := hwU
  have hwM : ‖w‖≤M := (hC w hw).trans (le_max_left _ _)
  let a := 1-4*S.delta n
  have ha : 0<a := hp
  have hden1 : 1≤‖1+w‖ := by
    have hh := Complex.abs_re_le_norm (1+w)
    rw [Complex.add_re,Complex.one_re,abs_of_pos (by linarith : 0<1+w.re)] at hh
    linarith
  have hden2 : 1≤‖1+(a:ℂ)*w‖ := by
    have hh := Complex.abs_re_le_norm (1+(a:ℂ)*w)
    simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
    rw [abs_of_pos (by positivity : 0<1+a*w.re)] at hh
    linarith [mul_pos ha hwpos]
  have h1 : 1+w≠0 := norm_ne_zero_iff.mp (by linarith : ‖1+w‖≠0)
  have h2 : 1+(a:ℂ)*w≠0 := norm_ne_zero_iff.mp (by linarith : ‖1+(a:ℂ)*w‖≠0)
  have hδ : 0<S.delta n := sub_pos.mpr (S.b_mem n)
  have he' : (1-w)/(1+w)-(1-w)/(1+(a:ℂ)*w) =
      (1-w)*((a:ℂ)-1)*w/((1+w)*(1+(a:ℂ)*w)) := by
    have h2' : 1+w*(a:ℂ)≠0 := by simpa only [mul_comm w (a:ℂ)] using h2
    field_simp [h1,h2,h2'] <;> ring
  rw [dist_eq_norm,heq w hwU]
  change ‖(1-w)/(1+w)-(1-w)/(1+(a:ℂ)*w)‖<e
  rw [he',norm_div,norm_mul,norm_mul,norm_mul]
  have haNorm : ‖(a:ℂ)-1‖=4*S.delta n := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    dsimp [a]
    rw [show 1-4*S.delta n-1= -(4*S.delta n) by ring,abs_neg,abs_of_pos (by positivity)]
  rw [haNorm]
  have hnorm1 := norm_sub_le (1:ℂ) w
  rw [norm_one] at hnorm1
  have hn1 : ‖1-w‖≤1+M := by linarith
  have hden : 1≤‖1+w‖*‖1+(a:ℂ)*w‖ := by nlinarith [mul_nonneg (sub_nonneg.mpr hden1) (sub_nonneg.mpr hden2)]
  have hN : ‖1-w‖*(4*S.delta n)*‖w‖≤(1+M)*(4*S.delta n)*M := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hn1 (by positivity)) hwM (norm_nonneg _) (by positivity)
  have hsmall : (1+M)*(4*S.delta n)*M<e := by
    have hh := (lt_div_iff₀ (show 0<8*M*(1+M) by positivity)).mp hn
    nlinarith only [hh,he]
  exact (div_le_self (by positivity) hden).trans_lt (hN.trans_lt hsmall)

theorem boundary_limit_maps :
    MapsTo (fun w : ℂ => (1-w)/(1+w)) halfU diskU := by
  intro w hw
  exact mem_ball_zero_iff.mpr (Goldberg1bLower.cayley_disk hw)

theorem boundary_limit_cont :
    ContinuousOn (fun w : ℂ => (1-w)/(1+w)) halfU := by
  intro w hw
  exact (Goldberg1bLower.cayley_derivative hw).differentiableAt.continuousAt.continuousWithinAt

/-- On each compact subset of the half-plane, the varying nome
    coordinates stay in one common compact subdisk. -/
theorem boundary_coordinate_compact (S : ExtremeSequence) (K : Set ℂ)
    (hK : IsCompact K) (hKU : K⊆halfU) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ ∀ᶠ n in atTop, ∀ w∈K,
      boundaryCoordinate S n w∈closedBall (0:ℂ) r := by
  rcases K.eq_empty_or_nonempty with hE|hN
  · exact ⟨1/2,by norm_num,by norm_num,Eventually.of_forall (by simp [hE])⟩
  have hcont : ContinuousOn (fun w : ℂ => ‖(1-w)/(1+w)‖) K :=
    (boundary_limit_cont.mono hKU).norm
  obtain ⟨w,hw,hmax⟩ := hK.exists_isMaxOn hN hcont
  let t := ‖(1-w)/(1+w)‖
  have ht : 0≤t := norm_nonneg _
  have ht1 : t<1 := mem_ball_zero_iff.mp (boundary_limit_maps (hKU hw))
  let r := (1+t)/2
  have hr : 0<r := by dsimp [r]; linarith
  have hr1 : r<1 := by dsimp [r]; linarith
  have hrt : t<r := by dsimp [r]; linarith
  refine ⟨r,hr,hr1,?_⟩
  have hconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact halfU_open).mp
    (boundary_coordinate_limit S) K hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  filter_upwards [hconv (r-t) (sub_pos.mpr hrt)] with n hn z hz
  have hh := norm_sub_norm_le (boundaryCoordinate S n z) ((1-z)/(1+z))
  have hd : ‖boundaryCoordinate S n z-(1-z)/(1+z)‖<r-t := by
    simpa [dist_eq_norm,norm_sub_rev] using hn z hz
  have htz : ‖(1-z)/(1+z)‖ ≤ t := hmax hz
  exact mem_closedBall_zero_iff.mpr (by linarith [htz])

theorem boundary_physical_inverse (S : ExtremeSequence) :
    ∀ᶠ n in atTop, ∀ w∈halfU, boundaryCoordinate S n w∈diskU →
      diameterA (1/2) ‖S.b n‖ (boundaryCoordinate S n w)=boundaryPhysical S n w := by
  filter_upwards [boundary_coordinate_den S,extreme_ordered_escape S (1/2) (by norm_num) (by norm_num)] with n hd hn
  intro w hw hq
  have hδ : 0<S.delta n := sub_pos.mpr (S.b_mem n)
  have hδC : (S.delta n:ℂ)≠0 := by exact_mod_cast hδ.ne'
  have he : ((1-‖S.b n‖:ℝ):ℂ)*(boundaryPhysical S n w-(1/2:ℂ))+
      ((‖S.b n‖-1/2:ℝ):ℂ)*(1-boundaryPhysical S n w) =
        (S.delta n:ℂ)*(1/2:ℂ)*(1+((1-4*S.delta n:ℝ):ℂ)*w) := by
    unfold boundaryPhysical ExtremeSequence.delta
    push_cast
    ring
  have hden : ((1-‖S.b n‖:ℝ):ℂ)*(boundaryPhysical S n w-(1/2:ℂ))+
      ((‖S.b n‖-1/2:ℝ):ℂ)*(1-boundaryPhysical S n w)≠0 := by
    rw [he]
    exact mul_ne_zero (mul_ne_zero hδC (by norm_num)) (hd w hw)
  have hden' : ((1-‖S.b n‖:ℝ):ℂ)*(boundaryPhysical S n w-((1/2:ℝ):ℂ))+
      ((‖S.b n‖-1/2:ℝ):ℂ)*(1-boundaryPhysical S n w)≠0 := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using hden
  exact diameterQ_inverse (1/2) ‖S.b n‖ (by norm_num) hn.2 (S.b_mem n) _ hden' hq

/-- The actual concrete modular boundary profile, before the exact
    original series identity is proved. -/
theorem extreme_boundary_concrete (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) :
    TendstoLocallyUniformlyOn (fun n w => S.f n (boundaryPhysical S n w))
      boundaryLimit atTop halfU := by
  obtain ⟨A,hA⟩ := extreme_diameter_lift S (1/2) (by norm_num) (by norm_num)
  have hω := extreme_diameter_identity S H hH (1/2) (by norm_num) (by norm_num) A hA
  have hcomp : TendstoLocallyUniformlyOn (fun n w => A.ω n (boundaryCoordinate S n w))
      (fun w => (1-w)/(1+w)) atTop halfU := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact halfU_open]
    intro K hKU hK
    obtain ⟨r,hr,hr1,hrK⟩ := boundary_coordinate_compact S K hK hKU
    have hωK := (tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen diskU from isOpen_ball)).mp
      hω (closedBall (0:ℂ) r) (closedBall_subset_ball hr1) (isCompact_closedBall _ _)
    have hqK := (tendstoLocallyUniformlyOn_iff_forall_isCompact halfU_open).mp (boundary_coordinate_limit S) K hKU hK
    rw [Metric.tendstoUniformlyOn_iff] at hωK hqK ⊢
    intro e he
    filter_upwards [hrK,hωK (e/2) (half_pos he),hqK (e/2) (half_pos he)] with n hn hω' hq' w hw
    have h1 := hω' (boundaryCoordinate S n w) (hn w hw)
    have h2 := hq' w hw
    have hh := dist_triangle ((1-w)/(1+w)) (boundaryCoordinate S n w) (A.ω n (boundaryCoordinate S n w))
    dsimp [id] at h1
    linarith
  have hb := continuous_comp_local_limit halfU_open (show IsOpen diskU from isOpen_ball)
    goldberg_cyclicB_holomorphic.continuousOn boundary_limit_cont boundary_limit_maps hcomp
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact halfU_open] at hb ⊢
  intro K hKU hK
  obtain ⟨r,hr,hr1,hrK⟩ := boundary_coordinate_compact S K hK hKU
  have hh := hb K hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
  intro e he
  filter_upwards [hh e he,hrK,hA,boundary_physical_inverse S] with n hn hkn hAn hInv w hw
  have hq : boundaryCoordinate S n w∈diskU := (closedBall_subset_ball hr1) (hkn w hw)
  have hEq := hAn _ hq
  rw [hInv w (hKU hw) hq] at hEq
  change dist (boundaryLimit w) (S.f n (boundaryPhysical S n w))<e
  rw [hEq]
  exact hn w hw


theorem extreme_boundary_domain (S : ExtremeSequence) (K : Set ℂ)
    (hK : IsCompact K) (hKU : K⊆halfU) :
    ∀ᶠ n in atTop, ∀ w∈K, boundaryPhysical S n w∈disk := by
  obtain ⟨r,hr,hr1,hK'⟩ := boundary_coordinate_compact S K hK hKU
  filter_upwards [hK',boundary_physical_inverse S,
    extreme_ordered_escape S (1/2) (by norm_num) (by norm_num)] with n hn hInv hesc
  intro w hw
  have hq : boundaryCoordinate S n w∈diskU := (closedBall_subset_ball hr1) (hn w hw)
  have he := hInv w (hKU hw) hq
  have hmap := (diameterA_geometry (1/2) ‖S.b n‖ (by norm_num) hesc.2 (S.b_mem n)).2.2.1
  rw [← he,disk_eq_ball]
  exact (hmap _ hq).1

theorem extreme_outer_one_derivative (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) :
    Tendsto (fun n => (S.delta n:ℂ)*deriv (S.f n) (S.b n)) atTop (𝓝 (-8)) := by
  let U := ball (1:ℂ) (1/2)
  have hU : IsOpen U := isOpen_ball
  have hK : IsCompact (closedBall (1:ℂ) (1/2)) := isCompact_closedBall _ _
  have hKU : closedBall (1:ℂ) (1/2)⊆halfU := by
    intro w hw
    have hh := Complex.abs_re_le_norm (w-1)
    have hnorm : ‖w-1‖≤1/2 := by simpa [mem_closedBall,dist_eq_norm] using hw
    have h := (le_abs_self (-(w-1).re)).trans (by simpa only [abs_neg] using hh)
    change 0<w.re
    simp only [Complex.sub_re,Complex.one_re] at h
    linarith
  have hsub : U⊆halfU := fun w hw => hKU (ball_subset_closedBall hw)
  let F (n : ℕ) (w : ℂ) := S.f n (boundaryPhysical S n w)
  have hconv := (extreme_boundary_concrete S H hH).mono hsub
  have hhol : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U := by
    filter_upwards [extreme_boundary_domain S _ hK hKU] with n hn
    intro w hw
    have hwU := hn w (ball_subset_closedBall hw)
    have hd := ((S.admissible n).1.1.differentiableAt (disk_open.mem_nhds hwU))
    exact (hd.comp w (by unfold boundaryPhysical; fun_prop)).differentiableWithinAt
  have h1U : (1:ℂ)∈U := mem_ball_self (by norm_num)
  have hder := (hconv.deriv hhol hU).tendsto_at h1U
  have hB : HasDerivAt boundaryLimit 8 1 := by
    have hq := Goldberg1bLower.cayley_derivative (T:=(1:ℂ)) (by norm_num)
    have hq0 : Goldberg1bLower.cayley 1=0 := by norm_num [Goldberg1bLower.cayley]
    have hb : HasDerivAt goldbergCyclicB (-16) (Goldberg1bLower.cayley 1) := by
      rw [hq0]
      exact goldberg_cyclicB_deriv_zero
    have hh := hb.comp 1 hq
    change HasDerivAt boundaryLimit ((-16:ℂ)*(-2/(1+1)^2)) 1 at hh
    norm_num at hh
    exact hh
  rw [hB.deriv] at hder
  have hneg := hder.neg
  apply hneg.congr'
  filter_upwards [extreme_boundary_domain S _ hK hKU] with n hn
  have hp : boundaryPhysical S n 1=S.b n := by
    calc
      boundaryPhysical S n 1 = (‖S.b n‖:ℂ) := by
        unfold boundaryPhysical ExtremeSequence.delta
        push_cast
        ring
      _ = S.b n := (S.rotated n).symm
  have hdom := hn 1 (mem_closedBall_self (by norm_num))
  have h := ((S.admissible n).1.1.differentiableAt
    (disk_open.mem_nhds hdom)).hasDerivAt
  have hw : HasDerivAt (boundaryPhysical S n) (-(S.delta n:ℂ)) 1 := by
    unfold boundaryPhysical
    simpa only [id_eq,mul_one] using ((hasDerivAt_id (1:ℂ)).const_mul (S.delta n:ℂ)).const_sub 1
  have hF := h.comp 1 hw
  change -deriv (F n) 1=(S.delta n:ℂ)*deriv (S.f n) (S.b n)
  rw [show deriv (F n) 1=_ from hF.deriv,hp]
  ring

end Goldberg1bPortable

#print axioms Goldberg1bPortable.boundary_coordinate_limit
#print axioms Goldberg1bPortable.boundary_coordinate_compact
#print axioms Goldberg1bPortable.boundary_physical_inverse
#print axioms Goldberg1bPortable.extreme_boundary_concrete

#print axioms Goldberg1bPortable.extreme_boundary_domain
#print axioms Goldberg1bPortable.extreme_outer_one_derivative
