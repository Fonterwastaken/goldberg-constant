import Problem1bRigidityCore

/- Inner-scale rigidity from the actual reciprocal-factor degeneration.
   No logarithmic branch, modular phase, or bulk-profile hypothesis is needed. -/
namespace Goldberg1bPortable
open Filter Set Metric Complex
open scoped Topology
set_option maxHeartbeats 1500000

theorem extreme_reciprocal_deriv_small (S : ExtremeSequence) (e : ℝ) (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) (1/2),
      ‖deriv (reciprocalFactor (S.f n)) z‖ ≤ e := by
  obtain ⟨D,hD,h⟩ := admissible_global_smallness (3/4) (e/4)
    (by norm_num) (by norm_num) (by positivity)
  filter_upwards [(Filter.tendsto_atTop.mp (extreme_deriv_diverges S)) (D+1)] with n hn
  obtain ⟨hd,_,_,_⟩ := reciprocal_factor_properties (S.f n) (S.admissible n).1
  intro z hz
  have hsub : closedBall z (1/4) ⊆ closedBall (0:ℂ) (3/4) := by
    intro w hw
    rw [mem_closedBall] at hw hz ⊢
    exact (dist_triangle w z 0).trans (by linarith)
  have hDsub : closedBall (0:ℂ) (3/4) ⊆ disk := by
    intro w hw
    exact (mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num)
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<1/4) (hd.diffContOnCl_ball (hsub.trans hDsub))
    (fun w hw => h (S.f n) (S.admissible n).1 (by linarith) w
      (hsub (sphere_subset_closedBall hw)))
  calc
    _ ≤ e/4/(1/4) := hh
    _ = e := by ring

theorem extreme_reciprocal_at_inner (S : ExtremeSequence) (n : ℕ) :
    reciprocalFactor (S.f n) (S.a n) = S.a n := by
  obtain ⟨_,hn,hEq,_⟩ := reciprocal_factor_properties (S.f n) (S.admissible n).1
  have hh := (hEq (S.a n) (S.a_mem n)).symm.trans (S.a_one n)
  have he := (div_eq_iff (hn (S.a n) (S.a_mem n))).mp hh
  simpa using he.symm

theorem extreme_inner_nonzero (S : ExtremeSequence) (n : ℕ) : S.a n ≠ 0 := by
  intro h
  have hh := S.a_one n
  rw [h,(S.admissible n).1.2.1] at hh
  exact zero_ne_one hh

/-- Uniform slope control on the fixed half disk, proved by Cauchy and
    convexity. -/
theorem extreme_reciprocal_lipschitz (S : ExtremeSequence) (e : ℝ) (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ x ∈ closedBall (0:ℂ) (1/2), ∀ y ∈ closedBall (0:ℂ) (1/2),
      ‖reciprocalFactor (S.f n) x-reciprocalFactor (S.f n) y‖ ≤ e*‖x-y‖ := by
  filter_upwards [extreme_reciprocal_deriv_small S e he] with n hn
  obtain ⟨hd,_,_,_⟩ := reciprocal_factor_properties (S.f n) (S.admissible n).1
  have hsub : closedBall (0:ℂ) (1/2) ⊆ disk := by
    intro w hw
    exact (mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num)
  intro x hx y hy
  exact (convex_closedBall (0:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hd.differentiableAt (disk_open.mem_nhds (hsub hz))) hn hy hx

theorem extreme_inner_derivative_scale (S : ExtremeSequence) :
    Tendsto (fun n => S.a n * deriv (S.f n) 0) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro e he
  let t := min (1/4:ℝ) (e/4)
  have ht : 0<t := lt_min (by norm_num) (by positivity)
  have ht4 : t≤1/4 := min_le_left _ _
  have hte : t≤e/4 := min_le_right _ _
  filter_upwards [extreme_reciprocal_lipschitz S t ht,
    extreme_ordered_escape S (1/2) (by norm_num) (by norm_num)] with n hn ha
  let a := S.a n
  let g := reciprocalFactor (S.f n)
  let d := deriv (S.f n) 0
  obtain ⟨_,hg,_,hg0⟩ := reciprocal_factor_properties (S.f n) (S.admissible n).1
  have hd : d≠0 := (S.admissible n).1.2.2.1
  have ha0 : a≠0 := extreme_inner_nonzero S n
  have haB : a∈closedBall (0:ℂ) (1/2) := mem_closedBall_zero_iff.mpr ha.1.le
  have h0B : (0:ℂ)∈closedBall (0:ℂ) (1/2) := mem_closedBall_self (by norm_num)
  have h := hn a haB 0 h0B
  change ‖g a-g 0‖≤t*‖a-0‖ at h
  have hga : g a=a := extreme_reciprocal_at_inner S n
  change g 0=d⁻¹ at hg0
  rw [hga,hg0,sub_zero] at h
  have htri := norm_sub_norm_le a d⁻¹
  have hmul : (1-t)*‖a‖≤‖d⁻¹‖ := by linarith
  have hmul' := mul_le_mul_of_nonneg_right hmul (norm_nonneg d)
  have hnorm : ‖d⁻¹‖*‖d‖=1 := by rw [← norm_mul,inv_mul_cancel₀ hd,norm_one]
  rw [hnorm] at hmul'
  have haD : ‖a‖*‖d‖≤2 := by
    have hh := mul_le_mul_of_nonneg_right (show (1/2:ℝ)≤1-t by linarith) (mul_nonneg (norm_nonneg a) (norm_nonneg d))
    nlinarith only [hmul',hh]
  rw [dist_eq_norm]
  change ‖a*d-1‖<e
  have heq : a*d-1=(a-d⁻¹)*d := by rw [sub_mul,inv_mul_cancel₀ hd]
  rw [heq,norm_mul]
  have hb := mul_le_mul_of_nonneg_right h (norm_nonneg d)
  have hb' := mul_le_mul_of_nonneg_left haD ht.le
  nlinarith only [hb,hb',hte,he]

/-- The derivative at the inner 1-point, obtained from the exact quotient
    derivative and uniform smallness of the reciprocal derivative. -/
theorem extreme_inner_one_derivative (S : ExtremeSequence) :
    Tendsto (fun n => S.a n * deriv (S.f n) (S.a n)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [extreme_reciprocal_deriv_small S (e/2) (half_pos he),
    extreme_ordered_escape S (1/2) (by norm_num) (by norm_num)] with n hn ha
  let f := S.f n
  let a := S.a n
  let g := reciprocalFactor f
  obtain ⟨hd,hnz,hEq,_⟩ := reciprocal_factor_properties f (S.admissible n).1
  have haU : a∈disk := S.a_mem n
  have ha0 : a≠0 := extreme_inner_nonzero S n
  have hga : g a=a := extreme_reciprocal_at_inner S n
  have heq : f =ᶠ[𝓝 a] fun z => z/g z := by
    filter_upwards [disk_open.mem_nhds haU] with z hz
    exact hEq z hz
  have hgd := (hd.differentiableAt (disk_open.mem_nhds haU)).hasDerivAt
  have hf := ((hasDerivAt_id a).div hgd (hnz a haU)).congr_of_eventuallyEq heq
  have hform : a*deriv f a=1-deriv g a := by
    rw [hf.deriv]
    change a*((1*g a-a*deriv g a)/(g a)^2)=1-deriv g a
    rw [hga]
    field_simp [ha0] <;> ring
  rw [dist_eq_norm]
  change ‖a*deriv f a-1‖<e
  rw [hform,show (1:ℂ)-deriv g a-1= -(deriv g a) by ring,norm_neg]
  exact (hn a (mem_closedBall_zero_iff.mpr ha.1.le)).trans_lt (by linarith)

/-- Uniform inner-scale convergence on every compact set, with the
    original physical domain condition included. -/
theorem extreme_inner_profile (S : ExtremeSequence) (K : Set ℂ)
    (hK : IsCompact K) (e : ℝ) (he : 0<e) :
    ∀ᶠ n in atTop, ∀ w∈K, S.a n*w∈disk ∧ ‖S.f n (S.a n*w)-w‖<e := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn : ContinuousOn (id : ℂ → ℂ) K)
  let M := max C 1
  have hM : 1≤M := le_max_right _ _
  have hMp : 0<M := one_pos.trans_le hM
  have hMb (w : ℂ) (hw : w∈K) : ‖w‖≤M := (hC w hw).trans (le_max_left _ _)
  let t := min (1/(4*(M+1))) (e/(4*(M+1)^2))
  have ht : 0<t := lt_min (by positivity) (by positivity)
  have ht1 : t*(M+1)≤1/4 := by
    have hh : t≤1/(4*(M+1)) := min_le_left _ _
    have hb := (le_div_iff₀ (show 0<4*(M+1) by positivity)).mp hh
    nlinarith only [hb]
  have ht2 : t*(M+1)^2≤e/4 := by
    have hh : t≤e/(4*(M+1)^2) := min_le_right _ _
    have hb := (le_div_iff₀ (show 0<4*(M+1)^2 by positivity)).mp hh
    nlinarith only [hb]
  let r := 1/(4*M)
  have hr : 0<r := by positivity
  have hr2 : r≤1/4 := (div_le_iff₀ (by positivity : 0<4*M)).mpr (by linarith)
  filter_upwards [extreme_reciprocal_lipschitz S t ht,
    extreme_ordered_escape S r hr (hr2.trans_lt (by norm_num))] with n hn ha
  intro w hw
  let a := S.a n
  let g := reciprocalFactor (S.f n)
  have ha0 := extreme_inner_nonzero S n
  have haB : a∈closedBall (0:ℂ) (1/2) :=
    mem_closedBall_zero_iff.mpr (ha.1.le.trans (hr2.trans (by norm_num)))
  have haz : ‖a*w‖≤1/4 := by
    rw [norm_mul]
    have hh := mul_le_mul ha.1.le (hMb w hw) (norm_nonneg _) hr.le
    have heq : r*M=1/4 := by dsimp [r]; field_simp [hMp.ne']
    linarith only [hh,heq]
  have hzB : a*w∈closedBall (0:ℂ) (1/2) :=
    mem_closedBall_zero_iff.mpr (haz.trans (by norm_num))
  have hzU : a*w∈disk := haz.trans_lt (by norm_num)
  refine ⟨hzU,?_⟩
  obtain ⟨_,hnz,hEq,_⟩ := reciprocal_factor_properties (S.f n) (S.admissible n).1
  have h := hn (a*w) hzB a haB
  change ‖g (a*w)-g a‖≤t*‖a*w-a‖ at h
  have hga : g a=a := extreme_reciprocal_at_inner S n
  rw [hga,show a*w-a=a*(w-1) by ring,norm_mul] at h
  have hdiff : ‖g (a*w)-a‖≤t*‖a‖*(M+1) := by
    have hh := norm_sub_le w (1:ℂ)
    rw [norm_one] at hh
    have hww : ‖w-1‖≤M+1 := hh.trans (add_le_add (hMb w hw) le_rfl)
    have hh' := mul_le_mul_of_nonneg_left hww
      (mul_nonneg ht.le (norm_nonneg a))
    exact (by simpa only [mul_assoc] using h : ‖g (a*w)-a‖≤t*‖a‖*‖w-1‖).trans hh'
  have hab : 0<‖a‖ := norm_pos_iff.mpr ha0
  have hgB : ‖a‖/2≤‖g (a*w)‖ := by
    have htri := norm_sub_norm_le a (g (a*w))
    rw [norm_sub_rev] at htri
    have hh := mul_le_mul_of_nonneg_right ht1 hab.le
    nlinarith only [htri,hdiff,hh,hab]
  have hgp : 0<‖g (a*w)‖ := (half_pos hab).trans_le hgB
  rw [hEq _ hzU]
  have hgnz : g (a*w) ≠ 0 := hnz _ hzU
  have heq : a*w/g (a*w)-w = w*(a-g (a*w))/g (a*w) := by
    apply (eq_div_iff hgnz).mpr
    rw [sub_mul,div_mul_cancel₀ _ hgnz]
    ring
  rw [heq,norm_div,norm_mul,norm_sub_rev]
  apply (div_lt_iff₀ hgp).mpr
  have hmul := mul_le_mul (hMb w hw) hdiff (norm_nonneg _) (zero_le_one.trans hM)
  have hMt : M*t*(M+1)≤e/4 := by
    have hh := mul_le_mul_of_nonneg_right (show M≤M+1 by linarith) (mul_nonneg ht.le (by positivity : 0≤M+1))
    nlinarith only [hh,ht2]
  have hb := mul_le_mul_of_nonneg_right hMt hab.le
  have hb' := mul_le_mul_of_nonneg_left hgB he.le
  nlinarith only [hmul,hb,hb',mul_pos he hab]

end Goldberg1bPortable

#print axioms Goldberg1bPortable.extreme_reciprocal_deriv_small
#print axioms Goldberg1bPortable.extreme_reciprocal_lipschitz
#print axioms Goldberg1bPortable.extreme_inner_derivative_scale
#print axioms Goldberg1bPortable.extreme_inner_one_derivative
#print axioms Goldberg1bPortable.extreme_inner_profile
