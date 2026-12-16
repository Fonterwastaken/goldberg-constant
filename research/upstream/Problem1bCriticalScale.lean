import Problem1bCriticalCore

namespace Goldberg1bPortable
open Filter Set Metric Complex
open scoped Topology
set_option maxHeartbeats 1500000

noncomputable def criticalExponent (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (n : ℕ) (w : ℂ) : ℂ :=
  (S.L n:ℂ)*(normalizedLog S H n (w/(S.L n:ℂ))-1)

noncomputable def criticalScaled (S : ExtremeSequence) (n : ℕ) (w : ℂ) : ℂ :=
  (S.L n:ℂ)*S.f n (w/(S.L n:ℂ))/deriv (S.f n) 0

noncomputable def criticalLimit (w : ℂ) : ℂ := w*Complex.exp (-2*w)

theorem extreme_scaled_domain (S : ExtremeSequence) (K : Set ℂ) (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ w∈K, w/(S.L n:ℂ)∈disk := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (id : ℂ → ℂ) K)
  filter_upwards [(Filter.tendsto_atTop.mp (extreme_log_diverges S)) (max C 1+1)] with n hn
  have hp : 0 < S.L n := by linarith [le_max_right C 1]
  intro w hw
  change ‖w/(S.L n:ℂ)‖ < 1
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_lt_one hp]
  exact ((hC w hw).trans (le_max_left C 1)).trans_lt (by linarith)

theorem extreme_bulk_derivative_near_zero (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (e : ℝ) (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n in atTop,
      ∀ z∈closedBall (0:ℂ) r, ‖deriv (normalizedLog S H n) z+2‖≤e := by
  have h0U : (0:ℂ)∈disk := by simp [disk]
  have hder0 : deriv bulkLimit 0= -2 := by rw [(bulkLimit_derivative 0 h0U).deriv]; norm_num
  have hd : DifferentiableOn ℂ bulkLimit disk := by
    intro z hz
    exact (bulkLimit_derivative z hz).differentiableAt.differentiableWithinAt
  have hcont : ContinuousAt (deriv bulkLimit) 0 :=
    (hd.analyticAt (disk_open.mem_nhds h0U)).deriv.continuousAt
  obtain ⟨d,hdpos,hdb⟩ := Metric.continuousAt_iff.mp hcont (e/2) (half_pos he)
  let r := min (1/2:ℝ) (d/2)
  have hr : 0 < r := lt_min (by norm_num) (half_pos hdpos)
  have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hrd : r < d := (min_le_right _ _).trans_lt (by linarith)
  have hsub : closedBall (0:ℂ) r⊆disk :=
    fun z hz => (mem_closedBall_zero_iff.mp hz).trans_lt hr1
  have hconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact disk_open).mp
    (extreme_bulk_derivative_limit S H hH) _ hsub (isCompact_closedBall _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  refine ⟨r,hr,hr1,?_⟩
  filter_upwards [hconv (e/2) (half_pos he)] with n hn
  intro z hz
  have h1 : ‖deriv bulkLimit z+2‖ < e/2 := by
    have hh := hdb (show dist z 0 < d from (mem_closedBall.mp hz).trans_lt hrd)
    simpa [dist_eq_norm,hder0,sub_neg_eq_add] using hh
  have h2 : ‖deriv (normalizedLog S H n) z-deriv bulkLimit z‖ < e/2 := by
    simpa [dist_eq_norm,norm_sub_rev] using hn z hz
  have ht := norm_add_le (deriv (normalizedLog S H n) z-deriv bulkLimit z)
    (deriv bulkLimit z+2)
  rw [show deriv (normalizedLog S H n) z-deriv bulkLimit z+(deriv bulkLimit z+2)
    =deriv (normalizedLog S H n) z+2 by ring] at ht
  linarith

/-- Uniform first-order expansion on the shrinking spatial scale. -/
theorem criticalExponent_limit (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) :
    TendstoLocallyUniformlyOn (criticalExponent S H) (fun w => -2*w) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (id : ℂ → ℂ) K)
  let M := max C 1
  have hM : 0 < M := one_pos.trans_le (le_max_right _ _)
  let η := e/(2*M)
  have hη : 0 < η := div_pos he (by positivity)
  obtain ⟨r,hr,hr1,h⟩ := extreme_bulk_derivative_near_zero S H hH η hη
  filter_upwards [h,(Filter.tendsto_atTop.mp (extreme_log_diverges S)) (M/r+1)] with n hn hLn
  have hL : 0 < S.L n := by linarith [div_pos hM hr]
  have hLC : (S.L n:ℂ)≠0 := by exact_mod_cast hL.ne'
  let F : ℂ → ℂ := fun z => normalizedLog S H n z+2*z
  have hF0 : F 0=1 := by simp [F,normalizedLog_zero S H hH n hL.ne']
  have hsub : closedBall (0:ℂ) r⊆disk :=
    fun z hz => (mem_closedBall_zero_iff.mp hz).trans_lt hr1
  have hFd (z : ℂ) (hz : z∈closedBall (0:ℂ) r) :
      HasDerivAt F (deriv (normalizedLog S H n) z+2) z := by
    have ha := ((normalizedLog_holomorphic S H hH n).differentiableAt
      (disk_open.mem_nhds (hsub hz))).hasDerivAt
    have hb := (hasDerivAt_id z).const_mul (2:ℂ)
    simpa [F] using ha.fun_add hb
  intro w hw
  have hwM : ‖w‖≤M := (hC w hw).trans (le_max_left _ _)
  have hwr : w/(S.L n:ℂ)∈closedBall (0:ℂ) r := by
    rw [mem_closedBall_zero_iff,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
    apply (div_le_iff₀ hL).mpr
    have hh := (div_le_iff₀ hr).mp (show M/r≤S.L n by linarith)
    nlinarith only [hwM,hh]
  have hb := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hFd z hz).differentiableAt)
    (fun z hz => by rw [(hFd z hz).deriv]; exact hn z hz)
    (mem_closedBall_self hr.le) hwr
  rw [hF0,sub_zero] at hb
  have heq : criticalExponent S H n w-(-2*w) =
      (S.L n:ℂ)*(F (w/(S.L n:ℂ))-1) := by
    unfold criticalExponent F
    field_simp [hLC] <;> ring
  rw [dist_comm,dist_eq_norm,heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
  have hh := mul_le_mul_of_nonneg_left hb hL.le
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL] at hh
  have hEq : S.L n*(η*(‖w‖/S.L n))=η*‖w‖ := by field_simp [hL.ne'] <;> ring
  rw [hEq] at hh
  have hb' := mul_le_mul_of_nonneg_left hwM hη.le
  have hηM : η*M=e/2 := by dsimp [η]; field_simp [hM.ne']
  linarith only [hh,hb',hηM,he]

/-- Continuous composition on compact subsets with the limit's image
    contained in the open domain of the outer function. -/
theorem continuous_comp_local_limit {F : ℕ → ℂ → ℂ} {g T : ℂ → ℂ}
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hT : ContinuousOn T V) (hg : ContinuousOn g U) (hmap : MapsTo g U V)
    (h : TendstoLocallyUniformlyOn F g atTop U) :
    TendstoLocallyUniformlyOn (fun n z => T (F n z)) (fun z => T (g z)) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at h ⊢
  intro K hKU hK
  have hGK : IsCompact (g '' K) := hK.image_of_continuousOn (hg.mono hKU)
  have hGV : g '' K⊆V := image_subset_iff.mpr (fun z hz => hmap (hKU hz))
  obtain ⟨d,hd,hsub⟩ := hGK.exists_cthickening_subset_open hV hGV
  have huc : UniformContinuousOn T (cthickening d (g '' K)) :=
    hGK.cthickening.uniformContinuousOn_of_continuous (hT.mono hsub)
  have hu := h K hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro e he
  obtain ⟨d',hd',h⟩ := Metric.uniformContinuousOn_iff.mp huc e he
  filter_upwards [hu (min d d') (lt_min hd hd')] with n hn z hz
  have hz1 := hn z hz
  have hgmem := self_subset_cthickening d (mem_image_of_mem g hz)
  have hFmem := mem_cthickening_of_dist_le (F n z) (g z) d _
    (mem_image_of_mem g hz) (by rw [dist_comm]; exact (hz1.trans_le (min_le_left _ _)).le)
  exact h _ hgmem _ hFmem (hz1.trans_le (min_le_right _ _))

theorem criticalScaled_limit (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) :
    TendstoLocallyUniformlyOn (criticalScaled S) criticalLimit atTop Set.univ := by
  have hE := continuous_comp_local_limit isOpen_univ isOpen_univ
    Complex.continuous_exp.continuousOn
    (by fun_prop : ContinuousOn (fun w : ℂ => -2*w) Set.univ)
    (by simp : MapsTo (fun w : ℂ => -2*w) Set.univ Set.univ)
    (criticalExponent_limit S H hH)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at hE ⊢
  intro K _ hK
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (id : ℂ → ℂ) K)
  let M := max C 1
  have hM : 0 < M := one_pos.trans_le (le_max_right _ _)
  have hu := hE K (subset_univ _) hK
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro e he
  filter_upwards [hu (e/(2*M)) (div_pos he (by positivity)),
    extreme_scaled_domain S K hK,
    (Filter.tendsto_atTop.mp (extreme_log_diverges S)) 1] with n hn hdom hLn z hz
  have hL : S.L n≠0 := by linarith
  rw [dist_eq_norm,criticalScaled,extreme_scaled_identity S H hH n z hL (hdom z hz)]
  change ‖z*Complex.exp (-2*z)-z*Complex.exp (criticalExponent S H n z)‖ < e
  rw [← mul_sub,norm_mul]
  have hdiff : ‖Complex.exp (-2*z)-Complex.exp (criticalExponent S H n z)‖ < e/(2*M) := by
    simpa [dist_eq_norm] using hn z hz
  have hzM : ‖z‖≤M := (hC z hz).trans (le_max_left _ _)
  have hh := mul_le_mul hzM hdiff.le (norm_nonneg _) hM.le
  have heq : M*(e/(2*M))=e/2 := by field_simp [hM.ne'] <;> ring
  linarith only [hh,heq,he]

end Goldberg1bPortable

#print axioms Goldberg1bPortable.extreme_scaled_domain
#print axioms Goldberg1bPortable.extreme_bulk_derivative_near_zero
#print axioms Goldberg1bPortable.criticalExponent_limit
#print axioms Goldberg1bPortable.continuous_comp_local_limit
#print axioms Goldberg1bPortable.criticalScaled_limit
