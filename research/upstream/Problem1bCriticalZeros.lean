import Problem1bCriticalScale

namespace Goldberg1bPortable
open Filter Set Metric Complex Goldberg1bStableZero
open scoped Topology
set_option maxHeartbeats 1500000

theorem criticalScaled_hasDerivAt (S : ExtremeSequence) (n : ℕ) (w : ℂ)
    (hL : S.L n≠0) (hw : w/(S.L n:ℂ)∈disk) :
    HasDerivAt (criticalScaled S n)
      (deriv (S.f n) (w/(S.L n:ℂ))/deriv (S.f n) 0) w := by
  have hLC : (S.L n:ℂ)≠0 := by exact_mod_cast hL
  have hf := ((S.admissible n).1.1.differentiableAt (disk_open.mem_nhds hw)).hasDerivAt
  have hW : HasDerivAt (fun z : ℂ => z/(S.L n:ℂ)) (1/(S.L n:ℂ)) w :=
    (hasDerivAt_id w).div_const _
  have h := ((hf.comp w hW).const_mul (S.L n:ℂ)).div_const (deriv (S.f n) 0)
  convert h using 1 <;> simp only [criticalScaled,Function.comp_def,id_eq]
  field_simp [hLC] <;> ring

theorem criticalScaled_deriv2 (S : ExtremeSequence) (n : ℕ) (w : ℂ)
    (hL : S.L n≠0) (hw : w/(S.L n:ℂ)∈disk) :
    deriv (deriv (criticalScaled S n)) w =
      deriv (deriv (S.f n)) (w/(S.L n:ℂ))/((S.L n:ℂ)*deriv (S.f n) 0) := by
  have hLC : (S.L n:ℂ)≠0 := by exact_mod_cast hL
  have hf := (((S.admissible n).1.1.deriv disk_open).differentiableAt
    (disk_open.mem_nhds hw)).hasDerivAt
  have hW : HasDerivAt (fun z : ℂ => z/(S.L n:ℂ)) (1/(S.L n:ℂ)) w :=
    (hasDerivAt_id w).div_const _
  have h := (hf.comp w hW).div_const (deriv (S.f n) 0)
  have he : (fun z : ℂ => deriv (S.f n) (z/(S.L n:ℂ))/deriv (S.f n) 0)
      =ᶠ[𝓝 w] deriv (criticalScaled S n) := by
    have hc : ContinuousAt (fun z : ℂ => z/(S.L n:ℂ)) w := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (disk_open.mem_nhds hw)] with z hz
    exact (criticalScaled_hasDerivAt S n z hL hz).deriv.symm
  have hh := h.congr_of_eventuallyEq he
  rw [hh.deriv]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
  ring

theorem criticalScaled_eventual_holomorphic (S : ExtremeSequence) (R : ℝ) :
    ∀ᶠ n in atTop, DifferentiableOn ℂ (criticalScaled S n) (ball (0:ℂ) R) := by
  filter_upwards [extreme_scaled_domain S (closedBall (0:ℂ) R) (isCompact_closedBall _ _),
    (Filter.tendsto_atTop.mp (extreme_log_diverges S)) 1] with n hn hL
  intro w hw
  exact (criticalScaled_hasDerivAt S n w (by linarith) (hn w (ball_subset_closedBall hw))).differentiableAt.differentiableWithinAt

theorem criticalLimit_hasDerivAt (w : ℂ) :
    HasDerivAt criticalLimit (Complex.exp (-2*w)*(1-2*w)) w := by
  have h := (hasDerivAt_id w).mul (((hasDerivAt_id w).const_mul (-2:ℂ)).cexp)
  convert h using 1 <;> simp [criticalLimit] <;> ring

theorem criticalLimit_deriv_zero_iff (w : ℂ) :
    deriv criticalLimit w=0 ↔ w=1/2 := by
  rw [(criticalLimit_hasDerivAt w).deriv,mul_eq_zero,or_iff_right (Complex.exp_ne_zero _)]
  constructor <;> intro h <;> linear_combination -h/2

theorem criticalLimit_deriv_simple :
    deriv (deriv criticalLimit) (1/2)≠0 := by
  have he : deriv criticalLimit = fun w => Complex.exp (-2*w)*(1-2*w) := by
    funext w
    exact (criticalLimit_hasDerivAt w).deriv
  rw [he]
  have h := (((hasDerivAt_id (1/2:ℂ)).const_mul (-2:ℂ)).cexp).mul
    (((hasDerivAt_id (1/2:ℂ)).const_mul (2:ℂ)).const_sub 1)
  rw [h.deriv]
  simp only [id_eq]
  norm_num
  exact mul_ne_zero (Complex.exp_ne_zero _) (by norm_num)

/-- A unique simple limiting zero on a compact disk persists uniquely
    throughout that disk, not only in a local neighborhood. -/
theorem eventual_unique_critical_scaled (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (e : ℝ) (he : 0 < e) :
    ∀ᶠ n in atTop, ∃ w : ℂ, ‖w‖≤4 ∧ ‖w-(1/2:ℂ)‖<e ∧
      deriv (criticalScaled S n) w=0 ∧ deriv (deriv (criticalScaled S n)) w≠0 ∧
      ∀ z∈closedBall (0:ℂ) 4, deriv (criticalScaled S n) z=0 → z=w := by
  let U := ball (0:ℂ) 6
  have hU : IsOpen U := isOpen_ball
  have hc : (1/2:ℂ)∈U := by norm_num [U,mem_ball_zero_iff]
  have hhol := criticalScaled_eventual_holomorphic S 6
  have hconv := ((criticalScaled_limit S H hH).mono (subset_univ U)).deriv hhol hU
  have hh := hhol.mono (fun n hn => hn.deriv hU)
  obtain ⟨d,hd,hde,hdU,hstable⟩ := eventual_simple_zero hU hconv hh
    (1/2:ℂ) hc ((criticalLimit_deriv_zero_iff _).mpr rfl) criticalLimit_deriv_simple
    (min e 1) (lt_min he one_pos)
  let K := closedBall (0:ℂ) 4 \ ball (1/2:ℂ) d
  have hK : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_closedBall.inter isOpen_ball.isClosed_compl) (fun w hw => hw.1)
  have hKU : K⊆U := fun z hz => (closedBall_subset_ball (by norm_num : (4:ℝ)<6)) hz.1
  have hsep : ∃ m : ℝ, 0 < m ∧ ∀ z∈K, m≤‖deriv criticalLimit z‖ := by
    rcases K.eq_empty_or_nonempty with hE|hN
    · exact ⟨1,one_pos,by simp [hE]⟩
    have hcont : ContinuousOn (fun z => ‖deriv criticalLimit z‖) K := by
      have he : deriv criticalLimit = fun w => Complex.exp (-2*w)*(1-2*w) := by
        funext w; exact (criticalLimit_hasDerivAt w).deriv
      rw [he]
      fun_prop
    obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hN hcont
    refine ⟨‖deriv criticalLimit z‖,norm_pos_iff.mpr ?_,hmin⟩
    intro hz0
    exact hz.2 ((criticalLimit_deriv_zero_iff z).mp hz0 ▸ mem_ball_self hd)
  obtain ⟨m,hm,hmK⟩ := hsep
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv K hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at hu
  filter_upwards [hstable,hu m hm] with n hn huni
  obtain ⟨w,hw,hw0,hwd,hwuniq⟩ := hn
  have hwdist : ‖w-(1/2:ℂ)‖<d := by simpa [mem_ball,dist_eq_norm] using hw
  have hwb : ‖w‖≤4 := by
    have hh := norm_sub_norm_le w (1/2:ℂ)
    have hnorm : ‖(1/2:ℂ)‖=1/2 := by norm_num
    rw [hnorm] at hh
    linarith [hde.trans_le (min_le_right e 1)]
  refine ⟨w,hwb,hwdist.trans (hde.trans_le (min_le_left _ _)),hw0,hwd,?_⟩
  intro z hz hz0
  have hzball : z∈ball (1/2:ℂ) d := by
    by_contra hb
    have hzK : z∈K := ⟨hz,hb⟩
    have hh := huni z hzK
    rw [hz0,dist_zero_right] at hh
    exact (not_lt_of_ge (hmK z hzK)) hh
  exact hwuniq z (ball_subset_closedBall hzball) hz0

end Goldberg1bPortable

#print axioms Goldberg1bPortable.criticalScaled_hasDerivAt
#print axioms Goldberg1bPortable.criticalScaled_deriv2
#print axioms Goldberg1bPortable.criticalLimit_deriv_zero_iff
#print axioms Goldberg1bPortable.criticalLimit_deriv_simple
#print axioms Goldberg1bPortable.eventual_unique_critical_scaled
