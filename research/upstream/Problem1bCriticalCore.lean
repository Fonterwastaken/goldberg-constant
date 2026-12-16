import Problem1bBulkConvergence
import Problem1bStableZero
import Problem1bInnerRigidity

/- Exact critical equation and uniform localization. The only analytic
   convergence premise in the reusable localization lemma is the bulk
   derivative convergence, which follows from the actual bulk theorem. -/
namespace Goldberg1bPortable
open Filter Set Metric Complex
open scoped Topology
set_option maxHeartbeats 1500000

theorem normalizedLog_deriv (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (n : ℕ) (z : ℂ) (hz : z∈disk) :
    deriv (normalizedLog S H n) z = deriv (H n) z/(S.L n:ℂ) := by
  have hd := ((hH.1 n).differentiableAt (disk_open.mem_nhds hz)).hasDerivAt
  exact ((hd.sub_const _).div_const _).deriv

theorem extreme_critical_derivative (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (n : ℕ) (z : ℂ) (hz : z∈disk) :
    deriv (S.f n) z = Complex.exp (H n z)*(1+z*deriv (H n) z) := by
  have hd := ((hH.1 n).differentiableAt (disk_open.mem_nhds hz)).hasDerivAt
  have h := (hasDerivAt_id z).mul hd.cexp
  have he : (fun w : ℂ => w*Complex.exp (H n w)) =ᶠ[𝓝 z] S.f n := by
    filter_upwards [disk_open.mem_nhds hz] with w hw
    exact (hH.2.1 n w hw).symm
  have hh := h.congr_of_eventuallyEq he.symm
  rw [hh.deriv]
  simp only [id_eq,one_mul]
  ring

theorem extreme_critical_eq (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (n : ℕ) (z : ℂ) (hz : z∈disk) (hL : S.L n≠0) :
    deriv (S.f n) z=0 ↔
      1+z*(S.L n:ℂ)*deriv (normalizedLog S H n) z=0 := by
  rw [extreme_critical_derivative S H hH n z hz,normalizedLog_deriv S H hH n z hz]
  have hLC : (S.L n:ℂ)≠0 := by exact_mod_cast hL
  have he : z*(S.L n:ℂ)*(deriv (H n) z/(S.L n:ℂ))=z*deriv (H n) z := by
    field_simp [hLC]
  rw [he,mul_eq_zero]
  exact or_iff_right (Complex.exp_ne_zero _)

noncomputable def bulkLimit (z : ℂ) : ℂ := (1-z)/(1+z)

theorem bulkLimit_derivative (z : ℂ) (hz : z∈disk) :
    HasDerivAt bulkLimit (-2/(1+z)^2) z := by
  have hden : 1+z≠0 := by
    intro he
    have hh : z= -1 := by linear_combination he
    have hn : ‖z‖ < 1 := hz
    rw [hh,norm_neg,norm_one] at hn
    exact lt_irrefl _ hn
  have h := ((hasDerivAt_id z).const_sub (1:ℂ)).div
    ((hasDerivAt_id z).const_add (1:ℂ)) hden
  change HasDerivAt (fun w : ℂ => (1-w)/(1+w))
    ((-1*(1+z)-(1-z)*1)/(1+z)^2) z at h
  have he : (-1*(1+z)-(1-z)*1:ℂ)= -2 := by ring
  rw [he] at h
  exact h

theorem bulkLimit_deriv_bound (R : ℝ) (hR : 0 < R) (hR1 : R < 1)
    (z : ℂ) (hz : z∈closedBall (0:ℂ) R) :
    1/2≤‖deriv bulkLimit z‖ := by
  have hzn := mem_closedBall_zero_iff.mp hz
  have hzU : z∈disk := hzn.trans_lt hR1
  have hn := norm_add_le (1:ℂ) z
  rw [norm_one] at hn
  have hbound : ‖1+z‖≤2 := by linarith
  have hp : 0 < ‖1+z‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hh : z= -1 := by linear_combination he
    rw [hh,norm_neg,norm_one] at hzn
    linarith
  rw [(bulkLimit_derivative z hzU).deriv,norm_div,norm_pow,norm_neg]
  norm_num
  apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hbound) (show 0≤2+‖1+z‖ by positivity)]

theorem extreme_bulk_derivative_limit (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) :
    TendstoLocallyUniformlyOn (fun n => deriv (normalizedLog S H n))
      (deriv bulkLimit) atTop disk := by
  exact (extreme_bulk_profile S H hH).deriv
    (Eventually.of_forall (normalizedLog_holomorphic S H hH)) disk_open

/-- All critical points on any fixed compact disk are eventually located
    in the single bounded rescaled disk |L_n z|≤4. -/
theorem extreme_critical_localization (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∀ᶠ n in atTop, ∀ z∈closedBall (0:ℂ) R,
      deriv (S.f n) z=0 → ‖(S.L n:ℂ)*z‖≤4 := by
  have hsub : closedBall (0:ℂ) R⊆disk := fun z hz => (mem_closedBall_zero_iff.mp hz).trans_lt hR1
  have hconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact disk_open).mp
    (extreme_bulk_derivative_limit S H hH) _ hsub (isCompact_closedBall _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  filter_upwards [hconv (1/4) (by norm_num),
    (Filter.tendsto_atTop.mp (extreme_log_diverges S)) 1] with n hn hL
  intro z hz hcrit
  have hLp : 0 < S.L n := by linarith
  have hd := hn z hz
  have hd' : ‖deriv bulkLimit z-deriv (normalizedLog S H n) z‖<1/4 := by
    simpa [dist_eq_norm,norm_sub_rev] using hd
  have ht := norm_sub_norm_le (deriv bulkLimit z) (deriv (normalizedLog S H n) z)
  have hlo := bulkLimit_deriv_bound R hR hR1 z hz
  have hder : 1/4≤‖deriv (normalizedLog S H n) z‖ := by linarith
  have he := (extreme_critical_eq S H hH n z (hsub hz) hLp.ne').mp hcrit
  have hp : (S.L n:ℂ)*z*deriv (normalizedLog S H n) z= -1 := by linear_combination he
  have hh := congrArg norm hp
  rw [norm_mul,norm_neg,norm_one] at hh
  have hm := mul_le_mul_of_nonneg_left hder (norm_nonneg ((S.L n:ℂ)*z))
  linarith only [hm,hh]

/-- Exact scaled-function representation, valid wherever w/L_n is in
    the physical disk. This preserves the phase of f'_n(0). -/
theorem extreme_scaled_identity (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (n : ℕ) (w : ℂ) (hL : S.L n≠0)
    (hw : w/(S.L n:ℂ)∈disk) :
    (S.L n:ℂ)*S.f n (w/(S.L n:ℂ))/deriv (S.f n) 0 =
      w*Complex.exp ((S.L n:ℂ)*(normalizedLog S H n (w/(S.L n:ℂ))-1)) := by
  have hLC : (S.L n:ℂ)≠0 := by exact_mod_cast hL
  have h0 := normalizedLog_zero S H hH n hL
  have he : (S.L n:ℂ)*(normalizedLog S H n (w/(S.L n:ℂ))-1) =
      H n (w/(S.L n:ℂ))-H n 0 := by
    have hh := (div_eq_iff hLC).mp h0
    unfold normalizedLog at hh ⊢
    field_simp [hLC] <;> linear_combination hh
  rw [he,Complex.exp_sub,hH.2.1 n _ hw,← hH.2.2 n]
  field_simp [hLC,Complex.exp_ne_zero] <;> ring

end Goldberg1bPortable

#print axioms Goldberg1bPortable.extreme_critical_derivative
#print axioms Goldberg1bPortable.extreme_critical_eq
#print axioms Goldberg1bPortable.bulkLimit_deriv_bound
#print axioms Goldberg1bPortable.extreme_bulk_derivative_limit
#print axioms Goldberg1bPortable.extreme_critical_localization
#print axioms Goldberg1bPortable.extreme_scaled_identity
