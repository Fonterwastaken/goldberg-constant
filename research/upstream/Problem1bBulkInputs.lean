import Problem1bRigidityCore
import Problem1bBulkUnique
import NoWanderingDomains.NormalFamilies.Montel

namespace Goldberg1bPortable
open Filter Set Metric Complex NoWanderingDomains
open scoped Topology
set_option maxHeartbeats 1500000

def LogFactor (S : ExtremeSequence) (H : ℕ → ℂ → ℂ) : Prop :=
  (∀ n, DifferentiableOn ℂ (H n) disk) ∧
  (∀ n z, z∈disk → S.f n z=z*Complex.exp (H n z)) ∧
  (∀ n, Complex.exp (H n 0)=deriv (S.f n) 0)

noncomputable def normalizedLog (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (n : ℕ) (z : ℂ) : ℂ :=
  (H n z-((H n 0).im:ℂ)*Complex.I)/(S.L n:ℂ)

theorem extreme_log_factor_exists (S : ExtremeSequence) :
    ∃ H, LogFactor S H := by
  classical
  have he (n : ℕ) : ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H disk ∧
      (∀ z∈disk, Complex.exp (H z)=factor (S.f n) z) := by
    obtain ⟨hd,hn,_,_⟩ := simple_zero_factorization (S.f n) (S.admissible n).1
    rw [disk_eq_ball] at hd hn ⊢
    exact exists_log_of_ball_of_ne_zero hd hn
  choose H hHd hHe using he
  refine ⟨H,hHd,?_,?_⟩
  · intro n z hz
    obtain ⟨_,_,hEq,_⟩ := simple_zero_factorization (S.f n) (S.admissible n).1
    rw [hHe n z hz]
    exact hEq z hz
  · intro n
    obtain ⟨_,_,_,h0⟩ := simple_zero_factorization (S.f n) (S.admissible n).1
    rw [hHe n 0 (by simp [disk]),h0]

theorem logFactor_exp_eq_factor (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (n : ℕ) (z : ℂ) (hz : z∈disk) :
    Complex.exp (H n z)=factor (S.f n) z := by
  obtain ⟨_,_,hEq,h0⟩ := simple_zero_factorization (S.f n) (S.admissible n).1
  by_cases h : z=0
  · rw [h,hH.2.2 n,h0]
  · exact mul_left_cancel₀ h ((hH.2.1 n z hz).symm.trans (hEq z hz))

theorem logFactor_re (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (n : ℕ) (z : ℂ) (hz : z∈disk) :
    (H n z).re=Real.log ‖factor (S.f n) z‖ := by
  rw [← logFactor_exp_eq_factor S H hH n z hz,Complex.norm_exp,Real.log_exp]

theorem normalizedLog_holomorphic (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (n : ℕ) :
    DifferentiableOn ℂ (normalizedLog S H n) disk :=
  ((hH.1 n).sub_const _).div_const _

theorem normalizedLog_zero (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (n : ℕ) (hn : S.L n≠0) : normalizedLog S H n 0=1 := by
  have hr : (H n 0).re=S.L n := by
    have hh := congrArg norm (hH.2.2 n)
    rw [Complex.norm_exp] at hh
    change (H n 0).re=Real.log ‖deriv (S.f n) 0‖
    rw [← hh,Real.log_exp]
  have he : H n 0-((H n 0).im:ℂ)*Complex.I=(S.L n:ℂ) := by
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,hr]
  unfold normalizedLog
  rw [he,div_self (by exact_mod_cast hn)]

theorem normalizedLog_re (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (n : ℕ) (z : ℂ) :
    (normalizedLog S H n z).re=(H n z).re/S.L n := by
  unfold normalizedLog
  rw [Complex.div_ofReal_re]
  simp [Complex.sub_re,Complex.mul_re]

theorem normalizedLog_positive (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (R : ℝ) (hR : 0<R) (hR1 : R<1) :
    ∀ᶠ n in atTop, 0<S.L n ∧ ∀ z∈closedBall (0:ℂ) R,
      0<(normalizedLog S H n z).re := by
  obtain ⟨D,hD,hsmall⟩ := admissible_global_smallness R (1/2) hR hR1 (by norm_num)
  filter_upwards [(Filter.tendsto_atTop.mp (extreme_log_diverges S)) 1,
    (Filter.tendsto_atTop.mp (extreme_deriv_diverges S)) (D+1)] with n hLn hn
  have hL : 0<S.L n := by linarith
  refine ⟨hL,?_⟩
  intro z hz
  have hzU : z∈disk := (mem_closedBall_zero_iff.mp hz).trans_lt hR1
  have hh := hsmall (S.f n) (S.admissible n).1 (by linarith) z hz
  obtain ⟨_,hfn,_,_⟩ := simple_zero_factorization (S.f n) (S.admissible n).1
  change ‖(factor (S.f n) z)⁻¹‖≤1/2 at hh
  rw [norm_inv,← one_div] at hh
  have hnorm := (div_le_iff₀ (norm_pos_iff.mpr (hfn z hzU))).mp hh
  rw [normalizedLog_re,logFactor_re S H hH n z hzU]
  exact div_pos (Real.log_pos (by linarith)) hL

theorem extreme_delta_log_limit (S : ExtremeSequence) :
    Tendsto (fun n => S.delta n*S.L n) atTop (𝓝 (Real.pi^2)) := by
  have hh := (extreme_delta_ratio S).mul S.optimal
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards with n
  change S.delta n/(1-S.r n)*((1-S.r n)*S.L n)=S.delta n*S.L n
  field_simp [sub_ne_zero.mpr (S.r_lt_one n).ne'] <;> ring

/-- The actual ray bound, prior to letting the inner cutoff c decrease
    to zero. This uses the already verified diameter inequality. -/
theorem normalizedLog_ray_cutoff (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (c x e : ℝ) (hc : 0<c) (hcx : c<x) (hx : x<1) (he : 0<e) :
    ∀ᶠ n in atTop, (normalizedLog S H n (x:ℂ)).re≤(1-c)*(1-x)/(2*(x-c))+e := by
  obtain ⟨C,hC,hCb⟩ := goldberg_global_q_bound
  let K := Real.pi^2
  let A := (1-c)*(1-x)/(2*(x-c))
  let E := K/2+C-Real.log x
  have hK : 0<K := by dsimp [K]; positivity
  have hδ : Tendsto S.delta atTop (𝓝 0) := by
    change Tendsto (fun n => 1-‖S.b n‖) atTop (𝓝 0)
    simpa only [sub_self] using (tendsto_const_nhds (x:=(1:ℝ))).sub (extreme_outer_norm_tends_one S)
  have hdiff : Tendsto (fun n => (S.delta n*S.L n)*(A+e)-(K*A+S.delta n*E))
      atTop (𝓝 (K*e)) := by
    have h := ((extreme_delta_log_limit S).mul (tendsto_const_nhds (x:=A+e))).sub
      ((tendsto_const_nhds (x:=K*A)).add (hδ.mul (tendsto_const_nhds (x:=E))))
    convert h using 1 <;> simp [K] <;> ring
  have hpos := (tendsto_order.mp hdiff).1 0 (mul_pos hK he)
  filter_upwards [hpos,extreme_ordered_escape S c hc (hcx.trans hx),
    extreme_ordered_escape S x (hc.trans hcx) hx,
    (Filter.tendsto_atTop.mp (extreme_log_diverges S)) 1] with n hn hca hxb hLn
  let f := S.f n
  let s := ‖S.b n‖
  let L := S.L n
  have hL : 0<L := by linarith
  have hs : s<1 := S.b_mem n
  have hsδ : 0<1-s := sub_pos.mpr hs
  have hhol : DifferentiableOn ℂ f (ball (0:ℂ) 1) := by rw [← disk_eq_ball]; exact (S.admissible n).1.1
  have hzero : ∀ z∈ball (0:ℂ) 1, f z=0 → z=0 := by
    rw [← disk_eq_ball]; exact (S.admissible n).1.2.2.2.2.1
  have h1 : f (1*(s:ℂ))=1 := by rw [one_mul,← S.rotated n]; exact S.b_one n
  have hex : ∀ z∈ball (0:ℂ) 1, c<‖z‖ → f z=1 → z=1*(s:ℂ) := by
    intro z hz hcz hz1
    rcases S.exhaust n z (by rwa [disk_eq_ball]) hz1 with h|h
    · rw [h] at hcz; linarith [hca.1]
    · rw [h,one_mul]; exact S.rotated n
  have hd := goldberg_diameter_log_bound C c x s hCb hc hcx hxb.2 hs 1 (by norm_num) f hhol hzero h1 hex
  simp only [one_mul] at hd
  have hxU : (x:ℂ)∈disk := by simpa [disk,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc.trans hcx)] using hx
  have hfLog : Real.log ‖f (x:ℂ)‖=Real.log x+(H n (x:ℂ)).re := by
    change Real.log ‖S.f n (x:ℂ)‖=_
    rw [hH.2.1 n _ hxU,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc.trans hcx),
      Real.log_mul (hc.trans hcx).ne' (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)),Complex.norm_exp,Real.log_exp]
  have hnorm : (H n (x:ℂ)).re=L*(normalizedLog S H n (x:ℂ)).re := by
    rw [normalizedLog_re]
    change (H n (x:ℂ)).re = S.L n*((H n (x:ℂ)).re/S.L n)
    field_simp [show S.L n≠0 from hL.ne']
  have hsbound : (s-c)*(1-x)/(x-c)≤(1-c)*(1-x)/(x-c) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hx.le)) (sub_nonneg.mpr hcx.le)
  have hmul := mul_le_mul_of_nonneg_left hsbound (show 0≤K/2 by positivity)
  change (1-s)*Real.log ‖f (x:ℂ)‖≤K*((s-c)*(1-x)/(x-c)+(1-s))/2+(1-s)*C at hd
  rw [hfLog,hnorm] at hd
  have hAb : K*A=K/2*((1-c)*(1-x)/(x-c)) := by dsimp only [A]; field_simp [hcx.ne'] <;> ring
  have hineq : (1-s)*L*(normalizedLog S H n (x:ℂ)).re≤K*A+(1-s)*E := by
    rw [hAb]
    dsimp only [E]
    linarith only [hd,hmul]
  change 0<(1-s)*L*(A+e)-(K*A+(1-s)*E) at hn
  exact le_of_lt ((lt_of_mul_lt_mul_left (hineq.trans_lt (sub_pos.mp hn)) (mul_nonneg hsδ.le hL.le)))

end Goldberg1bPortable

#print axioms Goldberg1bPortable.extreme_log_factor_exists
#print axioms Goldberg1bPortable.normalizedLog_zero
#print axioms Goldberg1bPortable.normalizedLog_positive
#print axioms Goldberg1bPortable.extreme_delta_log_limit
#print axioms Goldberg1bPortable.normalizedLog_ray_cutoff
