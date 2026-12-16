import Problem1bCuspGrowth
import Problem1bAnalytic

/- Concrete lower profile, made from the actual modular function. The
   logarithmic perturbation ensures uniform divergence on the entire
   closed right half-plane, including tangential approaches. -/
namespace Goldberg1bLower
open Set Metric Complex NoWanderingDomains Goldberg1bAnalytic

def closedHalf : Set ℂ := {w | 0 ≤ w.re}
def openHalf : Set ℂ := {w | 0 < w.re}

theorem openHalf_open : IsOpen openHalf := isOpen_lt continuous_const Complex.continuous_re

noncomputable def cayley (T : ℂ) : ℂ := (1-T)/(1+T)

theorem cayley_den {T : ℂ} (hT : 0 < T.re) : 1+T≠0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh
  linarith

theorem cayley_disk {T : ℂ} (hT : 0 < T.re) : ‖cayley T‖ < 1 := by
  have h := goldberg_cayley_norm_lt T hT
  rw [cayley,show (1:ℂ)-T=-(T-1) by ring,neg_div,norm_neg,add_comm]
  exact h

theorem cayley_zero_iff {T : ℂ} (hT : 0 < T.re) : cayley T=0 ↔ T=1 := by
  unfold cayley
  rw [div_eq_zero_iff]
  constructor
  · rintro (h|h)
    · exact (sub_eq_zero.mp h).symm
    · exact False.elim (cayley_den hT h)
  · intro h; left; rw [h]; ring

theorem cayley_derivative {T : ℂ} (hT : 0 < T.re) :
    HasDerivAt cayley (-2/(1+T)^2) T := by
  have h := ((hasDerivAt_id T).const_sub (1:ℂ)).div
    ((hasDerivAt_id T).const_add (1:ℂ)) (cayley_den hT)
  have hnum : -1*(1+T)-(1-T)*1 = (-2:ℂ) := by ring
  change HasDerivAt (fun z : ℂ => (1-z)/(1+z)) ((-1*(1+T)-(1-T)*1)/(1+T)^2) T at h
  rw [hnum] at h
  exact h

theorem perturb_hasDerivAt (β ε : ℝ) (w : ℂ) (hw : 0 ≤ w.re) :
    HasDerivAt (perturb β ε) (1+(ε:ℂ)*(1+w)⁻¹) w := by
  have hslit : 1+w∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hl := (Complex.hasDerivAt_log hslit).comp w ((hasDerivAt_id w).const_add (1:ℂ))
  have hl' : HasDerivAt (fun z : ℂ => Complex.log (1+z)) ((1+w)⁻¹) w := by
    simpa [Function.comp_def] using hl
  have hleft : HasDerivAt (fun z : ℂ => z+(β:ℂ)) 1 w := (hasDerivAt_id w).add_const _
  have hright : HasDerivAt (fun z : ℂ => (ε:ℂ)*Complex.log (1+z)) ((ε:ℂ)*(1+w)⁻¹) w := hl'.const_mul _
  exact hleft.fun_add hright

noncomputable def beta (v : ℝ) : ℝ := (1-v)/2
noncomputable def epsilon (v : ℝ) : ℝ := (1-v)/(2*Real.log (1+v))
noncomputable def T (v : ℝ) : ℂ → ℂ := perturb (beta v) (epsilon v)
noncomputable def J (v : ℝ) (w : ℂ) : ℂ := goldbergCyclicB (cayley (T v w))

theorem beta_pos (v : ℝ) (hv1 : v < 1) : 0 < beta v := by dsimp [beta]; linarith

theorem epsilon_pos (v : ℝ) (hv : 0 < v) (hv1 : v < 1) : 0 < epsilon v :=
  div_pos (sub_pos.mpr hv1) (mul_pos (by norm_num) (Real.log_pos (by linarith)))

theorem T_re_pos (v : ℝ) (hv : 0 < v) (hv1 : v < 1) (w : ℂ) (hw : 0 ≤ w.re) :
    0 < (T v w).re :=
  (beta_pos v hv1).trans_le (perturb_halfplane _ _ (beta_pos v hv1) (epsilon_pos v hv hv1).le w hw)

theorem T_real (v t : ℝ) (ht : 0 ≤ t) :
    T v (t:ℂ) = ((t+beta v+epsilon v*Real.log (1+t):ℝ):ℂ) := by
  unfold T perturb
  have hlog : Complex.log (1+(t:ℂ)) = (Real.log (1+t):ℂ) := by
    have hh := Complex.ofReal_log (show 0 ≤ 1+t by linarith)
    simpa only [Complex.ofReal_add,Complex.ofReal_one] using hh.symm
  rw [hlog]
  push_cast
  ring

theorem T_at_v (v : ℝ) (hv : 0 < v) : T v (v:ℂ)=1 := by
  rw [T_real v v hv.le]
  have hl : Real.log (1+v)≠0 := (Real.log_pos (by linarith)).ne'
  have he : v+beta v+epsilon v*Real.log (1+v)=1 := by
    dsimp [beta,epsilon]; field_simp [hl] <;> ring
  rw [he]; norm_num

theorem T_one_iff (v : ℝ) (hv : 0 < v) (hv1 : v < 1) (w : ℂ) (hw : 0 ≤ w.re) :
    T v w=1 ↔ w=(v:ℂ) := by
  constructor
  · intro h
    have him : (T v w).im=0 := by rw [h]; norm_num
    have hwim := perturb_real_preimage (beta v) (epsilon v) (epsilon_pos v hv hv1).le w him
    have hwEq : w=(w.re:ℂ) := by apply Complex.ext <;> simp [hwim]
    have hreal := T_real v w.re hw
    rw [hwEq,hreal] at h
    have ht : w.re+beta v+epsilon v*Real.log (1+w.re)=1 := by exact_mod_cast h
    have hvEq : v+beta v+epsilon v*Real.log (1+v)=1 := by
      have hh := T_at_v v hv
      rw [T_real v v hv.le] at hh
      exact_mod_cast hh
    rcases lt_trichotomy w.re v with hh|hh|hh
    · have hlog := Real.log_le_log (show 0 < 1+w.re by linarith) (show 1+w.re ≤ 1+v by linarith)
      linarith [mul_le_mul_of_nonneg_left hlog (epsilon_pos v hv hv1).le]
    · rw [hwEq,hh]
    · have hlog := Real.log_le_log (show 0 < 1+v by linarith) (show 1+v ≤ 1+w.re by linarith)
      linarith [mul_le_mul_of_nonneg_left hlog (epsilon_pos v hv hv1).le]
  · rintro rfl
    exact T_at_v v hv

theorem J_holomorphicAt (v : ℝ) (hv : 0 < v) (hv1 : v < 1) (w : ℂ) (hw : 0 ≤ w.re) :
    DifferentiableAt ℂ (J v) w := by
  have hT := T_re_pos v hv hv1 w hw
  have hB := goldberg_cyclicB_holomorphic.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (cayley_disk hT)))
  have hQ := (cayley_derivative hT).differentiableAt
  have hP := (perturb_hasDerivAt (beta v) (epsilon v) w hw).differentiableAt
  exact hB.comp w (hQ.comp w hP)

theorem J_nonzero (v : ℝ) (hv : 0 < v) (hv1 : v < 1) (w : ℂ) (hw : 0 ≤ w.re) : J v w≠0 :=
  goldberg_cyclicB_nonzero (cayley_disk (T_re_pos v hv hv1 w hw))

theorem J_one_iff (v : ℝ) (hv : 0 < v) (hv1 : v < 1) (w : ℂ) (hw : 0 ≤ w.re) :
    J v w=1 ↔ w=(v:ℂ) := by
  have ht := T_re_pos v hv hv1 w hw
  exact (goldberg_cyclicB_one_iff (cayley_disk ht)).trans
    ((cayley_zero_iff ht).trans (T_one_iff v hv hv1 w hw))

theorem J_deriv_ne (v : ℝ) (hv : 0 < v) (hv1 : v < 1) : deriv (J v) (v:ℂ)≠0 := by
  have hp := perturb_hasDerivAt (beta v) (epsilon v) (v:ℂ) (by simpa using hv.le)
  change HasDerivAt (T v) _ (v:ℂ) at hp
  have hT := T_at_v v hv
  have hq := cayley_derivative (T_re_pos v hv hv1 (v:ℂ) (by simpa using hv.le))
  have hc : cayley (T v (v:ℂ))=0 := (cayley_zero_iff (T_re_pos v hv hv1 _ (by simpa using hv.le))).mpr hT
  have hb : HasDerivAt goldbergCyclicB (-16) (cayley (T v (v:ℂ))) := by rw [hc]; exact goldberg_cyclicB_deriv_zero
  have hh := hb.comp (v:ℂ) (hq.comp (v:ℂ) hp)
  change HasDerivAt (J v) _ (v:ℂ) at hh
  rw [hh.deriv,hT]
  have hpos : 0 < 1+epsilon v/(1+v) := by
    have h := div_pos (epsilon_pos v hv hv1) (show 0 < 1+v by linarith)
    linarith
  have hne : (1:ℂ)+(epsilon v:ℂ)*(1+(v:ℂ))⁻¹≠0 := by
    have he : (1:ℂ)+(epsilon v:ℂ)*(1+(v:ℂ))⁻¹ = ((1+epsilon v/(1+v):ℝ):ℂ) := by
      push_cast; ring
    rw [he]
    exact_mod_cast hpos.ne'
  exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hne)

/-- Uniform escape of the concrete profile on the closed half-plane. -/
theorem J_uniform_growth (v : ℝ) (hv : 0 < v) (hv1 : v < 1) (M : ℝ) (hM : 0 < M) :
    ∃ W : ℝ, 0 < W ∧ ∀ w : ℂ, 0 ≤ w.re → W ≤ ‖w‖ → M < ‖J v w‖ := by
  obtain ⟨R,C,hR,hC,h⟩ := goldberg_uniform_cayley_log_growth
  let k := Real.pi^2/2
  have hk : 0 < k := by dsimp [k]; positivity
  let A := max R ((Real.log M+C+1)/k)
  have hA : 0 < A := hR.trans_le (le_max_left _ _)
  let W := Real.exp (A/epsilon v)
  have hW : 0 < W := Real.exp_pos _
  refine ⟨W,hW,?_⟩
  intro w hw hlarge
  have hnorm := perturb_norm_growth w hw
  have hn : ‖w‖ ≤ ‖1+w‖ := by nlinarith [norm_nonneg w,norm_nonneg (1+w)]
  have hlog := Real.log_le_log hW (hlarge.trans hn)
  change Real.log (Real.exp (A/epsilon v))≤_ at hlog
  rw [Real.log_exp] at hlog
  have hprod := (div_le_iff₀ (epsilon_pos v hv hv1)).mp hlog
  have hT : A ≤ (T v w).re := by
    unfold T
    rw [perturb_re]
    linarith [beta_pos v hv1]
  have hTR : R ≤ (T v w).re := (le_max_left _ _).trans hT
  have hTA : (Real.log M+C+1)/k ≤ (T v w).re := (le_max_right _ _).trans hT
  have hTmul := (div_le_iff₀ hk).mp hTA
  have hbound := (abs_le.mp (h (T v w) hTR)).1
  change -C ≤ Real.log ‖J v w‖-k*(T v w).re at hbound
  have hlt : Real.log M < Real.log ‖J v w‖ := by linarith
  by_contra! hbad
  have hh := Real.log_le_log (norm_pos_iff.mpr (J_nonzero v hv hv1 w hw)) hbad
  linarith

/-- Only the lower radial bound is needed; no asymptotic evaluation of the
    logarithmic perturbation itself is necessary. -/
theorem J_radial_lower (v : ℝ) (hv : 0 < v) (hv1 : v < 1) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ s : ℝ, R ≤ s →
      Real.pi^2/2*s-C ≤ Real.log ‖J v (s:ℂ)‖ := by
  obtain ⟨R,C,hR,hC,h⟩ := goldberg_uniform_cayley_log_growth
  refine ⟨R,C,hR,hC,?_⟩
  intro s hs
  have hsp := hR.trans_le hs
  have hT : s ≤ (T v (s:ℂ)).re := by
    rw [T_real v s hsp.le,Complex.ofReal_re]
    linarith [beta_pos v hv1,mul_nonneg (epsilon_pos v hv hv1).le (Real.log_nonneg (by linarith : 1 ≤ 1+s))]
  have hh := (abs_le.mp (h (T v (s:ℂ)) (hs.trans hT))).1
  change -C ≤ Real.log ‖J v (s:ℂ)‖-Real.pi^2/2*(T v (s:ℂ)).re at hh
  linarith [mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ Real.pi^2/2)]

end Goldberg1bLower

#print axioms Goldberg1bLower.J_holomorphicAt
#print axioms Goldberg1bLower.J_nonzero
#print axioms Goldberg1bLower.J_one_iff
#print axioms Goldberg1bLower.J_deriv_ne
#print axioms Goldberg1bLower.J_uniform_growth
#print axioms Goldberg1bLower.J_radial_lower
