import Problem1bUpperActual

/- The original sequence hypotheses, in the already equivalent portable
   counted class. No convergence or rigidity is assumed as a new field. -/
namespace Goldberg1bPortable
open Filter Set Metric Complex
open scoped Topology

structure ExtremeSequence where
  f : ℕ → ℂ → ℂ
  r : ℕ → ℝ
  a : ℕ → ℂ
  b : ℕ → ℂ
  admissible : ∀ n, RadiusClass (r n) (f n)
  r_lt_one : ∀ n, r n < 1
  r_limit : Tendsto r atTop (𝓝 1)
  a_mem : ∀ n, a n ∈ disk
  b_mem : ∀ n, b n ∈ disk
  a_one : ∀ n, f n (a n) = 1
  b_one : ∀ n, f n (b n) = 1
  exhaust : ∀ n z, z ∈ disk → f n z = 1 → z = a n ∨ z = b n
  ordered : ∀ n, ‖a n‖ ≤ ‖b n‖
  rotated : ∀ n, b n = (‖b n‖ : ℂ)
  optimal : Tendsto (fun n => (1-r n)*Real.log ‖deriv (f n) 0‖) atTop (𝓝 (Real.pi^2))

noncomputable def ExtremeSequence.L (S : ExtremeSequence) (n : ℕ) : ℝ :=
  Real.log ‖deriv (S.f n) 0‖

noncomputable def ExtremeSequence.delta (S : ExtremeSequence) (n : ℕ) : ℝ :=
  1-‖S.b n‖

theorem extreme_log_diverges (S : ExtremeSequence) : Tendsto S.L atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro M
  let k := Real.pi^2/2
  have hk : 0 < k := by dsimp [k]; positivity
  have hklt : k < Real.pi^2 := by dsimp [k]; nlinarith [Real.pi_pos]
  have hlarge := (tendsto_order.mp S.optimal).1 k hklt
  let d := k/(max M 1+1)
  have hd : 0 < d := div_pos hk (by linarith [le_max_right M 1])
  have hr := (tendsto_order.mp S.r_limit).1 (1-d) (by linarith)
  filter_upwards [hlarge,hr] with n hn hrn
  change k < (1-S.r n)*S.L n at hn
  have hδ : 0 < 1-S.r n := sub_pos.mpr (S.r_lt_one n)
  have hδd : 1-S.r n < d := by linarith
  have hδM := (lt_div_iff₀ (show 0 < max M 1+1 by linarith [le_max_right M 1])).mp hδd
  have hM : M ≤ max M 1+1 := by linarith [le_max_left M 1]
  by_contra! hbad
  have hh := mul_le_mul_of_nonneg_left (hbad.le.trans hM) hδ.le
  linarith

theorem extreme_deriv_diverges (S : ExtremeSequence) :
    Tendsto (fun n => ‖deriv (S.f n) 0‖) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro D
  let D' := max D 1
  have hp : 0<D' := one_pos.trans_le (le_max_right _ _)
  filter_upwards [(Filter.tendsto_atTop.mp (extreme_log_diverges S)) (Real.log D'+1)] with n hn
  have hnorm : 0<‖deriv (S.f n) 0‖ := norm_pos_iff.mpr (S.admissible n).1.2.2.1
  have hl : Real.log D' < Real.log ‖deriv (S.f n) 0‖ := by change Real.log D'+1≤Real.log ‖deriv (S.f n) 0‖ at hn; linarith
  have hD : D'<‖deriv (S.f n) 0‖ := by
    by_contra! hbad
    exact (not_lt_of_ge (Real.log_le_log hnorm hbad)) hl
  exact (le_max_left _ _).trans hD.le

theorem extreme_ordered_escape (S : ExtremeSequence) (t : ℝ) (ht : 0<t) (ht1 : t<1) :
    ∀ᶠ n in atTop, ‖S.a n‖<t ∧ t<‖S.b n‖ := by
  obtain ⟨D,hD,h⟩ := admissible_global_escape t ht ht1
  filter_upwards [(Filter.tendsto_atTop.mp (extreme_deriv_diverges S)) (D+1)] with n hn
  obtain ⟨a,b,ha,hb,hbU,ha1,hb1,_,_,hex⟩ :=
    h (S.f n) (S.admissible n).1 (by linarith)
  have haU : a∈disk := ha.trans ht1
  have hba := S.exhaust n b hbU hb1
  have haa := S.exhaust n a haU ha1
  rcases haa with hea|hea
  · rcases hba with heb|heb
    · rw [heb,← hea] at hb; linarith
    · rw [← hea,← heb]; exact ⟨ha,hb⟩
  · rcases hba with heb|heb
    · have hord := S.ordered n
      rw [← heb,← hea] at hord
      linarith
    · rw [heb,← hea] at hb; linarith

theorem extreme_inner_tends_zero (S : ExtremeSequence) : Tendsto S.a atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  let t := min e (1/2)
  have ht : 0<t := lt_min he (by norm_num)
  have ht1 : t<1 := (min_le_right _ _).trans_lt (by norm_num)
  filter_upwards [extreme_ordered_escape S t ht ht1] with n hn
  rw [dist_zero_right]
  exact hn.1.trans_le (min_le_left _ _)

theorem extreme_outer_norm_tends_one (S : ExtremeSequence) :
    Tendsto (fun n => ‖S.b n‖) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    let t := max l (1/2)
    have ht : 0<t := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_right _ _)
    have ht1 : t<1 := max_lt hl (by norm_num)
    filter_upwards [extreme_ordered_escape S t ht ht1] with n hn
    exact (le_max_left _ _).trans_lt hn.2
  · intro u hu
    exact Eventually.of_forall (fun n => (show ‖S.b n‖<1 from S.b_mem n).trans hu)

/-- The actual outer radius is an admissible radius for each member. -/
theorem extreme_at_outer_radius (S : ExtremeSequence) (n : ℕ) :
    RadiusClass ‖S.b n‖ (S.f n) := by
  refine ⟨(S.admissible n).1,?_⟩
  intro z hz h1
  rcases S.exhaust n z hz h1 with h|h
  · rw [h]; exact S.ordered n
  · rw [h]

theorem extreme_delta_ratio (S : ExtremeSequence) :
    Tendsto (fun n => S.delta n/(1-S.r n)) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    apply Eventually.of_forall
    intro n
    have hδ : 0<1-S.r n := sub_pos.mpr (S.r_lt_one n)
    have hb := (S.admissible n).2 (S.b n) (S.b_mem n) (S.b_one n)
    have hle : 1≤S.delta n/(1-S.r n) := by
      apply (le_div_iff₀ hδ).mpr
      dsimp [ExtremeSequence.delta]; linarith
    exact hl.trans_le hle
  · intro u hu
    let K := Real.pi^2
    have hK : 0<K := by dsimp [K]; positivity
    let e := K*(u-1)/(2*(1+u))
    have he : 0<e := div_pos (mul_pos hK (sub_pos.mpr hu)) (by linarith)
    have hgap : K+e<u*(K-e) := by
      have hh : e*(2*(1+u))=K*(u-1) := by
        dsimp [e]; field_simp [show 1+u≠0 by linarith] <;> ring
      nlinarith
    have hKe : 0<K-e := by
      have hh : 0<u := by linarith
      by_contra! hb
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le hb]
    obtain ⟨R,hR,hU⟩ := upper_actual e he
    have houter := (tendsto_order.mp (extreme_outer_norm_tends_one S)).1 R hR
    have hopt := (tendsto_order.mp S.optimal).1 (K-e) (by dsimp [K]; linarith)
    filter_upwards [houter,hopt] with n hn ho
    have hδ : 0<1-S.r n := sub_pos.mpr (S.r_lt_one n)
    have hL : 0<S.L n := by
      change K-e<(1-S.r n)*S.L n at ho
      by_contra! hh
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hδ.le hh)) (hKe.trans ho)
    have hbound := hU ‖S.b n‖ hn (S.b_mem n) (S.f n) (extreme_at_outer_radius S n)
    change S.delta n*S.L n≤K+e at hbound
    change K-e<(1-S.r n)*S.L n at ho
    have hratio : S.delta n/(1-S.r n)<u := by
      apply (div_lt_iff₀ hδ).mpr
      apply (lt_of_mul_lt_mul_right _ hL.le)
      calc
        S.delta n*S.L n ≤ K+e := hbound
        _ < u*(K-e) := hgap
        _ < u*((1-S.r n)*S.L n) := mul_lt_mul_of_pos_left ho (by linarith)
        _ = u*(1-S.r n)*S.L n := by ring
    exact hratio

end Goldberg1bPortable

#print axioms Goldberg1bPortable.extreme_log_diverges
#print axioms Goldberg1bPortable.extreme_deriv_diverges
#print axioms Goldberg1bPortable.extreme_ordered_escape
#print axioms Goldberg1bPortable.extreme_inner_tends_zero
#print axioms Goldberg1bPortable.extreme_outer_norm_tends_one
#print axioms Goldberg1bPortable.extreme_at_outer_radius
#print axioms Goldberg1bPortable.extreme_delta_ratio
