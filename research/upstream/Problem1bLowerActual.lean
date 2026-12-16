import Problem1bActualClass
import Problem1bLowerGeometry
import Problem1bStableZero

namespace Goldberg1bLower
open Set Metric Complex Filter Goldberg1bPortable Goldberg1bAnalytic Goldberg1bStableZero
open scoped Topology

noncomputable def lowerF (v s : ℝ) (z : ℂ) : ℂ := z * J v (W s z)
noncomputable def lowerG (v s : ℝ) (w : ℂ) : ℂ := Z s w * J v w - 1
noncomputable def lowerReciprocal (v s : ℝ) (z : ℂ) : ℂ := (J v (W s z))⁻¹

theorem lowerF_holomorphic (v s : ℝ) (hv : 0 < v) (hv1 : v < 1) (hs : 0 < s) :
    DifferentiableOn ℂ (lowerF v s) disk := by
  intro z hz
  have hz1 : ‖z‖ < 1 := hz
  exact ((differentiableAt_id).mul ((J_holomorphicAt v hv hv1 _ (W_positive s hs z hz1).le).comp z
    (W_holomorphicAt s z hz1))).differentiableWithinAt

theorem lowerF_derivative (v s : ℝ) (hv : 0 < v) (hv1 : v < 1) (hs : 0 < s) :
    deriv (lowerF v s) 0 = J v (s:ℂ) := by
  have hz : ‖(0:ℂ)‖ < 1 := by simp
  have h := (hasDerivAt_id (0:ℂ)).mul
    (((J_holomorphicAt v hv hv1 _ (W_positive s hs 0 hz).le).comp 0
      (W_holomorphicAt s 0 hz)).hasDerivAt)
  have he : (id * (J v ∘ W s)) = lowerF v s := by rfl
  rw [← he]
  simpa [W,id,Function.comp_def] using h.deriv

theorem lowerReciprocal_holomorphic (v s : ℝ) (hv : 0 < v) (hv1 : v < 1) (hs : 0 < s) :
    DifferentiableOn ℂ (lowerReciprocal v s) disk := by
  intro z hz
  have hz1 : ‖z‖ < 1 := hz
  have hw := (W_positive s hs z hz1).le
  exact (((J_holomorphicAt v hv hv1 _ hw).comp z (W_holomorphicAt s z hz1)).inv
    (J_nonzero v hv hv1 _ hw)).differentiableWithinAt

theorem lowerReciprocal_eq (v s : ℝ) (z : ℂ) :
    lowerF v s z = z / lowerReciprocal v s z := by
  simp [lowerF,lowerReciprocal,div_inv_eq_mul]

/-- Exactly one simple 1-point on the closed half disk for large s. -/
theorem lower_inner (v : ℝ) (hv : 0 < v) (hv1 : v < 1) :
    ∀ᶠ s : ℝ in atTop, ∃ a : ℂ, ‖a‖ < 1/2 ∧ lowerF v s a = 1 ∧
      deriv (lowerF v s) a ≠ 0 ∧
      ∀ z : ℂ, ‖z‖ ≤ 1/2 → lowerF v s z = 1 → z = a := by
  obtain ⟨L,hL,hgrowth⟩ := J_uniform_growth v hv hv1 8 (by norm_num)
  filter_upwards [eventually_gt_atTop (7*L)] with s hsL
  have hs : 0 < s := by linarith
  have hgd := lowerReciprocal_holomorphic v s hv hv1 hs
  have hsub : closedBall (0:ℂ) (3/4) ⊆ disk := by
    intro z hz
    change ‖z‖ < 1
    have hh := mem_closedBall_zero_iff.mp hz
    linarith
  have hsmall (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (3/4)) :
      ‖lowerReciprocal v s z‖ ≤ 1/8 := by
    have hz1 : ‖z‖ < 1 := hsub hz
    have hw := W_positive s hs z hz1
    have hlarge := W_large_on_inner_disk s hs z (mem_closedBall_zero_iff.mp hz)
    have hbig := hgrowth (W s z) hw.le (by linarith)
    rw [lowerReciprocal,norm_inv,← one_div]
    exact (div_le_iff₀ (by linarith : 0 < ‖J v (W s z)‖)).mpr (by linarith)
  have hsub2 : closedBall (0:ℂ) (1/2) ⊆ disk :=
    (closedBall_subset_closedBall (by norm_num)).trans hsub
  have hder (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (1/2)) :
      ‖deriv (lowerReciprocal v s) z‖ ≤ 1/2 := by
    have hsubz : closedBall z (1/4) ⊆ closedBall (0:ℂ) (3/4) := by
      intro w hw
      rw [mem_closedBall] at hw hz ⊢
      exact (dist_triangle w z 0).trans (by linarith)
    have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
      (hgd.diffContOnCl_ball (hsubz.trans hsub))
      (fun w hw => hsmall w (hsubz (sphere_subset_closedBall hw)))
    exact hh.trans (by norm_num)
  have hgn (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (1/2)) : lowerReciprocal v s z ≠ 0 :=
    inv_ne_zero (J_nonzero v hv hv1 _ (W_positive s hs z (hsub2 hz)).le)
  obtain ⟨a,ha,ha1,had,hu⟩ := unique_simple_one_point_disk (lowerReciprocal v s) (1/2) (by norm_num)
    (fun z hz => hgd.differentiableAt (disk_open.mem_nhds (hsub2 hz)))
    (fun z hz => (hsmall z (closedBall_subset_closedBall (by norm_num) hz)).trans_lt (by norm_num))
    hder hgn
  have hderEq : deriv (lowerF v s) a = deriv (fun z => z/lowerReciprocal v s z) a := by
    congr 1
    funext z
    exact lowerReciprocal_eq v s z
  refine ⟨a,ha,(lowerReciprocal_eq v s a).trans ha1,by rwa [hderEq],?_⟩
  intro z hz hz1
  apply (hu z (mem_closedBall_zero_iff.mpr hz)).mp
  rwa [← lowerReciprocal_eq v s z]

/-- Uniform convergence of the outer equation on any compact set in the
    closed right half-plane, including its boundary. -/
theorem lowerG_uniform (v : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (K : Set ℂ) (hK : IsCompact K) (hsub : K ⊆ closedHalf) :
    TendstoUniformlyOn (lowerG v) (fun w => J v w-1) atTop K := by
  have hJ : ContinuousOn (J v) K := fun w hw =>
    (J_holomorphicAt v hv hv1 w (hsub hw)).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hJ
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let L := 2*max D 1*max A 1
  have hL : 0 < L := by dsimp [L]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  filter_upwards [eventually_gt_atTop (L/e)] with s hs
  have hsp : 0 < s := (div_pos hL he).trans hs
  intro w hw
  have hdiff : lowerG v s w-(J v w-1)=(Z s w-1)*J v w := by unfold lowerG; ring
  rw [dist_comm,dist_eq_norm,hdiff,norm_mul]
  have hb := Z_dist_one s hsp w (hsub hw)
  have h1 := mul_le_mul_of_nonneg_right hb (norm_nonneg (J v w))
  have h2 : (2*‖w‖/s)*‖J v w‖ ≤ L/s := by
    have hD' : ‖w‖ ≤ max D 1 := (hD w hw).trans (le_max_left D 1)
    have hA' := (hA w hw).trans (le_max_left A 1)
    have hp := mul_le_mul hD' hA' (norm_nonneg _) (by positivity)
    dsimp [L]
    apply (le_div_iff₀ hsp).mpr
    calc
      2*‖w‖/s*‖J v w‖*s = 2*(‖w‖*‖J v w‖) := by field_simp [hsp.ne'] <;> ring
      _ ≤ _ := by linarith
  exact (h1.trans h2).trans_lt ((div_lt_iff₀ hsp).mpr (by
    have hh := (div_lt_iff₀ he).mp hs
    linarith))

theorem lowerG_locallyUniform (v : ℝ) (hv : 0 < v) (hv1 : v < 1) :
    TendstoLocallyUniformlyOn (lowerG v) (fun w => J v w-1) atTop openHalf := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact openHalf_open).mpr
  intro K hKU hK
  exact lowerG_uniform v hv hv1 K hK (fun w hw => (show 0 < w.re from hKU hw).le)

theorem lowerG_eventually_holomorphic (v : ℝ) (hv : 0 < v) (hv1 : v < 1) :
    ∀ᶠ s : ℝ in atTop, DifferentiableOn ℂ (lowerG v s) openHalf := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  intro w hw
  have hw' : 0 ≤ w.re := (show 0 < w.re from hw).le
  exact (((Z_holomorphicAt s hs w hw').mul (J_holomorphicAt v hv hv1 w hw')).sub_const 1).differentiableWithinAt

/-- All outer roots are captured in a fixed compact half disk. The simple
    zero stability theorem supplies one root; uniform separation excludes
    every other root of the actual equation on the compact complement. -/
theorem lower_outer (v e : ℝ) (hv : 0 < v) (hv1 : v < 1) (he : 0 < e) :
    ∀ᶠ s : ℝ in atTop, ∃ w : ℂ, 0 < w.re ∧ ‖w-(v:ℂ)‖ < e ∧
      1/2 < ‖Z s w‖ ∧ lowerF v s (Z s w)=1 ∧
      deriv (lowerF v s) (Z s w) ≠ 0 ∧
      ∀ z : ℂ, ‖z‖ < 1 → 1/2 ≤ ‖z‖ → lowerF v s z=1 → z=Z s w := by
  have hc : (v:ℂ) ∈ openHalf := by simpa [openHalf] using hv
  have hJone := (J_one_iff v hv hv1 (v:ℂ) (by simpa using hv.le)).mpr rfl
  have hder : deriv (fun w => J v w-1) (v:ℂ) ≠ 0 := by
    rw [((J_holomorphicAt v hv hv1 (v:ℂ) (by simpa using hv.le)).hasDerivAt.sub_const 1).deriv]
    exact J_deriv_ne v hv hv1
  obtain ⟨d,hd,hde,hdU,hstable⟩ := eventual_simple_zero openHalf_open
    (lowerG_locallyUniform v hv hv1) (lowerG_eventually_holomorphic v hv hv1)
    (v:ℂ) hc (sub_eq_zero.mpr hJone) hder e he
  obtain ⟨L,hL,hgrowth⟩ := J_uniform_growth v hv hv1 2 (by norm_num)
  let K := (closedBall (0:ℂ) L ∩ closedHalf) \ ball (v:ℂ) d
  have hclosed : IsClosed closedHalf := isClosed_le continuous_const Complex.continuous_re
  have hK : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset
    ((isClosed_closedBall.inter hclosed).inter isOpen_ball.isClosed_compl) (fun w hw => hw.1.1)
  have hKhalf : K ⊆ closedHalf := fun w hw => hw.1.2
  have hsep : ∃ m : ℝ, 0 < m ∧ ∀ w ∈ K, m ≤ ‖J v w-1‖ := by
    rcases K.eq_empty_or_nonempty with hE|hN
    · exact ⟨1,one_pos,by simp [hE]⟩
    have hJc : ContinuousOn (J v) K := fun w hw =>
      (J_holomorphicAt v hv hv1 w (hKhalf hw)).continuousAt.continuousWithinAt
    have hcont : ContinuousOn (fun w => ‖J v w-1‖) K :=
      (hJc.sub continuousOn_const).norm
    obtain ⟨w,hw,hmin⟩ := hK.exists_isMinOn hN hcont
    refine ⟨‖J v w-1‖,norm_pos_iff.mpr ?_,hmin⟩
    intro hzero
    have hwEq := (J_one_iff v hv hv1 w (hKhalf hw)).mp (sub_eq_zero.mp hzero)
    exact hw.2 (hwEq ▸ mem_ball_self hd)
  obtain ⟨m,hm,hmK⟩ := hsep
  have hunif := lowerG_uniform v hv hv1 K hK hKhalf
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  filter_upwards [hstable,hunif m hm,eventually_gt_atTop (4*(v+d))] with s hst huni hsL
  have hs : 0 < s := by linarith
  obtain ⟨w,hw,hwzero,hwder,hwuniq⟩ := hst
  have hwre : 0 < w.re := hdU (ball_subset_closedBall hw)
  have hwn : ‖w-(v:ℂ)‖ < d := by simpa [mem_ball,dist_eq_norm] using hw
  have hwbound : ‖w‖ ≤ v+d := by
    have hh := norm_sub_norm_le w (v:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv] at hh
    linarith
  have hb : ‖Z s w‖ < 1 := Z_disk s hs w hwre
  have hbhalf : 1/2 < ‖Z s w‖ := by
    have hh := Z_dist_one s hs w hwre.le
    have hh' : 2*‖w‖/s < 1/2 := (div_lt_iff₀ hs).mpr (by linarith)
    have htri := norm_sub_norm_le (1:ℂ) (Z s w)
    rw [norm_one,norm_sub_rev] at htri
    linarith
  have hEq (u : ℂ) (hu : 0 < u.re) : lowerG v s u=lowerF v s (Z s u)-1 := by
    unfold lowerG lowerF
    rw [W_Z s hs u hu]
  have hb1 : lowerF v s (Z s w)=1 := sub_eq_zero.mp ((hEq w hwre).symm.trans hwzero)
  have hbd : deriv (lowerF v s) (Z s w) ≠ 0 := by
    intro hzero
    have hloc : lowerG v s =ᶠ[𝓝 w] fun u => lowerF v s (Z s u)-1 := by
      filter_upwards [openHalf_open.mem_nhds (show w∈openHalf from hwre)] with u hu
      exact hEq u hu
    have hh := ((lowerF_holomorphic v s hv hv1 hs).differentiableAt
      (disk_open.mem_nhds hb)).hasDerivAt.comp w (Z_holomorphicAt s hs w hwre.le).hasDerivAt
    have hh' := (hh.sub_const 1).congr_of_eventuallyEq hloc
    exact hwder (by simpa [hzero] using hh'.deriv)
  refine ⟨w,hwre,hwn.trans hde,hbhalf,hb1,hbd,?_⟩
  intro z hz hzh z1
  let u := W s z
  have hu : 0 < u.re := W_positive s hs z hz
  have hZu : Z s u=z := Z_W s hs z hz
  have hGzero : lowerG v s u=0 := by rw [hEq u hu,hZu,z1,sub_self]
  have hJnorm : ‖J v u‖ ≤ 2 := by
    have hh := congrArg norm z1
    change ‖z*J v u‖=‖(1:ℂ)‖ at hh
    rw [norm_mul,norm_one] at hh
    have hp := mul_le_mul_of_nonneg_right hzh (norm_nonneg (J v u))
    linarith
  have huL : ‖u‖ < L := by
    by_contra! hbad
    exact (not_lt_of_ge hJnorm) (hgrowth u hu.le hbad)
  have huBall : u∈ball (v:ℂ) d := by
    by_contra hbad
    have huK : u∈K := ⟨⟨mem_closedBall_zero_iff.mpr huL.le,hu.le⟩,hbad⟩
    have hh := huni u huK
    rw [hGzero,dist_zero_right] at hh
    exact (not_lt_of_ge (hmK u huK)) hh
  have heq := hwuniq u (ball_subset_closedBall huBall) hGzero
  rw [← hZu,heq]

/-- Exact counted membership of the lower family and control of both marked
    points. No additional unproved geometric input occurs in the statement. -/
theorem lower_eventually_admissible (v e : ℝ) (hv : 0 < v) (hv1 : v < 1) (he : 0 < e) :
    ∀ᶠ s : ℝ in atTop, Admissible (lowerF v s) ∧
      deriv (lowerF v s) 0 = J v (s:ℂ) ∧
      ∃ a w : ℂ, ‖a‖ < 1/2 ∧ 0 < w.re ∧ ‖w-(v:ℂ)‖ < e ∧
        ∀ z ∈ disk, lowerF v s z=1 → z=a ∨ z=Z s w := by
  filter_upwards [lower_inner v hv hv1,lower_outer v e hv hv1 he,
    eventually_gt_atTop (0:ℝ)] with s hi ho hs
  obtain ⟨a,ha,ha1,had,hau⟩ := hi
  obtain ⟨w,hw,hwe,hbhalf,hb1,hbd,hbu⟩ := ho
  have haU : a∈disk := ha.trans (by norm_num)
  have hbU : Z s w∈disk := Z_disk s hs w hw
  have hab : a≠Z s w := by intro h; rw [h] at ha; linarith
  have hder := lowerF_derivative v s hv hv1 hs
  have hex (z : ℂ) (hz : z∈disk) : lowerF v s z=1 ↔ z=a ∨ z=Z s w := by
    constructor
    · intro h
      by_cases hh : ‖z‖ ≤ 1/2
      · exact Or.inl (hau z hh h)
      · exact Or.inr (hbu z hz (le_of_not_ge hh) h)
    · rintro (rfl|rfl)
      · exact ha1
      · exact hb1
  have hsimple : AdmissibleSimple (lowerF v s) := by
    refine ⟨lowerF_holomorphic v s hv hv1 hs,by simp [lowerF],?_,?_,
      a,Z s w,haU,hbU,hab,hex,had,hbd⟩
    · rw [hder]
      exact J_nonzero v hv hv1 _ (by simpa using hs.le)
    · intro z hz hz0
      exact (mul_eq_zero.mp hz0).resolve_right (J_nonzero v hv hv1 _ (W_positive s hs z hz).le)
  exact ⟨simple_admissible_counted hsimple,hder,a,w,ha,hw,hwe,
    fun z hz h => (hex z hz).mp h⟩

end Goldberg1bLower

#print axioms Goldberg1bLower.lower_inner
#print axioms Goldberg1bLower.lowerG_uniform
#print axioms Goldberg1bLower.lower_outer
#print axioms Goldberg1bLower.lower_eventually_admissible
