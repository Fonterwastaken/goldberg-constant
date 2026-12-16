import NoWanderingDomains.NormalFamilies.StrongMontel.ModularLift

/- Direct Schottky bounds via a compact section of the actual modular
   covering. No classification of spherical limits is used. -/
namespace NoWanderingDomains
open Complex Metric Set

/-- Schwarz–Pick keeps all lifts with compact central values in a fixed
    smaller disk on the closed half disk. -/
theorem goldberg_lift_half_bound (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (F : ℂ → ℂ) (hd : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hm : MapsTo F (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hcenter : ‖F 0‖ ≤ k) (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ‖F z‖ ≤ Real.sqrt (1-(3/4:ℝ)*(1-k)^2) := by
  have hzU : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have h0U : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hfz : ‖F z‖ < 1 := mem_ball_zero_iff.mp (hm hzU)
  have hf0 : ‖F 0‖ < 1 := hcenter.trans_lt hk1
  let D := ‖1-(starRingEnd ℂ) (F 0)*F z‖
  let A := ‖F z-F 0‖
  have hD : 0 ≤ D := norm_nonneg _
  have hA : 0 ≤ A := norm_nonneg _
  have hsp := pseudoDist_schwarzPick hd hm hzU h0U
  have hAD : A ≤ D/2 := by
    change A * ‖1-(starRingEnd ℂ) (0:ℂ)*z‖ ≤ ‖z-0‖*D at hsp
    simp at hsp
    exact hsp.trans (by linarith [mul_le_mul_of_nonneg_right hz hD])
  have hnorm : ‖(starRingEnd ℂ) (F 0)*F z‖ ≤ k := by
    rw [norm_mul,Complex.norm_conj]
    have h := mul_le_mul hcenter hfz.le (norm_nonneg _) hk
    simpa using h
  have hlo : 1-k ≤ D := by
    have hh := norm_sub_norm_le (1:ℂ) ((starRingEnd ℂ) (F 0)*F z)
    rw [norm_one] at hh
    change 1-‖(starRingEnd ℂ) (F 0)*F z‖ ≤ D at hh
    linarith
  have hID : D^2 = A^2+(1-‖F z‖^2)*(1-‖F 0‖^2) :=
    norm_one_sub_conj_mul_sq (F z) (F 0)
  have hDsq : (1-k)^2 ≤ D^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0≤D+(1-k) by linarith)]
  have hAsq : A^2 ≤ D^2/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAD) (show 0≤D/2+A by positivity)]
  have hpos : 0 ≤ 1-‖F z‖^2 := by nlinarith [mul_nonneg (norm_nonneg (F z)) (show 0≤1-‖F z‖ by linarith)]
  have hprod : 0 ≤ (1-‖F z‖^2)*‖F 0‖^2 := mul_nonneg hpos (sq_nonneg _)
  have hsq : ‖F z‖^2 ≤ 1-(3/4:ℝ)*(1-k)^2 := by nlinarith only [hID,hDsq,hAsq,hprod]
  have hR : 0 ≤ 1-(3/4:ℝ)*(1-k)^2 := (sq_nonneg _).trans hsq
  have hs := Real.sq_sqrt hR
  nlinarith [Real.sqrt_nonneg (1-(3/4:ℝ)*(1-k)^2),norm_nonneg (F z)]

/-- A compact set of center values avoiding 0 and 1 yields a uniform
    Euclidean bound on the half disk. -/
theorem goldberg_compact_center_bound (L : Set ℂ)
    (hL : IsCompact L) (hLne : ∀ w ∈ L, w ≠ 0 ∧ w ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 ∧ f z ≠ 1) →
      f 0 ∈ L → ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖f z‖ ≤ C := by
  obtain ⟨K,hK,hKU,hsec⟩ := modularLambda_exists_compact_section hL hLne
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · refine ⟨0,le_rfl,?_⟩
    intro f _ _ hf _ _
    obtain ⟨e,he,_⟩ := hsec (f 0) hf
    rw [hKe] at he
    exact False.elim he
  obtain ⟨e,he,hemax⟩ := hK.exists_isMaxOn hKn continuous_norm.continuousOn
  let k := ‖e‖
  have hk : 0 ≤ k := norm_nonneg _
  have hk1 : k < 1 := mem_ball_zero_iff.mp (hKU he)
  let t := Real.sqrt (1-(3/4:ℝ)*(1-k)^2)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hR : 0 ≤ 1-(3/4:ℝ)*(1-k)^2 := by
    nlinarith [mul_nonneg hk (show 0≤1-k by linarith)]
  have ht1 : t < 1 := by
    have ht := Real.sq_sqrt hR
    change t^2 = _ at ht
    nlinarith [sq_pos_of_pos (sub_pos.mpr hk1)]
  have hsub : closedBall (0 : ℂ) t ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball ht1
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) t).exists_bound_of_continuousOn
    (modularLambda_differentiableOn.continuousOn.mono hsub)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro f hd hf hf0 z hz
  obtain ⟨p,hp,hpeq⟩ := hsec (f 0) hf0
  obtain ⟨F,hF,hFm,hFe,hF0⟩ := modularLambda_exists_holomorphic_lift_ball hd hf
    (mem_ball_self one_pos) (hKU hp) hpeq
  have hpbound : ‖F 0‖ ≤ k := by rw [hF0]; exact hemax hp
  have hzF : F z ∈ closedBall (0 : ℂ) t :=
    mem_closedBall_zero_iff.mpr (goldberg_lift_half_bound k hk hk1 F hF hFm hpbound z hz)
  have hzU : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  rw [← hFe z hzU]
  exact (hC (F z) hzF).trans (le_max_left _ _)

/-- Uniform Schottky bound when the center may approach 0 or 1. The
    square-root trick sends those two cases into a compact subset of
    the twice-punctured plane. -/
theorem goldberg_schottky_half (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 ∧ f z ≠ 1) →
      ‖f 0‖ ≤ M → ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖f z‖ ≤ C := by
  let L : Set ℂ := {w | ‖w‖ ≤ max M 1 ∧ 1/4 ≤ ‖w‖ ∧ 1/4 ≤ ‖1-w‖}
  have hLclosed : IsClosed L := by
    exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const continuous_norm).inter
       (isClosed_le continuous_const ((continuous_const.sub continuous_id).norm)))
  have hL : IsCompact L := (isCompact_closedBall (0 : ℂ) (max M 1)).of_isClosed_subset
    hLclosed (fun w hw => mem_closedBall_zero_iff.mpr hw.1)
  have hLne (w : ℂ) (hw : w ∈ L) : w ≠ 0 ∧ w ≠ 1 := by
    constructor
    · intro he; subst w; norm_num [L] at hw
    · intro he; subst w; norm_num [L] at hw
  obtain ⟨D,hD,hbound⟩ := goldberg_compact_center_bound L hL hLne
  let C := max D (1+(2*D+1)^2)
  have hC : 0 ≤ C := hD.trans (le_max_left _ _)
  have hsmall : ∀ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) →
      ‖g 0‖ < 1/4 → ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖g z‖ ≤ (2*D+1)^2 := by
    intro g hg hgn hcenter z hz
    obtain ⟨H,hH,hHe⟩ := exists_log_of_ball_of_ne_zero hg (fun w hw => (hgn w hw).1)
    let s : ℂ → ℂ := fun w => Complex.exp (H w/2)
    let m : ℂ → ℂ := fun w => (s w+1)/2
    have hs (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : s w^2 = g w := by
      dsimp [s]
      rw [sq,← Complex.exp_add,add_halves]
      exact hHe w hw
    have hmhol : DifferentiableOn ℂ m (ball (0 : ℂ) 1) :=
      (((hH.div_const 2).cexp).add_const 1).div_const 2
    have hmne (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : m w ≠ 0 ∧ m w ≠ 1 := by
      constructor
      · intro he
        have hse : s w = -1 := by dsimp [m] at he; linear_combination 2*he
        exact (hgn w hw).2 (by rw [← hs w hw,hse]; norm_num)
      · intro he
        have hse : s w = 1 := by dsimp [m] at he; linear_combination 2*he
        exact (hgn w hw).2 (by rw [← hs w hw,hse]; norm_num)
    have hs0 : ‖s 0‖ < 1/2 := by
      have hh := congrArg norm (hs 0 (mem_ball_self one_pos))
      rw [norm_pow] at hh
      nlinarith [norm_nonneg (s 0)]
    have hm0 : ‖m 0‖ ≤ 3/4 := by
      dsimp [m]
      rw [norm_div]
      norm_num
      linarith [norm_add_le (s 0) (1:ℂ)]
    have hmin : 1/4 ≤ ‖m 0‖ := by
      dsimp [m]
      rw [norm_div]
      norm_num
      have hh := norm_sub_norm_le (s 0+1) (s 0)
      rw [show s 0+1-s 0=(1:ℂ) by ring,norm_one] at hh
      have hh' := norm_sub_norm_le (1:ℂ) (-s 0)
      rw [norm_one,norm_neg,sub_neg_eq_add,add_comm (1:ℂ)] at hh'
      linarith
    have hmin1 : 1/4 ≤ ‖1-m 0‖ := by
      have he : (1:ℂ)-m 0=(1-s 0)/2 := by dsimp [m]; ring
      rw [he,norm_div]
      norm_num
      have hh := norm_sub_norm_le (1:ℂ) (s 0)
      rw [norm_one] at hh
      linarith
    have hmL : m 0 ∈ L := ⟨hm0.trans (by linarith [le_max_right M 1]),hmin,hmin1⟩
    have hmz := hbound m hmhol hmne hmL z hz
    have hsz : ‖s z‖ ≤ 2*D+1 := by
      have he : s z=2*m z-1 := by dsimp [m]; ring
      rw [he]
      have hh := norm_sub_le (2*m z) (1:ℂ)
      rw [norm_mul,norm_one] at hh
      norm_num at hh
      linarith
    have hzU : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
    rw [← hs z hzU,norm_pow]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsz) (show 0≤2*D+1+‖s z‖ by positivity)]
  refine ⟨C,hC,?_⟩
  intro f hf hfn hf0 z hz
  by_cases h0 : ‖f 0‖ < 1/4
  · have hh := hsmall f hf hfn h0 z hz
    exact hh.trans (by dsimp [C]; linarith [le_max_right D (1+(2*D+1)^2)])
  by_cases h1 : ‖1-f 0‖ < 1/4
  · let g : ℂ → ℂ := fun w => 1-f w
    have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hf.const_sub 1
    have hgn (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : g w ≠ 0 ∧ g w ≠ 1 := by
      constructor
      · exact sub_ne_zero.mpr (hfn w hw).2.symm
      · intro he; exact (hfn w hw).1 (by dsimp [g] at he; linear_combination -he)
    have hb := hsmall g hg hgn h1 z hz
    have he : f z=1-g z := by dsimp [g]; ring
    rw [he]
    have hh := norm_sub_le (1:ℂ) (g z)
    rw [norm_one] at hh
    exact hh.trans ((add_le_add_left hb 1).trans (le_max_right _ _))
  have hfL : f 0 ∈ L := ⟨hf0.trans (le_max_left _ _),le_of_not_gt h0,le_of_not_gt h1⟩
  exact (hbound f hf hfn hfL z hz).trans (le_max_left _ _)

end NoWanderingDomains

#print axioms NoWanderingDomains.goldberg_lift_half_bound
#print axioms NoWanderingDomains.goldberg_compact_center_bound
#print axioms NoWanderingDomains.goldberg_schottky_half
