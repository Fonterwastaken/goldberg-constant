import Problem1bSchottkyPropagation

/- Global reciprocal-factor degeneration via three disjoint free circles.
   This theorem is uniform over all functions with the prescribed zero
   and complete 1-fibre, rather than a statement about selected subsequences. -/
namespace NoWanderingDomains
open Complex Metric Set

def circleTube (R d : ℝ) : Set ℂ :=
  ⋃ p : sphere (0 : ℂ) R, ball (p : ℂ) d

theorem circleTube_open (R d : ℝ) : IsOpen (circleTube R d) :=
  isOpen_iUnion (fun _ => isOpen_ball)

theorem sphere_subset_circleTube (R d : ℝ) (hd : 0 < d) :
    sphere (0 : ℂ) R ⊆ circleTube R d := by
  intro z hz
  exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self hd⟩

theorem circleTube_radial {R d : ℝ} {z : ℂ} (hz : z ∈ circleTube R d) :
    R-d < ‖z‖ ∧ ‖z‖ < R+d := by
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  have hpR : ‖(p:ℂ)‖ = R := by simpa [mem_sphere,dist_zero_right] using p.property
  have hzp : ‖z-(p:ℂ)‖ < d := by simpa [mem_ball,dist_eq_norm] using hp
  have h1 := norm_sub_norm_le z (p:ℂ)
  have h2 := norm_sub_norm_le (p:ℂ) z
  rw [norm_sub_rev] at h2
  rw [hpR] at h1 h2
  constructor <;> linarith

theorem circleTube_preconnected (R d : ℝ) (hR : 0 < R) (hd : 0 < d) :
    IsPreconnected (circleTube R d) := by
  have hs : IsConnected (sphere (0 : ℂ) R) := isConnected_sphere (by simp) _ hR.le
  obtain ⟨c,hc⟩ := hs.nonempty
  have hsub := sphere_subset_circleTube R d hd
  apply isPreconnected_of_forall c
  intro z hz
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  refine ⟨sphere (0 : ℂ) R ∪ ball (p:ℂ) d,?_,Or.inl hc,Or.inr hp,?_⟩
  · intro w hw
    rcases hw with hw | hw
    · exact hsub hw
    · exact mem_iUnion.mpr ⟨p,hw⟩
  · exact hs.isPreconnected.union (p:ℂ) p.property (mem_ball_self hd)
      (convex_ball _ _).isPreconnected

/-- Uniform smallness on every fixed compact subdisk, from large derivative.
    All 1-points must be among a,b; equality a=b is allowed. -/
theorem goldberg_global_reciprocal_smallness (r e : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (he : 0 < e) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f g : ℂ → ℂ) (a b : ℂ),
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1, f z = 0 → z = 0) →
      (∀ z ∈ ball (0 : ℂ) 1, f z = 1 → z = a ∨ z = b) →
      (∀ z ∈ ball (0 : ℂ) 1, f z*g z=z) →
      D < ‖deriv f 0‖ → ∀ z ∈ closedBall (0 : ℂ) r, ‖g z‖ ≤ e := by
  classical
  let d := (1-r)/8
  let R₁ := r+2*d
  let R₂ := r+4*d
  let R₃ := r+6*d
  let U₁ := circleTube R₁ (d/2)
  let U₂ := circleTube R₂ (d/2)
  let U₃ := circleTube R₃ (d/2)
  have hd : 0 < d := by dsimp [d]; linarith
  have hr₁ : r < R₁ := by dsimp [R₁]; linarith
  have hr₂ : r < R₂ := by dsimp [R₂]; linarith
  have hr₃ : r < R₃ := by dsimp [R₃]; linarith
  have h₁ : R₁ < 1 := by dsimp [R₁,d]; linarith
  have h₂ : R₂ < 1 := by dsimp [R₂,d]; linarith
  have h₃ : R₃ < 1 := by dsimp [R₃,d]; linarith
  have hR₁ := hr.trans hr₁
  have hR₂ := hr.trans hr₂
  have hR₃ := hr.trans hr₃
  let M := 1/e
  have hM : 0 ≤ M := (one_div_pos.mpr he).le
  obtain ⟨D₁,hD₁,H₁⟩ := goldberg_circle_large_of_derivative
    (circleTube_open R₁ (d/2)) (circleTube_preconnected R₁ (d/2) hR₁ (half_pos hd))
    R₁ hR₁ (sphere_subset_circleTube R₁ (d/2) (half_pos hd)) M hM
  obtain ⟨D₂,hD₂,H₂⟩ := goldberg_circle_large_of_derivative
    (circleTube_open R₂ (d/2)) (circleTube_preconnected R₂ (d/2) hR₂ (half_pos hd))
    R₂ hR₂ (sphere_subset_circleTube R₂ (d/2) (half_pos hd)) M hM
  obtain ⟨D₃,hD₃,H₃⟩ := goldberg_circle_large_of_derivative
    (circleTube_open R₃ (d/2)) (circleTube_preconnected R₃ (d/2) hR₃ (half_pos hd))
    R₃ hR₃ (sphere_subset_circleTube R₃ (d/2) (half_pos hd)) M hM
  let D := max D₁ (max D₂ D₃)
  have hD₁D : D₁ ≤ D := le_max_left _ _
  have hD₂D : D₂ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD₃D : D₃ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D,hD₁.trans hD₁D,?_⟩
  intro f g a b hf hg hf0 hf1 hfg hlarge z hz
  have hdis12 (w : ℂ) : ¬ (w∈U₁ ∧ w∈U₂) := by
    rintro ⟨hw1,hw2⟩
    have hA := (circleTube_radial hw1).2
    have hB := (circleTube_radial hw2).1
    dsimp [R₁,R₂] at hA hB
    linarith
  have hdis13 (w : ℂ) : ¬ (w∈U₁ ∧ w∈U₃) := by
    rintro ⟨hw1,hw3⟩
    have hA := (circleTube_radial hw1).2
    have hB := (circleTube_radial hw3).1
    dsimp [R₁,R₃] at hA hB
    linarith
  have hdis23 (w : ℂ) : ¬ (w∈U₂ ∧ w∈U₃) := by
    rintro ⟨hw2,hw3⟩
    have hA := (circleTube_radial hw2).2
    have hB := (circleTube_radial hw3).1
    dsimp [R₂,R₃] at hA hB
    linarith
  have hfree : (a∉U₁ ∧ b∉U₁) ∨ (a∉U₂ ∧ b∉U₂) ∨ (a∉U₃ ∧ b∉U₃) := by
    have ha12 := hdis12 a
    have ha13 := hdis13 a
    have ha23 := hdis23 a
    have hb12 := hdis12 b
    have hb13 := hdis13 b
    have hb23 := hdis23 b
    tauto
  have hU (R : ℝ) (hlo : r < R-d/2) (hhi : R+d/2 < 1) :
      circleTube R (d/2) ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    exact mem_ball_zero_iff.mpr ((circleTube_radial hw).2.trans hhi)
  have hOmit (R : ℝ) (hlo : r < R-d/2) (hhi : R+d/2 < 1)
      (ha : a∉circleTube R (d/2)) (hb : b∉circleTube R (d/2)) :
      ∀ w ∈ circleTube R (d/2), f w ≠ 0 ∧ f w ≠ 1 := by
    intro w hw
    have hwU := hU R hlo hhi hw
    constructor
    · intro heq
      have hw0 := hf0 w hwU heq
      have hh := (circleTube_radial hw).1
      rw [hw0,norm_zero] at hh
      linarith
    · intro heq
      rcases hf1 w hwU heq with heq | heq
      · exact ha (heq ▸ hw)
      · exact hb (heq ▸ hw)
  have hdisc (R : ℝ) (hR : R < 1) :
      DiffContOnCl ℂ f (ball (0 : ℂ) R) :=
    hf.diffContOnCl_ball (closedBall_subset_ball hR)
  have hfinish (R : ℝ) (hrR : r < R) (hR : R < 1)
      (hbig : ∀ w ∈ sphere (0 : ℂ) R, M < ‖f w‖) : ‖g z‖ ≤ e := by
    have hRp := hr.trans hrR
    have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR
    have hb (w : ℂ) (hw : w∈sphere (0 : ℂ) R) : ‖g w‖ ≤ e := by
      have hwU := hsub (sphere_subset_closedBall hw)
      have hwR : ‖w‖=R := by simpa [mem_sphere,dist_zero_right] using hw
      have hp := congrArg norm (hfg w hwU)
      rw [norm_mul,hwR] at hp
      have hh := mul_le_mul_of_nonneg_right (hbig w hw).le (norm_nonneg (g w))
      rw [hp] at hh
      have hdiv : ‖g w‖/e ≤ R := by simpa [M,div_eq_mul_inv,mul_comm] using hh
      have hmul := (div_le_iff₀ he).mp hdiv
      nlinarith [mul_nonneg he.le (show 0≤1-R by linarith)]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hg.diffContOnCl_ball hsub) (fun w hw => hb w (frontier_ball_subset_sphere hw))
    rw [closure_ball _ hRp.ne']
    exact closedBall_subset_closedBall hrR.le hz
  rcases hfree with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hlo : r < R₁-d/2 := by dsimp [R₁]; linarith
    have hhi : R₁+d/2 < 1 := by dsimp [R₁,d]; linarith
    exact hfinish R₁ hr₁ h₁ (H₁ f (hf.mono (hU R₁ hlo hhi))
      (hOmit R₁ hlo hhi ha hb) (hdisc R₁ h₁) (hD₁D.trans_lt hlarge))
  · have hlo : r < R₂-d/2 := by dsimp [R₂]; linarith
    have hhi : R₂+d/2 < 1 := by dsimp [R₂,d]; linarith
    exact hfinish R₂ hr₂ h₂ (H₂ f (hf.mono (hU R₂ hlo hhi))
      (hOmit R₂ hlo hhi ha hb) (hdisc R₂ h₂) (hD₂D.trans_lt hlarge))
  · have hlo : r < R₃-d/2 := by dsimp [R₃]; linarith
    have hhi : R₃+d/2 < 1 := by dsimp [R₃,d]; linarith
    exact hfinish R₃ hr₃ h₃ (H₃ f (hf.mono (hU R₃ hlo hhi))
      (hOmit R₃ hlo hhi ha hb) (hdisc R₃ h₃) (hD₃D.trans_lt hlarge))

end NoWanderingDomains

#print axioms NoWanderingDomains.circleTube_radial
#print axioms NoWanderingDomains.circleTube_preconnected
#print axioms NoWanderingDomains.goldberg_global_reciprocal_smallness
