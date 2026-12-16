import Problem1bSchottky

/- Propagation of the Euclidean Schottky bound, without any classification
   of moving exceptional points or spherical limits. -/
namespace NoWanderingDomains
open Complex Metric Set Filter
open scoped Topology

theorem goldberg_schottky_ball (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), 0 < R →
      DifferentiableOn ℂ f (ball c R) →
      (∀ z ∈ ball c R, f z ≠ 0 ∧ f z ≠ 1) →
      ‖f c‖ ≤ M → ∀ z ∈ closedBall c (R/2), ‖f z‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := goldberg_schottky_half M hM
  refine ⟨C,hC,?_⟩
  intro f c R hR hd hn hc z hz
  let A : ℂ → ℂ := fun w => c+(R:ℂ)*w
  have hA : Differentiable ℂ A := by dsimp [A]; fun_prop
  have hmap : MapsTo A (ball (0 : ℂ) 1) (ball c R) := by
    intro w hw
    rw [mem_ball,dist_eq_norm]
    have he : A w-c=(R:ℂ)*w := by dsimp [A]; ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_lt_iff_lt_one_right hR).mpr (mem_ball_zero_iff.mp hw)
  let g : ℂ → ℂ := f ∘ A
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hd.comp hA.differentiableOn hmap
  have hgn (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : g w ≠ 0 ∧ g w ≠ 1 := hn _ (hmap hw)
  have hg0 : ‖g 0‖ ≤ M := by simpa [g,A] using hc
  let w := (z-c)/(R:ℂ)
  have hRc : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hw : ‖w‖ ≤ 1/2 := by
    dsimp [w]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    rw [mem_closedBall,dist_eq_norm] at hz
    exact (div_le_iff₀ hR).mpr (by linarith)
  have hAw : A w=z := by dsimp [A,w]; field_simp [hRc] <;> ring
  have hb := h g hg hgn hg0 w hw
  change ‖f (A w)‖ ≤ C at hb
  rwa [hAw] at hb

/-- Boundedness at a single point propagates to a neighborhood, with a
    constant shared by the entire family. -/
theorem goldberg_family_bound_near {U : Set ℂ} (hU : IsOpen U)
    (F : Set (ℂ → ℂ))
    (hhol : ∀ f ∈ F, DifferentiableOn ℂ f U)
    (homit : ∀ f ∈ F, ∀ z ∈ U, f z ≠ 0 ∧ f z ≠ 1)
    (c : ℂ) (hc : c ∈ U) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ f ∈ F, ‖f c‖ ≤ M) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ball c R ⊆ U ∧
      ∀ f ∈ F, ∀ z ∈ ball c R, ‖f z‖ ≤ C := by
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU c hc
  obtain ⟨C,hC,h⟩ := goldberg_schottky_ball M hM
  refine ⟨R/2,C,half_pos hR,hC,(ball_subset_ball (by linarith)).trans hRU,?_⟩
  intro f hf z hz
  exact h f c R hR ((hhol f hf).mono hRU)
    (fun w hw => homit f hf w (hRU hw)) (hbound f hf) z (ball_subset_closedBall hz)

/-- Propagation throughout a connected open domain. The proof is a
    relative open-and-closed argument with local Schottky bounds. -/
theorem goldberg_family_bound_pointwise {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) (F : Set (ℂ → ℂ))
    (hhol : ∀ f ∈ F, DifferentiableOn ℂ f U)
    (homit : ∀ f ∈ F, ∀ z ∈ U, f z ≠ 0 ∧ f z ≠ 1)
    (c : ℂ) (hc : c ∈ U) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ f ∈ F, ‖f c‖ ≤ M) :
    ∀ z ∈ U, ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ F, ‖f z‖ ≤ C := by
  let E : Set ℂ := {z | z ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ F, ‖f z‖ ≤ C}
  have hcE : c ∈ E := ⟨hc,M,hM,hbound⟩
  have hEopen : IsOpen E := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨hxU,C,hC,hxbound⟩ := hx
    obtain ⟨R,D,hR,hD,hRU,h⟩ :=
      goldberg_family_bound_near hU F hhol homit x hxU C hC hxbound
    exact ⟨R,hR,fun y hy => ⟨hRU hy,D,hD,fun f hf => h f hf y hy⟩⟩
  have hclosure : closure E ∩ U ⊆ E := by
    intro x hx
    obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU x hx.2
    obtain ⟨y,hy,hyx⟩ := Metric.mem_closure_iff.mp hx.1 (R/4) (by positivity)
    have hxy : dist x y < R/4 := hyx
    obtain ⟨hyU,C,hC,hybound⟩ := hy
    have hball : ball y (R/2) ⊆ U := by
      intro z hz
      apply hRU
      rw [mem_ball] at hz ⊢
      have hh := dist_triangle z y x
      rw [dist_comm y x] at hh
      linarith
    obtain ⟨D,hD,h⟩ := goldberg_schottky_ball C hC
    refine ⟨hx.2,D,hD,?_⟩
    intro f hf
    apply h f y (R/2) (half_pos hR) ((hhol f hf).mono hball)
      (fun z hz => homit f hf z (hball hz)) (hybound f hf) x
    rw [mem_closedBall]
    linarith
  have hsub := hconn.subset_of_closure_inter_subset hEopen ⟨c,hc,hcE⟩ hclosure
  intro z hz
  exact (hsub hz).2

/-- The uniform version on an arbitrary compact subset. -/
theorem goldberg_family_bound_compact {U K : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) (hK : IsCompact K) (hKU : K ⊆ U)
    (F : Set (ℂ → ℂ))
    (hhol : ∀ f ∈ F, DifferentiableOn ℂ f U)
    (homit : ∀ f ∈ F, ∀ z ∈ U, f z ≠ 0 ∧ f z ≠ 1)
    (c : ℂ) (hc : c ∈ U) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ f ∈ F, ‖f c‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ F, ∀ z ∈ K, ‖f z‖ ≤ C := by
  classical
  have hp := goldberg_family_bound_pointwise hU hconn F hhol homit c hc M hM hbound
  by_contra hn
  have hfail (n : ℕ) : ∃ f ∈ F, ∃ z ∈ K, (n:ℝ) < ‖f z‖ := by
    by_contra he
    apply hn
    refine ⟨n,Nat.cast_nonneg n,?_⟩
    intro f hf z hz
    exact le_of_not_gt (fun h => he ⟨f,hf,z,hz,h⟩)
  choose f hf z hz hlarge using hfail
  obtain ⟨x,hx,φ,hφ,hlim⟩ := hK.tendsto_subseq (x := z) hz
  obtain ⟨D,hD,hxbound⟩ := hp x (hKU hx)
  obtain ⟨R,C,hR,hC,_,hnear⟩ :=
    goldberg_family_bound_near hU F hhol homit x (hKU hx) D hD hxbound
  have hev := hlim.eventually_mem (Metric.ball_mem_nhds x hR)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨m,hm⟩ := exists_nat_gt C
  let k := max N m
  have hk : N ≤ k := le_max_left _ _
  have hkm : m ≤ φ k := (le_max_right _ _).trans (hφ.id_le k)
  have hh := hnear (f (φ k)) (hf (φ k)) (z (φ k)) (hN k hk)
  have hcast : (m:ℝ) ≤ (φ k:ℝ) := by exact_mod_cast hkm
  linarith [hlarge (φ k)]

end NoWanderingDomains

#print axioms NoWanderingDomains.goldberg_schottky_ball
#print axioms NoWanderingDomains.goldberg_family_bound_near
#print axioms NoWanderingDomains.goldberg_family_bound_pointwise
#print axioms NoWanderingDomains.goldberg_family_bound_compact
