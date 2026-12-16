import R83MontelDichotomy
import Goldberg.R82LimitMultiplicity
import NoWanderingDomains.NormalFamilies.Montel

namespace Goldberg
open Complex Metric Set Filter OnePoint NoWanderingDomains
open scoped Topology
noncomputable section

/-- Spherical compactness plus the actual winding obstruction imply
a uniform Euclidean bound on every enclosing circle. The proof uses
a moving-point subsequence, rather than assuming a Euclidean limit. -/
theorem r83_circle_bounded (r R : ℝ) (hrR : r<R) (hR : 0<R) (hR1 : R<1) :
    ∃ M : ℝ, ∀ c : Configuration,c.Encloses r →
      ∀ z∈sphere (0:ℂ) R,‖c.f z‖≤M := by
  classical
  by_contra! h
  choose c hc z hz hbig using fun n : ℕ => h (n:ℝ)
  let U := outerAnnulus r
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hs : sphere (0:ℂ) R ⊆ U := by
    intro w hw
    have he : ‖w‖=R := by simpa [mem_sphere,dist_zero_right] using hw
    exact ⟨by rw [he]; exact hrR,by rw [he]; exact hR1⟩
  let seq : ℕ → ((fun f : ℂ → ℂ => fun w => (f w:ℂ̂)) '' enclosingFamily r) :=
    fun n => ⟨fun w => ((c n).f w:ℂ̂),⟨(c n).f,⟨c n,hc n,rfl⟩,rfl⟩⟩
  obtain ⟨φ,hφ,g,hlim⟩ := r50_configuration_normal r seq
  have hlim' : TendstoLocallyUniformlyOn (fun n w => ((c (φ n)).f w:ℂ̂)) g atTop U := hlim
  have hhol (n : ℕ) : DifferentiableOn ℂ (c n).f U := by
    apply (c n).holomorphic.mono
    intro w hw
    exact mem_ball_zero_iff.mpr hw.2
  have homit (n : ℕ) (w : ℂ) (hw : w∈U) : (c n).f w≠0 ∧ (c n).f w≠1 := by
    have hwd : w∈disk := mem_ball_zero_iff.mpr hw.2
    exact ⟨fun he => (not_le_of_gt hw.1) ((hc n).1 w (((c n).zeros_spec w).2 ⟨hwd,he⟩)),
      fun he => (not_le_of_gt hw.1) ((hc n).2 w (((c n).ones_spec w).2 ⟨hwd,he⟩))⟩
  have hfin := r83_no_infty_on_circle hU (fun n => hhol (φ n))
    (fun n => homit (φ n)) hlim' R hR hs
    (fun n => r46_boundary_not_infinity (c (φ n)) r R (hc (φ n)) hrR hR hR1)
  obtain ⟨w,hw,ψ,hψ,hzlim⟩ := (isCompact_sphere (0:ℂ) R).tendsto_subseq
    (x := fun n => z (φ n)) (fun n => hz (φ n))
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hU w (hs hw)
  obtain ⟨χ,hχ,hcase⟩ := r83_ball_dichotomy
    (fun n => (hhol (φ (ψ n))).mono hball)
    (fun n a ha => homit (φ (ψ n)) a (hball ha))
  have hcenter := ((hlim'.tendsto_at (hs hw)).comp hψ.tendsto_atTop).comp hχ.tendsto_atTop
  rcases hcase with hcase|⟨F,hF⟩
  · have he := tendsto_nhds_unique hcenter (hcase.tendsto_at (mem_ball_self hρ))
    exact hfin w hw he
  · have hFhol := hF.differentiableOn
      (Filter.Eventually.of_forall fun n => (hhol (φ (ψ (χ n)))).mono hball)
      isOpen_ball
    have hFcont := hFhol.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hρ))
    have hmove : Tendsto (fun n => z (φ (ψ (χ n)))) atTop (𝓝 w) :=
      hzlim.comp hχ.tendsto_atTop
    have hclose : ∀ᶠ n in atTop, z (φ (ψ (χ n)))∈closedBall w (ρ/2) :=
      hmove.eventually_mem (closedBall_mem_nhds _ (half_pos hρ))
    have hsmall : closedBall w (ρ/2) ⊆ ball w ρ :=
      closedBall_subset_ball (by linarith)
    have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hF
      (closedBall w (ρ/2)) hsmall (isCompact_closedBall _ _)
    have hε := (Metric.tendstoUniformlyOn_iff.mp huni) 1 (by norm_num)
    have hFmove := hFcont.tendsto.comp hmove
    have hFε := (Metric.tendsto_nhds.mp hFmove) 1 (by norm_num)
    have hlarge : ∀ᶠ n : ℕ in atTop, ‖F w‖+2<(n:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    obtain ⟨n,hn,hu,hv,hl⟩ := (hclose.and (hε.and (hFε.and hlarge))).exists
    have he1 : ‖(c (φ (ψ (χ n)))).f (z (φ (ψ (χ n))))-F (z (φ (ψ (χ n))))‖<1 := by
      simpa only [dist_eq_norm,norm_sub_rev] using hu _ hn
    have he2 : ‖F (z (φ (ψ (χ n))))-F w‖<1 := by
      simpa only [dist_eq_norm,norm_sub_rev] using hv
    let j := φ (ψ (χ n))
    have hj : n≤j := (hχ.id_le n).trans ((hψ.id_le _).trans (hφ.id_le _))
    have hnj : (n:ℝ)≤(j:ℝ) := by exact_mod_cast hj
    have htr := norm_sub_le ((c j).f (z j)-F (z j)) (-F (z j))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at htr
    have htr' := norm_sub_le (F (z j)-F w) (-F w)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at htr'
    have hb := hbig j
    change ‖(c j).f (z j)-F (z j)‖<1 at he1
    change ‖F (z j)-F w‖<1 at he2
    linarith only [htr,htr',hb,hnj,hl,he1,he2]

/-- Every compact interior set is bounded uniformly across the
enclosing configurations, by the maximum principle on a slightly
larger enclosing circle. -/
theorem r83_disk_bounded (r : ℝ) (hr : r<1) :
    LocallyUniformlyBounded (enclosingFamily r) disk := by
  intro K hK hcompact
  by_cases hne : K.Nonempty
  · obtain ⟨z,hz,hmax⟩ := hcompact.exists_isMaxOn hne continuous_norm.continuousOn
    have hz1 : ‖z‖<1 := mem_ball_zero_iff.mp (hK hz)
    let R : ℝ := (max r ‖z‖+1)/2
    have hm : max r ‖z‖<1 := max_lt_iff.mpr ⟨hr,hz1⟩
    have hR : 0<R := by dsimp [R]; linarith [norm_nonneg z,le_max_right r ‖z‖]
    have hrR : r<R := by dsimp [R]; linarith [le_max_left r ‖z‖]
    have hR1 : R<1 := by dsimp [R]; linarith
    have hzR : ‖z‖<R := by dsimp [R]; linarith [le_max_right r ‖z‖]
    obtain ⟨M,hM⟩ := r83_circle_bounded r R hrR hR hR1
    refine ⟨M,?_⟩
    rintro f ⟨c,hc,rfl⟩ w hw
    have hwR : w∈closedBall (0:ℂ) R := by
      rw [mem_closedBall,dist_zero_right]
      exact (hmax hw).trans hzR.le
    exact r77_closedBall_bound c.f R M hR hR1 c.holomorphic (hM c hc) w hwR
  · refine ⟨0,?_⟩
    intro f hf z hz
    exact False.elim (hne ⟨z,hz⟩)

/-- The actual enclosing configurations now form a Euclidean normal
family on the entire disk. The winding obstruction is what upgrades
the initially spherical Montel theorem. -/
theorem r83_disk_normal (r : ℝ) (hr : r<1) : IsNormal (enclosingFamily r) disk := by
  apply montel_locallyBounded isOpen_ball (r83_disk_bounded r hr)
  rintro f ⟨c,hc,rfl⟩
  exact c.holomorphic

end
end Goldberg

#print axioms Goldberg.r83_circle_bounded
#print axioms Goldberg.r83_disk_bounded
#print axioms Goldberg.r83_disk_normal
