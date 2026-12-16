import R83MontelDichotomy
import Goldberg.R82LimitMultiplicity
import Goldberg.Witness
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

/-- Exterior fibre enclosure of the Euclidean limit. Use Hurwitz
only on a small ball separated from the limiting radius; any
forbidden zero there would force a constant limit on the disk. -/
theorem r83_limit_enclosure (c : ℕ → Configuration) (r : ℕ → ℝ)
    (a : ℝ) (hr : Tendsto r atTop (𝓝 a)) (hc : ∀ n,(c n).Encloses (r n))
    (f : ℂ → ℂ) (hlim : TendstoLocallyUniformlyOn (fun n => (c n).f) f atTop disk)
    (hf : DifferentiableOn ℂ f disk) (hne : ∀ v,∃ w∈disk,f w≠v)
    (v : ℂ) (hv : v=0 ∨ v=1) :
    ∀ z∈disk,f z=v → ‖z‖≤a := by
  intro z hz hval
  by_contra! hbad
  let b := (a+‖z‖)/2
  have hb : a<b := by dsimp [b]; linarith
  have hbz : b<‖z‖ := by dsimp [b]; linarith
  have hopen : IsOpen (disk ∩ {w : ℂ | b<‖w‖}) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hopen z ⟨hz,hbz⟩
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hr.eventually_lt_const hb)
  have hsub : ball z ρ ⊆ disk := fun w hw => (hball hw).1
  let F : ℕ → ℂ → ℂ := fun n w => (c (n+N)).f w-v
  let g : ℂ → ℂ := fun w => f w-v
  have hseq : TendstoLocallyUniformlyOn (fun n => (c (n+N)).f) f atTop disk := by
    intro u hu x hx
    obtain ⟨t,ht,he⟩ := hlim u hu x hx
    refine ⟨t,ht,?_⟩
    exact (tendsto_add_atTop_nat N).eventually he
  have hshift : TendstoLocallyUniformlyOn F g atTop (ball z ρ) :=
    hurwitz4 (hseq.mono hsub) (uniformContinuous_id.sub uniformContinuous_const)
  have hzero (n : ℕ) (w : ℂ) (hw : w∈ball z ρ) : F n w≠0 := by
    intro he
    have hh : (c (n+N)).f w=v := sub_eq_zero.mp he
    have hrw := (hN (n+N) (Nat.le_add_left N n)).trans (hball hw).2
    rcases hv with hv|hv
    · have hmark := ((c (n+N)).zeros_spec w).2 ⟨hsub hw,hh.trans hv⟩
      exact (not_le_of_gt hrw) ((hc (n+N)).1 w hmark)
    · have hmark := ((c (n+N)).ones_spec w).2 ⟨hsub hw,hh.trans hv⟩
      exact (not_le_of_gt hrw) ((hc (n+N)).2 w hmark)
  have he := eqOn_zero_of_tendstoLocallyUniformlyOn_of_ne_zero isOpen_ball
    (convex_ball z ρ).isPreconnected
    (fun n => ((c (n+N)).holomorphic.sub_const v).mono hsub)
    hzero hshift (mem_ball_self hρ) (sub_eq_zero.mpr hval)
  have hg : AnalyticOnNhd ℂ g disk := fun w hw =>
    (hf.sub_const v).analyticAt (isOpen_ball.mem_nhds hw)
  have hloc : g =ᶠ[𝓝 z] 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with w hw
    exact he w hw
  have hconst := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0:ℂ) 1).isPreconnected hz hloc
  obtain ⟨w,hw,hneq⟩ := hne v
  exact hneq (sub_eq_zero.mp (hconst hw))

/-- Attainment along any actual minimizing sequence with a fixed
upper enclosure below 1. This constructs the limiting Configuration
and does not assume its existence, finite fibres or multiplicities. -/
theorem r83_attain_sequence (c : ℕ → Configuration) (r : ℕ → ℝ)
    (a r₀ : ℝ) (ha : a≤r₀) (hr₀ : r₀<1)
    (hr : Tendsto r atTop (𝓝 a))
    (hc : ∀ n,(c n).Encloses (r n)) (hcap : ∀ n,r n≤r₀) :
    ∃ d : Configuration,d.Encloses a := by
  have henc (n : ℕ) : (c n).Encloses r₀ :=
    ⟨fun z hz => ((hc n).1 z hz).trans (hcap n),
      fun z hz => ((hc n).2 z hz).trans (hcap n)⟩
  let seq : ℕ → enclosingFamily r₀ := fun n => ⟨(c n).f,c n,henc n,rfl⟩
  obtain ⟨φ,hφ,f,hlim⟩ := r83_disk_normal r₀ hr₀ seq
  have hlim' : TendstoLocallyUniformlyOn (fun n => (c (φ n)).f) f atTop disk := hlim
  have hf := hlim'.differentiableOn (Filter.Eventually.of_forall fun n => (c (φ n)).holomorphic) isOpen_ball
  let R : ℝ := (max r₀ 0+1)/2
  have hm : max r₀ 0<1 := max_lt_iff.mpr ⟨hr₀,by norm_num⟩
  have hR : 0<R := by dsimp [R]; linarith [le_max_right r₀ 0]
  have hrR : r₀<R := by dsimp [R]; linarith [le_max_left r₀ 0]
  have hR1 : R<1 := by dsimp [R]; linarith
  have hs : sphere (0:ℂ) R ⊆ disk :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hR1)
  have hun := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hlim'
    (sphere (0:ℂ) R) hs (isCompact_sphere _ _)
  have hne (v : ℂ) : ∃ w∈disk,f w≠v := by
    by_contra! he
    apply r77_no_constant_boundary (fun n => c (φ n)) r₀ R hR hR1 hrR
      (fun n => henc (φ n)) v
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hun) ε hε)
    refine ⟨N,?_⟩
    intro n hn w hw
    have hh := hN n hn w hw
    rw [he w (hs hw)] at hh
    exact (by simpa only [dist_eq_norm,norm_sub_rev] using hh : ‖(c (φ n)).f w-v‖<ε).le
  have hext (w : ℂ) (hw : w∈disk) (hv : f w=0 ∨ f w=1) : ‖w‖≤a := by
    rcases hv with h|h
    · exact r83_limit_enclosure (fun n => c (φ n)) (fun n => r (φ n)) a
        (hr.comp hφ.tendsto_atTop) (fun n => hc (φ n)) f hlim' hf hne 0 (Or.inl rfl) w hw h
    · exact r83_limit_enclosure (fun n => c (φ n)) (fun n => r (φ n)) a
        (hr.comp hφ.tendsto_atTop) (fun n => hc (φ n)) f hlim' hf hne 1 (Or.inr rfl) w hw h
  let m : ℂ → ℝ := fun w => min ‖f w‖ ‖f w-1‖
  have hmcont : ContinuousOn m (sphere (0:ℂ) R) :=
    ((hf.continuousOn.mono hs).norm).min (((hf.continuousOn.mono hs).sub continuousOn_const).norm)
  have hsp : (sphere (0:ℂ) R).Nonempty := by
    refine ⟨(R:ℂ),?_⟩
    simp [mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  obtain ⟨w,hw,hmmin⟩ := (isCompact_sphere (0:ℂ) R).exists_isMinOn hsp hmcont
  have hmw : 0<m w := by
    have hn : ‖w‖=R := by simpa [mem_sphere,dist_zero_right] using hw
    have h0 : f w≠0 := by
      intro he
      have hh := hext w (hs hw) (Or.inl he)
      rw [hn] at hh
      linarith
    have h1 : f w-1≠0 := by
      intro he
      have hh := hext w (hs hw) (Or.inr (sub_eq_zero.mp he))
      rw [hn] at hh
      linarith
    exact lt_min (norm_pos_iff.mpr h0) (norm_pos_iff.mpr h1)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hun) (m w) hmw)
  have hclose : ∀ z∈sphere (0:ℂ) R,‖(c (φ N)).f z-f z‖<min ‖f z‖ ‖f z-1‖ := by
    intro z hz
    have hh := hN N le_rfl z hz
    exact (by simpa only [dist_eq_norm,norm_sub_rev] using hh : ‖(c (φ N)).f z-f z‖<m w).trans_le (hmmin hz)
  obtain ⟨d,hdf,_,_,_⟩ := r82_limit_configuration f (c (φ N)) r₀ R hrR hR hR1 hf hne
    (fun z hz hv => (hext z hz hv).trans ha) (henc (φ N)) hclose
  refine ⟨d,?_,?_⟩
  · intro z hz
    have hh := (d.zeros_spec z).1 hz
    rw [hdf] at hh
    exact hext z hh.1 (Or.inl hh.2)
  · intro z hz
    have hh := (d.ones_spec z).1 hz
    rw [hdf] at hh
    exact hext z hh.1 (Or.inr hh.2)


/-- Actual attainment of Goldberg's A2, not conditional on an
externally supplied minimizing sequence or nonempty radius set. -/
theorem r83_A2_attained : ∃ c : Configuration,c.Encloses A₂ := by
  classical
  have hw : (1/2:ℝ)∈Radii := by
    refine ⟨witnessConfig,?_⟩
    constructor
    · intro z hz
      have hh : z=(1/2:ℂ) := by simpa [witnessConfig] using hz
      rw [hh,half_norm]
    · intro z hz
      have hh : z=(0:ℂ) := by simpa [witnessConfig] using hz
      rw [hh]
      norm_num
  have hnon : Radii.Nonempty := ⟨_,hw⟩
  have hle : A₂≤(1/2:ℝ) := csInf_le radii_bdd hw
  rcases lt_or_eq_of_le hle with hlt|heq
  · have hh (n : ℕ) : A₂<min (1/2:ℝ) (A₂+1/((n:ℝ)+1)) :=
      lt_min hlt (lt_add_of_pos_right _ (by positivity))
    have hex (n : ℕ) : ∃ r : ℝ,∃ c : Configuration,
        c.Encloses r ∧ r<min (1/2:ℝ) (A₂+1/((n:ℝ)+1)) := by
      obtain ⟨r,⟨c,hc⟩,hr⟩ := exists_lt_of_csInf_lt hnon (hh n)
      exact ⟨r,c,hc,hr⟩
    choose r c hc hr using hex
    have hlow (n : ℕ) : A₂≤r n := csInf_le radii_bdd ⟨c n,hc n⟩
    have hcap (n : ℕ) : r n≤(1/2:ℝ) := (hr n).le.trans (min_le_left _ _)
    have hlim0 : Tendsto (fun n : ℕ => A₂+1/((n:ℝ)+1)) atTop (𝓝 A₂) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := A₂)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim : Tendsto r atTop (𝓝 A₂) := by
      apply tendsto_order.mpr
      refine ⟨?_,?_⟩
      · intro l hl
        exact Filter.Eventually.of_forall fun n => hl.trans_le (hlow n)
      · intro u hu
        filter_upwards [hlim0.eventually_lt_const hu] with n hn
        exact ((hr n).trans_le (min_le_right _ _)).trans hn
    exact r83_attain_sequence c r A₂ (1/2) hle (by norm_num) hlim hc hcap
  · rw [heq]
    exact hw


end
end Goldberg

#print axioms Goldberg.r83_circle_bounded
#print axioms Goldberg.r83_disk_bounded
#print axioms Goldberg.r83_disk_normal

#print axioms Goldberg.r83_limit_enclosure
#print axioms Goldberg.r83_attain_sequence

#print axioms Goldberg.r83_A2_attained
