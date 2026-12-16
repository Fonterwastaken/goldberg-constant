import Problem1bBulkInputs

/- Compactness and uniqueness complete the bulk convergence argument on
   the actual logarithmic factors. -/
namespace Goldberg1bPortable
open Filter Set Metric Complex NoWanderingDomains
open scoped Topology BigOperators
set_option maxHeartbeats 1500000

theorem normalizedLog_ray_envelope (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (x e : ℝ) (hx : 0<x) (hx1 : x<1) (he : 0<e) :
    ∀ᶠ n in atTop, (normalizedLog S H n (x:ℂ)).re≤(1-x)/(2*x)+e := by
  let c := min (x/2) (e*x^2/4)
  have hc : 0<c := lt_min (half_pos hx) (by positivity)
  have hcx2 : c≤x/2 := min_le_left _ _
  have hcx : c<x := hcx2.trans_lt (by linarith)
  have hcE : c≤e*x^2/4 := min_le_right _ _
  have hden : 0<2*x*(x-c) := by positivity
  have heq : (1-c)*(1-x)/(2*(x-c))-(1-x)/(2*x)=c*(1-x)^2/(2*x*(x-c)) := by
    have hxc : x-c ≠ 0 := sub_ne_zero.mpr (ne_of_gt hcx)
    field_simp [hx.ne',hxc] <;> ring
  have hsq : (1-x)^2≤1 := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1.le)]
  have hmul := mul_le_mul_of_nonneg_left hsq hc.le
  have hden2 : x^2≤2*x*(x-c) := by nlinarith [mul_le_mul_of_nonneg_left hcx2 hx.le]
  have hfrac : c*(1-x)^2/(2*x*(x-c))≤e/4 := by
    apply (div_le_iff₀ hden).mpr
    have hh := mul_le_mul_of_nonneg_left hden2 (show 0≤e/4 by positivity)
    linarith only [hmul,hcE,hh]
  filter_upwards [normalizedLog_ray_cutoff S H hH c x (e/2) hc hcx hx1 (half_pos he)] with n hn
  linarith only [hn,heq,hfrac,he]

/-- Eventual uniform boundedness on every compact subdisk. -/
theorem normalizedLog_eventual_bound (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (K : Set ℂ) (hK : IsCompact K) (hKU : K⊆disk) :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ n in atTop, ∀ z∈K, ‖normalizedLog S H n z‖≤B := by
  rcases K.eq_empty_or_nonempty with hE|hN
  · exact ⟨0,le_rfl,Eventually.of_forall (by simp [hE])⟩
  obtain ⟨z₀,hz₀,hmax⟩ := hK.exists_isMaxOn hN continuous_norm.continuousOn
  let r := ‖z₀‖
  let R := (r+1)/2
  have hr : 0≤r := norm_nonneg _
  have hr1 : r<1 := hKU hz₀
  have hR : 0<R := by dsimp [R]; linarith
  have hrR : r<R := by dsimp [R]; linarith
  have hR1 : R<1 := by dsimp [R]; linarith
  let t := r/R
  have ht : 0≤t := div_nonneg hr hR.le
  have ht1 : t<1 := (div_lt_one hR).mpr hrR
  let B := (1+t)/(1-t)
  have hB : 0≤B := div_nonneg (by linarith) (sub_nonneg.mpr ht1.le)
  refine ⟨B,hB,?_⟩
  filter_upwards [normalizedLog_positive S H hH R hR hR1] with n hn
  let F := normalizedLog S H n
  let G : ℂ → ℂ := fun z => (F z-1)/(F z+1)
  have hF0 : F 0=1 := normalizedLog_zero S H hH n hn.1.ne'
  have hG0 : G 0=0 := by simp [G,hF0]
  have hFhol : DifferentiableOn ℂ F (ball (0:ℂ) R) := by
    apply (normalizedLog_holomorphic S H hH n).mono
    rw [disk_eq_ball]
    exact ball_subset_ball hR1.le
  have hpos (z : ℂ) (hz : z∈ball (0:ℂ) R) : 0<(F z).re := hn.2 z (ball_subset_closedBall hz)
  have hden (z : ℂ) (hz : z∈ball (0:ℂ) R) : F z+1≠0 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    linarith [hpos z hz]
  have hGhol : DifferentiableOn ℂ G (ball (0:ℂ) R) := (hFhol.sub_const _).div (hFhol.add_const _) hden
  have hmaps : MapsTo G (ball (0:ℂ) R) (closedBall (G 0) 1) := by
    intro z hz
    rw [hG0,mem_closedBall_zero_iff]
    exact (Goldberg1bHarnack.cayley_norm_lt_one (F z) 1 (hpos z hz) one_pos).le
  intro z hz
  have hzr : ‖z‖≤r := hmax hz
  have hzR : z∈ball (0:ℂ) R := mem_ball_zero_iff.mpr (hzr.trans_lt hrR)
  have hg := Complex.dist_le_div_mul_dist_of_mapsTo_ball hGhol hmaps hzR
  rw [hG0,dist_zero_right,dist_zero_right] at hg
  have hGt : ‖G z‖≤t := by
    have hh := mul_le_mul_of_nonneg_left hzr (show 0≤1/R by positivity)
    calc
      ‖G z‖ ≤ (1/R)*‖z‖ := hg
      _ ≤ (1/R)*r := hh
      _ = t := by simp [t,div_eq_mul_inv,mul_comm]
  change ‖(F z-1)/(F z+1)‖≤t at hGt
  rw [norm_div] at hGt
  have hh := (div_le_iff₀ (norm_pos_iff.mpr (hden z hzR))).mp hGt
  have hlo := norm_sub_norm_le (F z) (1:ℂ)
  have hhi := norm_add_le (F z) (1:ℂ)
  rw [norm_one] at hlo hhi
  have hm := mul_le_mul_of_nonneg_left hhi ht
  change ‖F z‖≤B
  apply (le_div_iff₀ (sub_pos.mpr ht1)).mpr
  nlinarith only [hh,hlo,hm]

/-- Include the finitely many early terms, to invoke ordinary Montel
    rather than an asymptotic variant. -/
theorem normalizedLog_family_bounded (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) :
    LocallyUniformlyBounded (range (normalizedLog S H)) disk := by
  intro K hKU hK
  obtain ⟨B,hB,he⟩ := normalizedLog_eventual_bound S H hH K hK hKU
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
  classical
  have hC (n : ℕ) : ∃ C : ℝ, ∀ z∈K, ‖normalizedLog S H n z‖≤C :=
    hK.exists_bound_of_continuousOn ((normalizedLog_holomorphic S H hH n).continuousOn.mono hKU)
  choose C hC using hC
  refine ⟨max B (∑ n∈Finset.range N,max (C n) 0),?_⟩
  rintro f ⟨n,rfl⟩ z hz
  by_cases hn : N≤n
  · exact (hN n hn z hz).trans (le_max_left _ _)
  · have hi : n∈Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hn)
    have hh : max (C n) 0≤∑ i∈Finset.range N,max (C i) 0 :=
      Finset.single_le_sum (fun i hi => le_max_right (C i) 0) hi
    exact (hC n z hz).trans ((le_max_left _ _).trans (hh.trans (le_max_right _ _)))

theorem normalizedLog_normal (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) : IsNormal (range (normalizedLog S H)) disk :=
  montel_locallyBounded disk_open (normalizedLog_family_bounded S H hH)
    (by rintro f ⟨n,rfl⟩; exact normalizedLog_holomorphic S H hH n)

theorem normalizedLog_subsequence_unique (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) (ι : ℕ → ℕ) (hι : Tendsto ι atTop atTop)
    (g : ℂ → ℂ) (hg : TendstoLocallyUniformlyOn (fun n => normalizedLog S H (ι n)) g atTop disk) :
    EqOn g (fun z => (1-z)/(1+z)) disk := by
  have hgd := hg.differentiableOn (Eventually.of_forall (fun n => normalizedLog_holomorphic S H hH (ι n))) disk_open
  have h0U : (0:ℂ)∈disk := by simp [disk]
  have h0 := hg.tendsto_at h0U
  have h0' : ∀ᶠ n in atTop, normalizedLog S H (ι n) 0=1 := hι.eventually
    ((normalizedLog_positive S H hH (1/2) (by norm_num) (by norm_num)).mono
      (fun n hn => normalizedLog_zero S H hH n hn.1.ne'))
  have hg0 : g 0=1 := tendsto_nhds_unique_of_eventuallyEq h0 tendsto_const_nhds h0'
  have hp (z : ℂ) (hz : z∈disk) : 0≤(g z).re := by
    let R := (‖z‖+1)/2
    have hR : 0<R := by dsimp [R]; linarith [norm_nonneg z]
    have hR1 : R<1 := by dsimp [R]; linarith [show ‖z‖<1 from hz]
    have hzR : z∈closedBall (0:ℂ) R := mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith [show ‖z‖<1 from hz])
    have hh := hι.eventually (normalizedLog_positive S H hH R hR hR1)
    have hlim := Complex.continuous_re.continuousAt.tendsto.comp (hg.tendsto_at hz)
    exact ge_of_tendsto hlim (hh.mono (fun n hn => (hn.2 z hzR).le))
  have hray (x : ℝ) (hx : 0<x) (hx1 : x<1) : (g (x:ℂ)).re≤(1-x)/(2*x) := by
    have hxU : (x:ℂ)∈disk := by simpa [disk,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] using hx1
    by_contra! hbad
    let e := ((g (x:ℂ)).re-(1-x)/(2*x))/2
    have he : 0<e := by dsimp [e]; linarith
    have hlim := Complex.continuous_re.continuousAt.tendsto.comp (hg.tendsto_at hxU)
    have hevent := hι.eventually (normalizedLog_ray_envelope S H hH x e hx hx1 he)
    have hh := le_of_tendsto hlim hevent
    dsimp [e] at hh
    linarith
  rw [disk_eq_ball] at hgd hp ⊢
  exact Goldberg1bBulk.unique_bulk_profile g hgd hg0 hp hray

/-- Every subsequence has a further subsequence converging to the same
    profile; hence the entire actual sequence converges locally uniformly. -/
theorem extreme_bulk_profile (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (hH : LogFactor S H) :
    TendstoLocallyUniformlyOn (normalizedLog S H) (fun z => (1-z)/(1+z)) atTop disk := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact disk_open]
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  by_contra hbad
  have hfail (N : ℕ) : ∃ n≥N, ∃ z∈K,
      e≤dist ((1-z)/(1+z)) (normalizedLog S H n z) := by
    by_contra hN
    apply hbad
    apply Filter.eventually_atTop.mpr
    refine ⟨N,?_⟩
    intro n hn z hz
    exact lt_of_not_ge (fun hh => hN ⟨n,hn,z,hz,hh⟩)
  choose j hj z hz hfail' using hfail
  obtain ⟨φ,hφ,g,hg⟩ := normalizedLog_normal S H hH
    (fun n => ⟨normalizedLog S H (j n),⟨j n,rfl⟩⟩)
  change TendstoLocallyUniformlyOn (fun n => normalizedLog S H (j (φ n))) g atTop disk at hg
  have hι : Tendsto (fun n => j (φ n)) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hn.trans ((hφ.id_le n).trans (hj (φ n)))
  have heq := normalizedLog_subsequence_unique S H hH _ hι g hg
  have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact disk_open).mp hg K hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at huni
  have hevent := huni e he
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hevent
  have hh := hN N le_rfl (z (φ N)) (hz (φ N))
  rw [heq (hKU (hz (φ N)))] at hh
  exact (not_lt_of_ge (hfail' (φ N))) hh

end Goldberg1bPortable

#print axioms Goldberg1bPortable.normalizedLog_ray_envelope
#print axioms Goldberg1bPortable.normalizedLog_eventual_bound
#print axioms Goldberg1bPortable.normalizedLog_family_bounded
#print axioms Goldberg1bPortable.normalizedLog_subsequence_unique
#print axioms Goldberg1bPortable.extreme_bulk_profile
