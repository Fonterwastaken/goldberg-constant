import Problem1bAnalytic

/- A reusable exact simple-zero persistence lemma. It replaces the use of
   Rouché by the previously verified Banach fixed-point argument. -/
namespace Goldberg1bStableZero
open Set Metric Filter Complex Goldberg1bAnalytic
open scoped Topology

theorem unique_simple_zero_of_estimates (G : ℂ → ℂ) (c A : ℂ) (d : ℝ)
    (hd : 0 < d) (hA : A≠0)
    (hhol : ∀ z∈closedBall c d, DifferentiableAt ℂ G z)
    (hval : ‖G c‖/‖A‖ < d/2)
    (hder : ∀ z∈closedBall c d, ‖deriv G z-A‖ ≤ ‖A‖/2) :
    ∃ w∈ball c d, G w=0 ∧ deriv G w≠0 ∧
      ∀ z∈closedBall c d, G z=0 → z=w := by
  let k : ℂ → ℂ := fun z => z-G (c+z)/A
  have hAp := norm_pos_iff.mpr hA
  have hshift (z : ℂ) (hz : z∈closedBall (0:ℂ) d) : c+z∈closedBall c d := by
    rw [mem_closedBall,dist_eq_norm]
    have he : c+z-c=z := by ring
    rw [he]
    simpa [mem_closedBall,dist_zero_right] using hz
  have hkd (z : ℂ) (hz : z∈closedBall (0:ℂ) d) :
      HasDerivAt k (1-deriv G (c+z)/A) z := by
    have hh := ((hhol _ (hshift z hz)).hasDerivAt).comp z ((hasDerivAt_id z).const_add c)
    have hcomp : HasDerivAt (fun w : ℂ => G (c+w)) (deriv G (c+z)) z := by simpa [Function.comp_def] using hh
    exact (hasDerivAt_id z).sub (hcomp.div_const A)
  have hkhol (z : ℂ) (hz : z∈closedBall (0:ℂ) d) : DifferentiableAt ℂ k z := (hkd z hz).differentiableAt
  have hkb (z : ℂ) (hz : z∈closedBall (0:ℂ) d) : ‖deriv k z‖ ≤ 1/2 := by
    rw [(hkd z hz).deriv]
    have he : (1:ℂ)-deriv G (c+z)/A = -(deriv G (c+z)-A)/A := by field_simp [hA] <;> ring
    rw [he,norm_div,norm_neg]
    apply (div_le_iff₀ hAp).mpr
    have hh := hder (c+z) (hshift z hz)
    linarith
  have hk0 : ‖k 0‖ < d/2 := by simpa [k,norm_div] using hval
  have hkm (z : ℂ) (hz : z∈closedBall (0:ℂ) d) : ‖k z‖ < d := by
    have h0 : (0:ℂ)∈closedBall (0:ℂ) d := mem_closedBall_self hd.le
    have hh := (convex_closedBall (0:ℂ) d).norm_image_sub_le_of_norm_deriv_le hkhol hkb h0 hz
    rw [sub_zero] at hh
    have hn : ‖z‖ ≤ d := by simpa [mem_closedBall,dist_zero_right] using hz
    have hnorm := norm_sub_norm_le (k z) (k 0)
    linarith
  obtain ⟨y,hy,hyfix,hyder,hyuniq⟩ := unique_fixed_point_disk k d hd hkhol hkm hkb
  let w := c+y
  have hyS : y∈closedBall (0:ℂ) d := mem_closedBall_zero_iff.mpr hy.le
  have hw : w∈ball c d := by
    rw [mem_ball,dist_eq_norm]
    have he : w-c=y := by dsimp [w]; ring
    rwa [he]
  have hwzero : G w=0 := by
    change y-G (c+y)/A=y at hyfix
    have hh : G (c+y)/A=0 := by linear_combination -hyfix
    exact (div_eq_zero_iff.mp hh).resolve_right hA
  have hwder : deriv G w≠0 := by
    intro he
    have hh := (hkd y hyS).deriv
    change deriv k y=1-deriv G w/A at hh
    simp [he] at hh
    exact hyder hh
  refine ⟨w,hw,hwzero,hwder,?_⟩
  intro z hz hz0
  let v := z-c
  have hv : v∈closedBall (0:ℂ) d := by
    rw [mem_closedBall,dist_zero_right]
    simpa [v,mem_closedBall,dist_eq_norm] using hz
  have he : c+v=z := by dsimp [v]; ring
  have hvfix : k v=v := by simp [k,he,hz0]
  have hh := hyuniq v hv hvfix
  change z-c=y at hh
  dsimp [w]
  linear_combination hh

/-- Under locally uniform holomorphic convergence, a simple zero persists
    uniquely and simply in an arbitrarily small fixed closed disk. -/
theorem eventual_simple_zero {ι : Type*} {p : Filter ι} [p.NeBot]
    {U : Set ℂ} (hU : IsOpen U) {G : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn G g p U)
    (hhol : ∀ᶠ i in p, DifferentiableOn ℂ (G i) U)
    (c : ℂ) (hc : c∈U) (hzero : g c=0) (hder : deriv g c≠0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < ε ∧ closedBall c d⊆U ∧
      ∀ᶠ i in p, ∃ w∈ball c d, G i w=0 ∧ deriv (G i) w≠0 ∧
        ∀ z∈closedBall c d, G i z=0 → z=w := by
  let A := deriv g c
  have hA : 0 < ‖A‖ := norm_pos_iff.mpr hder
  have hgd := hconv.differentiableOn hhol hU
  have hcont : ContinuousAt (deriv g) c := (hgd.analyticAt (hU.mem_nhds hc)).deriv.continuousAt
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU c hc
  obtain ⟨δ,hδ,hδb⟩ := Metric.continuousAt_iff.mp hcont (‖A‖/4) (by positivity)
  let d := min (ε/2) (min (R/2) (δ/2))
  have hd : 0 < d := lt_min (half_pos he) (lt_min (half_pos hR) (half_pos hδ))
  have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
  have hdR : d < R := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hdδ : d < δ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hsub : closedBall c d⊆U := (closedBall_subset_ball hdR).trans hRU
  have hloc (z : ℂ) (hz : z∈closedBall c d) : ‖deriv g z-A‖ < ‖A‖/4 := by
    have hh := hδb (show dist z c < δ from (mem_closedBall.mp hz).trans_lt hdδ)
    simpa [dist_eq_norm,A] using hh
  have hdconv := hconv.deriv hhol hU
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hdconv
    (closedBall c d) hsub (isCompact_closedBall _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  have hcenter := hconv.tendsto_at hc
  rw [hzero,Metric.tendsto_nhds] at hcenter
  refine ⟨d,hd,hdε,hsub,?_⟩
  filter_upwards [hhol,hu (‖A‖/4) (by positivity),
    hcenter (d*‖A‖/4) (by positivity)] with i hi hdi hci
  have hval : ‖G i c‖/‖A‖ < d/2 := by
    have hh : ‖G i c‖ < d*‖A‖/4 := by simpa [dist_zero_right] using hci
    exact (div_lt_iff₀ hA).mpr (by nlinarith [mul_pos hd hA])
  have hder' (z : ℂ) (hz : z∈closedBall c d) : ‖deriv (G i) z-A‖ ≤ ‖A‖/2 := by
    have hh : ‖deriv (G i) z-deriv g z‖ < ‖A‖/4 := by
      simpa [Function.comp_apply,dist_eq_norm,norm_sub_rev] using hdi z hz
    have htri := norm_add_le (deriv (G i) z-deriv g z) (deriv g z-A)
    have heq : deriv (G i) z-deriv g z+(deriv g z-A)=deriv (G i) z-A := by ring
    rw [heq] at htri
    linarith [hloc z hz]
  exact unique_simple_zero_of_estimates (G i) c A d hd hder
    (fun z hz => hi.differentiableAt (hU.mem_nhds (hsub hz))) hval hder'

end Goldberg1bStableZero

#print axioms Goldberg1bStableZero.unique_simple_zero_of_estimates
#print axioms Goldberg1bStableZero.eventual_simple_zero
