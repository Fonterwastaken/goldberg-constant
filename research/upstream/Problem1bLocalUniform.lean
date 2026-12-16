import Problem1bBulkConvergence

namespace Goldberg1bPortable
open Filter Set Metric Complex
open scoped Topology
set_option maxHeartbeats 1500000

/-- Continuous composition on compact subsets with the limit's image
    contained in the open domain of the outer function. -/
theorem continuous_comp_local_limit {F : ℕ → ℂ → ℂ} {g T : ℂ → ℂ}
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hT : ContinuousOn T V) (hg : ContinuousOn g U) (hmap : MapsTo g U V)
    (h : TendstoLocallyUniformlyOn F g atTop U) :
    TendstoLocallyUniformlyOn (fun n z => T (F n z)) (fun z => T (g z)) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at h ⊢
  intro K hKU hK
  have hGK : IsCompact (g '' K) := hK.image_of_continuousOn (hg.mono hKU)
  have hGV : g '' K⊆V := image_subset_iff.mpr (fun z hz => hmap (hKU hz))
  obtain ⟨d,hd,hsub⟩ := hGK.exists_cthickening_subset_open hV hGV
  have huc : UniformContinuousOn T (cthickening d (g '' K)) :=
    hGK.cthickening.uniformContinuousOn_of_continuous (hT.mono hsub)
  have hu := h K hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro e he
  obtain ⟨d',hd',huc'⟩ := Metric.uniformContinuousOn_iff.mp huc e he
  filter_upwards [hu (min d d') (lt_min hd hd')] with n hn z hz
  have hz1 := hn z hz
  have hgmem : g z ∈ cthickening d (g '' K) :=
    mem_cthickening_of_dist_le (g z) (g z) d _ (mem_image_of_mem g hz) (by simpa using hd.le)
  have hFmem := mem_cthickening_of_dist_le (F n z) (g z) d _
    (mem_image_of_mem g hz) (by rw [dist_comm]; exact (hz1.trans_le (min_le_left _ _)).le)
  exact huc' _ hgmem _ hFmem (hz1.trans_le (min_le_right _ _))

end Goldberg1bPortable

#print axioms Goldberg1bPortable.continuous_comp_local_limit
