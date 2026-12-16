import Problem1bReleaseCore
import Problem1bSeriesIdentity

namespace Goldberg1bRelease
open Goldberg1bOrderRelease
open Filter Set
open scoped Topology BigOperators

/-- An explicitly conditional assembly helper. This is NOT the final
    rigidity declaration; the original series equality must be supplied
    by an unconditional theorem before the release gate can pass. -/
theorem rigidity_of_series_identity
    (hB : ∀ q : ℂ, ‖q‖<1 → B q=NoWanderingDomains.goldbergCyclicB q) : Rigidity := by
  intro S
  let T := S.toPortable
  obtain ⟨H,hH⟩ := Goldberg1bPortable.extreme_log_factor_exists T
  refine ⟨Goldberg1bPortable.extreme_delta_ratio T,
    Goldberg1bPortable.extreme_inner_derivative_scale T,?_,?_,?_,?_,?_⟩
  · intro K hK _
    have hh := Goldberg1bPortable.extreme_inner_profile T K hK 1 one_pos
    exact Filter.eventually_atTop.mp (hh.mono (fun n hn w hw => (hn w hw).1))
  · intro K hK _ e he
    have hh := Goldberg1bPortable.extreme_inner_profile T K hK e he
    exact Filter.eventually_atTop.mp (hh.mono (fun n hn w hw => (hn w hw).2))
  · refine ⟨H,hH,?_⟩
    exact locallyUniform_of_tendsto Goldberg1bPortable.disk_open
      (Goldberg1bPortable.extreme_bulk_profile T H hH)
  · intro K hK hKU
    exact Filter.eventually_atTop.mp (Goldberg1bPortable.extreme_boundary_domain T K hK hKU)
  · intro K hK hKU e he
    have hh := locallyUniform_of_tendsto Goldberg1bPortable.halfU_open
      (Goldberg1bPortable.extreme_boundary_concrete T H hH) K hK hKU e he
    obtain ⟨N,hN⟩ := hh
    refine ⟨N,?_⟩
    intro n hn w hw
    have hq : ‖(1-w)/(1+w)‖<1 := Goldberg1bLower.cayley_disk (hKU hw)
    rw [hB _ hq]
    exact hN n hn w hw

/-- Exact original series profile; no extra equality hypothesis. -/
theorem rigidity_final : Rigidity := by
  apply rigidity_of_series_identity
  intro q hq
  exact Goldberg1bSeries.Bseries_eq_concrete q hq

end Goldberg1bRelease

#print axioms Goldberg1bRelease.sharp_final
#print axioms Goldberg1bRelease.critical_final
#print axioms Goldberg1bRelease.rigidity_of_series_identity

#print axioms Goldberg1bRelease.rigidity_final
