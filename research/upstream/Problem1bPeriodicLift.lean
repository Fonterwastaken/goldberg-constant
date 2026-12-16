import Mathlib

/- The identity-theorem step of cyclic subordination.  A local nome match on
   a high half-plane forces the global lift's nome to be 2-periodic. -/
namespace Goldberg1bPeriodicLift
open Complex Filter Set
open scoped Topology

def upper : Set ℂ := {z | 0 < z.im}

theorem upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

theorem upper_connected : IsPreconnected upper := by
  exact (Complex.convex_halfSpace_im_gt 0).isPreconnected

theorem nome_period (z : ℂ) :
    Function.Periodic.qParam 2 (z+2) = Function.Periodic.qParam 2 z := by
  unfold Function.Periodic.qParam
  push_cast
  have he : 2 * (Real.pi : ℂ) * Complex.I * (z+2) / 2 =
      2 * (Real.pi : ℂ) * Complex.I * z / 2 + 2 * (Real.pi : ℂ) * Complex.I := by ring
  rw [he,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

/-- Holomorphic functions on the upper half-plane that are periodic on a
    sufficiently high half-plane are periodic on the entire domain. -/
theorem periodic_of_high (W : ℂ → ℂ) (A : ℝ)
    (hd : DifferentiableOn ℂ W upper)
    (hp : ∀ z : ℂ, A < z.im → W (z+2) = W z) :
    ∀ z ∈ upper, W (z+2) = W z := by
  have hm : MapsTo (fun z : ℂ => z+2) upper upper := by
    intro z hz
    change 0 < (z+2).im
    simpa [upper] using hz
  have hs : DifferentiableOn ℂ (fun z : ℂ => W (z+2)) upper :=
    hd.comp ((differentiable_id.add_const (2 : ℂ)).differentiableOn) hm
  have hA : AnalyticOnNhd ℂ W upper := fun z hz => hd.analyticAt (upper_open.mem_nhds hz)
  have hB : AnalyticOnNhd ℂ (fun z : ℂ => W (z+2)) upper :=
    fun z hz => hs.analyticAt (upper_open.mem_nhds hz)
  let c : ℂ := ((max A 0 + 1 : ℝ) : ℂ)*Complex.I
  have hc : c.im = max A 0 + 1 := by simp [c,Complex.mul_im]
  have hcU : c ∈ upper := by
    change 0 < c.im
    rw [hc]
    linarith [le_max_right A 0]
  have hcA : A < c.im := by rw [hc]; linarith [le_max_left A 0]
  have hOpen : IsOpen {z : ℂ | A < z.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  have he : (fun z : ℂ => W (z+2)) =ᶠ[𝓝 c] W := by
    filter_upwards [hOpen.mem_nhds hcA] with z hz
    exact hp z hz
  exact hB.eqOn_of_preconnected_of_eventuallyEq hA upper_connected hcU he

/-- If the nome of a global lift agrees near the cusp with a single-valued
    local branch, there is no further deck-transformation assumption. -/
theorem periodic_of_local_nome (W V : ℂ → ℂ) (A : ℝ)
    (hd : DifferentiableOn ℂ W upper)
    (hmatch : ∀ z : ℂ, A < z.im →
      W z = V (Function.Periodic.qParam 2 z)) :
    ∀ z ∈ upper, W (z+2) = W z := by
  apply periodic_of_high W A hd
  intro z hz
  have hz' : A < (z+2).im := by simpa using hz
  rw [hmatch (z+2) hz',hmatch z hz,nome_period]

end Goldberg1bPeriodicLift

#print axioms Goldberg1bPeriodicLift.nome_period
#print axioms Goldberg1bPeriodicLift.periodic_of_high
#print axioms Goldberg1bPeriodicLift.periodic_of_local_nome
