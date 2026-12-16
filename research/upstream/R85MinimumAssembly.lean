import R84ExtremalBridge
import Goldberg.R81ExplicitCoordinate
import Goldberg.R59VelocityBridge
import Goldberg.R21Round

namespace Goldberg
open Complex Metric Set Filter
open scoped Topology BigOperators
noncomputable section

/-- A pointwise O(t²) realization is sufficient for strict radial
descent. There is no assumption of a differentiable parameterized
family of principal Beltrami solutions. -/
theorem r85_eventual_radial_descent (p v : ℂ) (r C : ℝ)
    (hr : 0<r) (hC : 0≤C) (hp : ‖p‖≤r)
    (hv : ‖p‖=r → (conj p*v).re<0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q : ℂ,
      ‖q-(p+(t:ℂ)*v)‖≤C*t^2 → ‖q‖<r := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  rcases hp.lt_or_eq with hi|he
  · let P : ℝ → ℝ := fun t => ‖p‖+t*‖v‖+C*t^2
    have hc : Continuous P := by unfold P; fun_prop
    have hP0 : P 0<r := by simpa [P] using hi
    have hP : ∀ᶠ t : ℝ in 𝓝[>] 0,P t<r :=
      (hc.continuousAt.tendsto (Iio_mem_nhds hP0)).filter_mono nhdsWithin_le_nhds
    filter_upwards [ht,hP] with t ht hP
    intro q hq
    have heq : q=(q-(p+(t:ℂ)*v))+(p+(t:ℂ)*v) := by ring
    have hn := norm_add_le (q-(p+(t:ℂ)*v)) (p+(t:ℂ)*v)
    rw [← heq] at hn
    have hn' := norm_add_le p ((t:ℂ)*v)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hn'
    dsimp [P] at hP
    linarith only [hn,hn',hq,hP]
  · let P : ℝ → ℝ := fun t =>
      2*r*C*t+C^2*t^3+2*(conj p*v).re+t*‖v‖^2
    have hc : Continuous P := by unfold P; fun_prop
    have hP0 : P 0<0 := by
      have hh := hv he
      dsimp [P]
      norm_num
      linarith
    have hP : ∀ᶠ t : ℝ in 𝓝[>] 0,P t<0 :=
      (hc.continuousAt.tendsto (Iio_mem_nhds hP0)).filter_mono nhdsWithin_le_nhds
    filter_upwards [ht,hP] with t ht hP
    intro q hq
    have hsmall : 2*r*(C*t^2)+(C*t^2)^2+
        2*t*(conj p*v).re+t^2*‖v‖^2<0 := by
      have hh := mul_neg_of_pos_of_neg ht hP
      dsimp [P] at hh
      convert hh using 1 <;> ring
    exact r81_radial_descent p v q r t C hr he ht hC hq hsmall

/-- Actual minimality forbids negative velocity at all active marks
even when each positive t only admits an existential competitor
with a uniform quadratic error, not a differentiable chosen family. -/
theorem r85_no_descent_quadratic {ι : Type*} [Fintype ι]
    (p v : ι → ℂ) (C : ℝ) (hC : 0≤C)
    (h0 : ∀ i,‖p i‖≤A₂)
    (hreal : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ d : Configuration, ∃ q : ι → ℂ,
      (∀ i,‖q i-(p i+(t:ℂ)*v i)‖≤C*t^2) ∧
      (∀ z∈d.zeros ∪ d.ones,∃ i,q i=z)) :
    ¬ ∀ i,‖p i‖=A₂ → (conj (p i)*v i).re<0 := by
  obtain ⟨c,hc⟩ := r83_A2_attained
  have hr := r84_attained_positive c hc
  intro hv
  have he (i : ι) := r85_eventual_radial_descent (p i) (v i) A₂ C
    hr hC (h0 i) (hv i)
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0,∀ i q,
      ‖q-(p i+(t:ℂ)*v i)‖≤C*t^2 → ‖q‖<A₂ :=
    Filter.eventually_all.mpr he
  have hfalse : ∀ᶠ t : ℝ in 𝓝[>] 0,False := by
    filter_upwards [hall,hreal] with t ht hreal
    obtain ⟨d,q,hq,hmarks⟩ := hreal
    let s := d.zeros ∪ d.ones
    have hs : s.Nonempty := by
      obtain ⟨z,hz⟩ := d.zeros_nonempty
      exact ⟨z,Finset.mem_union.mpr (Or.inl hz)⟩
    obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image s (fun z : ℂ => ‖z‖) hs
    have henc : d.Encloses ‖z‖ :=
      ⟨fun a ha => hmax a (Finset.mem_union.mpr (Or.inl ha)),
       fun a ha => hmax a (Finset.mem_union.mpr (Or.inr ha))⟩
    obtain ⟨i,hi⟩ := hmarks z hz
    have hlt := ht i (q i) (hq i)
    rw [hi] at hlt
    exact (not_lt_of_ge (r84_global_minimality d _ henc)) hlt
  exact hfalse.exists.choose_spec

/-- At the level of the terminal proof only the attained minimizer
must be classified and excluded. This avoids silently applying a
stationarity condition to a nonminimizing counterexample. -/
theorem r85_assembly_at_minimum
    (hcut : μ<(51/2000:ℝ))
    (hclass : ∀ c : Configuration,c.Encloses A₂ → A₂<μ → FiveProfiles c)
    (hex31 : ∀ c : Configuration,c.Encloses A₂ → A₂<μ → c.m=3 → c.n=1 → False)
    (hex32 : ∀ c : Configuration,c.Encloses A₂ → A₂<μ → c.m=3 → c.n=2 → False)
    (hex41 : ∀ c : Configuration,c.Encloses A₂ → A₂<μ → c.m=4 → c.n=1 → False)
    (hex43 : ∀ c : Configuration,c.Encloses A₂ → A₂<μ → c.m=4 → c.n=3 → False)
    (hstat : ∀ c : Configuration,c.Encloses A₂ → G1 c → A₂<μ →
      ∃ w : G1StationaryData,w.r=A₂)
    (hFourier : ∀ w : G1StationaryData,w.r≤(51/2000:ℝ) →
      (51/2000:ℝ)*‖deriv w.H w.d/w.H w.d‖<(4/5:ℝ)) :
    A₂=μ := by
  apply le_antisymm A2_le_mu
  by_contra! hbad
  obtain ⟨c,hc,hr,hq,hactive⟩ := r84_counterexample_minimizer hbad
  have hprofile := hclass c hc hbad
  have hg1 : G1 c := by
    have hq' := c.q_le_mass
    rcases hprofile with h21|h31|h32|h41|h43
    · unfold G1
      omega
    · exact False.elim (hex31 c hc hbad h31.1 h31.2)
    · exact False.elim (hex32 c hc hbad h32.1 h32.2)
    · exact False.elim (hex41 c hc hbad h41.1 h41.2)
    · exact False.elim (hex43 c hc hbad h43.1 h43.2)
  obtain ⟨w,hw⟩ := hstat c hc hg1 hbad
  have hR : w.r≤(51/2000:ℝ) := by rw [hw]; exact (hbad.trans hcut).le
  have hp := r16_critical_product w.H w.a w.b w.d w.H_diff w.critical
  have he := r16_critical_log_algebra (w.d-w.a) (w.d-w.b) (w.H w.d)
    (deriv w.H w.d) w.da_ne w.db_ne w.H_ne hp
  have heq : ‖deriv w.H w.d/w.H w.d‖=‖1/(w.d-w.a)+1/(w.d-w.b)‖ := by
    rw [he,norm_neg]
  have hl := w.stationary_gap
  rw [← heq] at hl
  have hh := mul_le_mul_of_nonneg_right hR (norm_nonneg (deriv w.H w.d/w.H w.d))
  have hu := hFourier w hR
  linarith only [hl,hh,hu]

end
end Goldberg

#print axioms Goldberg.r85_eventual_radial_descent
#print axioms Goldberg.r85_no_descent_quadratic
#print axioms Goldberg.r85_assembly_at_minimum
