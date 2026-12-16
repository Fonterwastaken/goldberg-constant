import Problem1bOrderRelease
import Problem1bBoundaryConvergence
import Problem1bCriticalZeros
import Problem1bSeriesIdentity

/- Exact release statements, not assumed results. The actual modular profile is
   specified by its classical logarithmic series. No proof placeholders here. -/
namespace Goldberg1bRelease
open Goldberg1bOrderRelease
open Filter Set
open scoped Topology BigOperators

def SharpLimit : Prop :=
  ∀ e : ℝ, 0 < e → ∃ R : ℝ, R < 1 ∧ ∀ r : ℝ, R < r → r < 1 →
    |(1-r)*Real.log (M r)-Real.pi^2| < e

noncomputable def B (q : ℂ) : ℂ :=
  Complex.exp (-16 * ∑' k : ℕ,
    q^(2*k+1) / (((2*k+1 : ℕ) : ℂ)*(1-q^(2*(2*k+1)))))

def locallyUniform (F : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ e : ℝ, 0 < e →
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K, ‖F n z-g z‖ < e

def eventuallyInDisk (Z : ℕ → ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U →
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K, Z n z ∈ Goldberg1bPortable.disk

structure ExtremeSequence where
  f : ℕ → ℂ → ℂ
  r : ℕ → ℝ
  a : ℕ → ℂ
  b : ℕ → ℂ
  admissible : ∀ n, RadiusClass (r n) (f n)
  r_lt_one : ∀ n, r n < 1
  r_limit : Tendsto r atTop (𝓝 1)
  a_mem : ∀ n, a n ∈ Goldberg1bPortable.disk
  b_mem : ∀ n, b n ∈ Goldberg1bPortable.disk
  a_one : ∀ n, f n (a n) = 1
  b_one : ∀ n, f n (b n) = 1
  exhaust : ∀ n z, z ∈ Goldberg1bPortable.disk → f n z = 1 → z = a n ∨ z = b n
  ordered : ∀ n, ‖a n‖ ≤ ‖b n‖
  rotated : ∀ n, b n = (‖b n‖ : ℂ)
  optimal : Tendsto (fun n => (1-r n)*Real.log ‖deriv (f n) 0‖) atTop (𝓝 (Real.pi^2))

noncomputable def ExtremeSequence.L (S : ExtremeSequence) (n : ℕ) : ℝ :=
  Real.log ‖deriv (S.f n) 0‖

noncomputable def ExtremeSequence.delta (S : ExtremeSequence) (n : ℕ) : ℝ :=
  1-‖S.b n‖

def LogFactor (S : ExtremeSequence) (H : ℕ → ℂ → ℂ) : Prop :=
  (∀ n, DifferentiableOn ℂ (H n) Goldberg1bPortable.disk) ∧
  (∀ n z, z ∈ Goldberg1bPortable.disk →
    S.f n z = z * Complex.exp (H n z)) ∧
  (∀ n, Complex.exp (H n 0) = deriv (S.f n) 0)

noncomputable def normalizedLog (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (n : ℕ) (z : ℂ) : ℂ :=
  (H n z-((H n 0).im : ℂ)*Complex.I)/(S.L n : ℂ)

def rightHalfPlane : Set ℂ := {w | 0 < w.re}

def Rigidity : Prop :=
  ∀ S : ExtremeSequence,
    Tendsto (fun n => S.delta n/(1-S.r n)) atTop (𝓝 1) ∧
    Tendsto (fun n => S.a n * deriv (S.f n) 0) atTop (𝓝 1) ∧
    eventuallyInDisk (fun n w => S.a n*w) Set.univ ∧
    locallyUniform (fun n w => S.f n (S.a n*w)) id Set.univ ∧
    (∃ H : ℕ → ℂ → ℂ, LogFactor S H ∧
      locallyUniform (normalizedLog S H) (fun z => (1-z)/(1+z)) Goldberg1bPortable.disk) ∧
    eventuallyInDisk (fun n w => 1-(S.delta n : ℂ)*w) rightHalfPlane ∧
    locallyUniform (fun n w => S.f n (1-(S.delta n : ℂ)*w))
      (fun w => B ((1-w)/(1+w))) rightHalfPlane

def CriticalRigidity : Prop :=
  ∀ S : ExtremeSequence, ∃ c : ℕ → ℂ,
    (∀ R : ℝ, 0 < R → R < 1 →
      ∃ N : ℕ, ∀ n ≥ N,
        ‖c n‖ ≤ R ∧ deriv (S.f n) (c n) = 0 ∧
        deriv (deriv (S.f n)) (c n) ≠ 0 ∧
        ∀ z : ℂ, ‖z‖ ≤ R → deriv (S.f n) z = 0 → z = c n) ∧
    Tendsto (fun n => (S.L n : ℂ)*c n) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => (S.L n : ℂ)*S.f n (c n)/deriv (S.f n) 0)
      atTop (𝓝 (1/(2*Complex.exp 1))) ∧
    eventuallyInDisk (fun n w => w/(S.L n : ℂ)) Set.univ ∧
    locallyUniform (fun n w => (S.L n : ℂ)*S.f n (w/(S.L n : ℂ))/deriv (S.f n) 0)
      (fun w => w*Complex.exp (-2*w)) Set.univ ∧
    Tendsto (fun n => S.a n*deriv (S.f n) (S.a n)) atTop (𝓝 1) ∧
    Tendsto (fun n => (S.delta n : ℂ)*deriv (S.f n) (S.b n)) atTop (𝓝 (-8))


/- This is a versioned port of the exact old release contract. The
   original series definition and all seven/eight conjuncts are retained. -/
def ExtremeSequence.toPortable (S : ExtremeSequence) : Goldberg1bPortable.ExtremeSequence where
  f := S.f
  r := S.r
  a := S.a
  b := S.b
  admissible := fun n => (Goldberg1bOrderRelease.radius_iff _ _).mp (S.admissible n)
  r_lt_one := S.r_lt_one
  r_limit := S.r_limit
  a_mem := S.a_mem
  b_mem := S.b_mem
  a_one := S.a_one
  b_one := S.b_one
  exhaust := S.exhaust
  ordered := S.ordered
  rotated := S.rotated
  optimal := S.optimal

theorem locallyUniform_of_tendsto {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h : TendstoLocallyUniformlyOn F g atTop U) :
    locallyUniform F g U := by
  intro K hK hKU e he
  have hh := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp h K hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at hh
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hh e he)
  exact ⟨N,fun n hn z hz => by simpa [dist_eq_norm,norm_sub_rev] using hN n hn z hz⟩

theorem sharp_final : SharpLimit := Goldberg1bOrderRelease.sharp_final

theorem critical_final : CriticalRigidity := by
  intro S
  let T := S.toPortable
  obtain ⟨H,hH⟩ := Goldberg1bPortable.extreme_log_factor_exists T
  obtain ⟨c,hc,hcl,hcv⟩ := Goldberg1bPortable.extreme_critical_bulk T H hH
  refine ⟨c,?_,hcl,hcv,?_,?_,?_,?_⟩
  · intro R hR hR1
    exact Filter.eventually_atTop.mp (hc R hR hR1)
  · intro K hK _
    exact Filter.eventually_atTop.mp (Goldberg1bPortable.extreme_scaled_domain T K hK)
  · exact locallyUniform_of_tendsto isOpen_univ
      (Goldberg1bPortable.criticalScaled_limit T H hH)
  · exact Goldberg1bPortable.extreme_inner_one_derivative T
  · exact Goldberg1bPortable.extreme_outer_one_derivative T H hH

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
