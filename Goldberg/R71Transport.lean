import Goldberg.R64G1Integration
import Goldberg.R38Variation
import Mathlib.Analysis.Complex.RemovableSingularity

namespace Goldberg
open Metric Set Filter Classical
open scoped Topology BigOperators
noncomputable section

/-- A locally conformal change of coordinate preserves the actual
HasOrder witness, including repeated marked points. The removable
divided difference of the inverse gives the new nonvanishing factor. -/
theorem r71_transport_order (f F : ℂ → ℂ) (e : ℂ ≃ₜ ℂ)
    (p v : ℂ) (k : ℕ) (h : HasOrder f v p k)
    (hp : e p∈disk)
    (hlocal : F =ᶠ[𝓝 (e p)] fun z => f (e.symm z))
    (hInv : ∃ ρ : ℝ, 0<ρ ∧ DifferentiableOn ℂ e.symm (ball (e p) ρ))
    (hDer : deriv e.symm (e p)≠0) : HasOrder F v (e p) k := by
  obtain ⟨hk,ε,hε,hεdisk,H,hHd,hH0,hEq⟩ := h
  obtain ⟨ρ,hρ,hρd⟩ := hInv
  have hp0 : p∈ball p ε := mem_ball_self hε
  have hpre : ∀ᶠ z in 𝓝 (e p), e.symm z∈ball p ε := by
    have hc : ContinuousAt e.symm (e p) := e.symm.continuous.continuousAt
    have hn : ball p ε ∈ 𝓝 (e.symm (e p)) := by
      simpa using isOpen_ball.mem_nhds hp0
    exact hc.tendsto hn
  have hsmall : ∀ᶠ z in 𝓝 (e p),
      z∈disk ∧ z∈ball (e p) ρ ∧ e.symm z∈ball p ε ∧
        F z=f (e.symm z) := by
    filter_upwards [isOpen_ball.mem_nhds hp,
      isOpen_ball.mem_nhds (mem_ball_self hρ : e p∈ball (e p) ρ),
      hpre,hlocal] with z hz hzr hze hzf
    exact ⟨hz,hzr,hze,hzf⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hsmall
  have hs : ∀ z∈ball (e p) δ,
      z∈disk ∧ z∈ball (e p) ρ ∧ e.symm z∈ball p ε ∧
        F z=f (e.symm z) := fun z hz => hsub hz
  have hδd : DifferentiableOn ℂ e.symm (ball (e p) δ) :=
    hρd.mono (fun z hz => (hs z hz).2.1)
  let K : ℂ → ℂ := dslope e.symm (e p)
  have hKd : DifferentiableOn ℂ K (ball (e p) δ) :=
    (Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self hδ : e p∈ball (e p) δ))).2 hδd
  have hK0 : K (e p)≠0 := by
    dsimp [K]
    rw [dslope_same]
    exact hDer
  have hcomp : DifferentiableOn ℂ (fun z => H (e.symm z)) (ball (e p) δ) :=
    hHd.comp hδd (fun z hz => (hs z hz).2.2.1)
  refine ⟨hk,δ,hδ,(fun z hz => (hs z hz).1),fun z => K z^k*H (e.symm z),
    (hKd.pow k).mul hcomp,?_,?_⟩
  · exact mul_ne_zero (pow_ne_zero _ hK0) (by simpa using hH0)
  · intro z hz
    have he : (z-e p)*K z=e.symm z-p := by
      simpa [K,smul_eq_mul] using sub_smul_dslope e.symm (e p) z
    rw [(hs z hz).2.2.2,hEq (e.symm z) (hs z hz).2.2.1,← he,mul_pow]
    ring

/-- Transport the exact original finite-fibre model under a
disk-preserving straightening, not a surrogate array of marks.
The analytic Beltrami construction must supply the listed hypotheses;
no assertion of its existence is hidden in this definition. -/
def r71_transport_configuration (c : Configuration) (e : ℂ ≃ₜ ℂ)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F disk)
    (hdisk : ∀ z : ℂ, e z∈disk ↔ z∈disk)
    (hzero : ∀ z∈disk, F (e z)=0 ↔ c.f z=0)
    (hone : ∀ z∈disk, F (e z)=1 ↔ c.f z=1)
    (hlocal : ∀ p∈c.zeros ∪ c.ones,
      F =ᶠ[𝓝 (e p)] fun z => c.f (e.symm z))
    (hInv : ∀ p∈c.zeros ∪ c.ones, ∃ ρ : ℝ, 0<ρ ∧
      DifferentiableOn ℂ e.symm (ball (e p) ρ))
    (hDer : ∀ p∈c.zeros ∪ c.ones, deriv e.symm (e p)≠0) :
    Configuration where
  f := F
  holomorphic := hF
  zeros := c.zeros.map e.toEquiv.toEmbedding
  ones := c.ones.map e.toEquiv.toEmbedding
  zeros_nonempty := c.zeros_nonempty.map _
  ones_nonempty := c.ones_nonempty.map _
  zeros_spec := by
    intro z
    obtain ⟨p,rfl⟩ := e.surjective z
    have he : e p∈c.zeros.map e.toEquiv.toEmbedding ↔ p∈c.zeros := by
      constructor
      · intro h
        obtain ⟨q,hq,hqp⟩ := Finset.mem_map.mp h
        have heq : q=p := e.injective hqp
        simpa [heq] using hq
      · intro h
        exact Finset.mem_map.mpr ⟨p,h,rfl⟩
    rw [he,c.zeros_spec,hdisk]
    constructor
    · rintro ⟨hp,hp0⟩
      exact ⟨hp,(hzero p hp).2 hp0⟩
    · rintro ⟨hp,hp0⟩
      exact ⟨hp,(hzero p hp).1 hp0⟩
  ones_spec := by
    intro z
    obtain ⟨p,rfl⟩ := e.surjective z
    have he : e p∈c.ones.map e.toEquiv.toEmbedding ↔ p∈c.ones := by
      constructor
      · intro h
        obtain ⟨q,hq,hqp⟩ := Finset.mem_map.mp h
        have heq : q=p := e.injective hqp
        simpa [heq] using hq
      · intro h
        exact Finset.mem_map.mpr ⟨p,h,rfl⟩
    rw [he,c.ones_spec,hdisk]
    constructor
    · rintro ⟨hp,hp1⟩
      exact ⟨hp,(hone p hp).2 hp1⟩
    · rintro ⟨hp,hp1⟩
      exact ⟨hp,(hone p hp).1 hp1⟩
  zeroOrder := fun z => c.zeroOrder (e.symm z)
  oneOrder := fun z => c.oneOrder (e.symm z)
  zero_order := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hz
    have hpU : p∈c.zeros ∪ c.ones := Finset.mem_union.mpr (Or.inl hp)
    simpa using r71_transport_order c.f F e p 0 (c.zeroOrder p)
      (c.zero_order p hp) ((hdisk p).2 ((c.zeros_spec p).1 hp).1)
      (hlocal p hpU) (hInv p hpU) (hDer p hpU)
  one_order := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hz
    have hpU : p∈c.zeros ∪ c.ones := Finset.mem_union.mpr (Or.inr hp)
    simpa using r71_transport_order c.f F e p 1 (c.oneOrder p)
      (c.one_order p hp) ((hdisk p).2 ((c.ones_spec p).1 hp).1)
      (hlocal p hpU) (hInv p hpU) (hDer p hpU)
  unequal := by
    rw [Finset.sum_map,Finset.sum_map]
    simpa using c.unequal

/-- A straightened configuration decreases the actual radius iff
all transported marks lie within the new radius. This is the exact
enclosure interface needed by the finite no-descent theorem. -/
theorem r71_transport_encloses (c : Configuration) (e : ℂ ≃ₜ ℂ)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F disk)
    (hdisk : ∀ z : ℂ,e z∈disk ↔ z∈disk)
    (hzero : ∀ z∈disk,F (e z)=0 ↔ c.f z=0)
    (hone : ∀ z∈disk,F (e z)=1 ↔ c.f z=1)
    (hlocal : ∀ p∈c.zeros ∪ c.ones,F =ᶠ[𝓝 (e p)] fun z => c.f (e.symm z))
    (hInv : ∀ p∈c.zeros ∪ c.ones,∃ ρ : ℝ,0<ρ ∧
      DifferentiableOn ℂ e.symm (ball (e p) ρ))
    (hDer : ∀ p∈c.zeros ∪ c.ones,deriv e.symm (e p)≠0)
    (r : ℝ) :
    (r71_transport_configuration c e F hF hdisk hzero hone hlocal hInv hDer).Encloses r ↔
      (∀ p∈c.zeros,‖e p‖≤r) ∧ (∀ p∈c.ones,‖e p‖≤r) := by
  change ((∀ z∈c.zeros.map e.toEquiv.toEmbedding,‖z‖≤r) ∧
    (∀ z∈c.ones.map e.toEquiv.toEmbedding,‖z‖≤r)) ↔ _
  constructor
  · rintro ⟨hz,ho⟩
    exact ⟨fun p hp => hz _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩),
      fun p hp => ho _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩)⟩
  · rintro ⟨hz,ho⟩
    constructor
    · intro z hz'
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hz'
      exact hz p hp
    · intro z ho'
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp ho'
      exact ho p hp


/-- Actual minimization over configurations supplies the non-descent
hypothesis for the finite derivative theorem. No abstract radial
minimality premise is assumed. The family of admissible straightened
functions remains the analytic input. -/
theorem r71_realized_no_descent {ι : Type*} [Fintype ι]
    (p : ℝ → ι → ℂ) (v : ι → ℝ) (r : ℝ) (hr : 0<r)
    (hmin : ∀ c : Configuration, ∀ R : ℝ, c.Encloses R → r≤R)
    (h0 : ∀ i, ‖p 0 i‖≤r)
    (hd : ∀ i, HasDerivAt (fun t => ‖p t i‖^2) (v i) 0)
    (hreal : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c : Configuration,
      ∀ z∈c.zeros ∪ c.ones, ∃ i, p t i=z) :
    ¬ ∀ i, ‖p 0 i‖=r → v i<0 := by
  have hno : ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ ∀ i, ‖p t i‖^2<r^2 := by
    filter_upwards [hreal] with t ht
    intro hall
    obtain ⟨c,hc⟩ := ht
    let s := c.zeros ∪ c.ones
    have hs : s.Nonempty := by
      obtain ⟨z,hz⟩ := c.zeros_nonempty
      exact ⟨z,Finset.mem_union.mpr (Or.inl hz)⟩
    obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image s (fun z : ℂ => ‖z‖) hs
    have hR : c.Encloses ‖z‖ := by
      exact ⟨fun a ha => hmax a (Finset.mem_union.mpr (Or.inl ha)),
        fun a ha => hmax a (Finset.mem_union.mpr (Or.inr ha))⟩
    have hm := hmin c ‖z‖ hR
    obtain ⟨i,hi⟩ := hc z hz
    have hh := hall i
    rw [hi] at hh
    have hh' := pow_le_pow_left₀ hr.le hm 2
    exact (not_lt_of_ge hh') hh
  have hs0 (i : ι) : ‖p 0 i‖^2≤r^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h0 i) 2
  have hn := r38_no_descent (fun t i => ‖p t i‖^2) v (r^2) hs0 hd hno
  intro hv
  apply hn
  intro i hi
  apply hv i
  rcases (h0 i).lt_or_eq with hlt|heq
  · have hh := pow_lt_pow_left₀ hlt (norm_nonneg (p 0 i)) (n := 2) (by decide)
    exact False.elim ((ne_of_lt hh) hi)
  · exact heq

end
end Goldberg

#print axioms Goldberg.r71_transport_order
#print axioms Goldberg.r71_transport_configuration
#print axioms Goldberg.r71_transport_encloses

#print axioms Goldberg.r71_realized_no_descent
