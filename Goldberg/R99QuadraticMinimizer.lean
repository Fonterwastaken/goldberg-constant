import Goldberg.R81ExplicitCoordinate
import Goldberg.R59VelocityBridge
import Goldberg.R21Foundations

namespace Goldberg
open Complex Filter Set Classical
open scoped Topology BigOperators ComplexConjugate
noncomputable section

/-- Only one-sided quadratic accuracy is needed for an admissible
competitor at a genuine minimizer. No differentiable choice of
straightening or competitor is required. -/
theorem r99_quadratic_no_descent {ι : Type*} [Fintype ι]
    (p v : ι → ℂ) (r C : ℝ) (hr : 0<r) (hC : 0≤C)
    (hp : ∀ i, ‖p i‖≤r)
    (hmin : ∀ c : Configuration, ∀ R : ℝ, c.Encloses R → r≤R)
    (hreal : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ (c : Configuration) (q : ι → ℂ),
        (∀ i, ‖q i-(p i+(t:ℂ)*v i)‖≤C*t^2) ∧
        ∀ z∈c.zeros ∪ c.ones, ∃ i,q i=z) :
    ¬ ∀ i, ‖p i‖=r → (conj (p i)*v i).re<0 := by
  intro hv
  have he (i : ι) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ q : ℂ, ‖q-(p i+(t:ℂ)*v i)‖≤C*t^2 → ‖q‖<r := by
    rcases (hp i).lt_or_eq with hlt | heq
    · let f : ℝ → ℝ := fun t => ‖p i‖+t*‖v i‖+C*t^2
      have hf : Continuous f := by unfold f; fun_prop
      have hf0 : f 0<r := by simpa [f] using hlt
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, f t<r :=
        (hf.continuousAt.tendsto (Iio_mem_nhds hf0)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev,self_mem_nhdsWithin] with t ht ht0
      intro q hq
      have ht' : 0<t := ht0
      have htri : ‖q‖≤‖p i+(t:ℂ)*v i‖+C*t^2 := by
        calc
          _ = ‖(p i+(t:ℂ)*v i)+(q-(p i+(t:ℂ)*v i))‖ := by congr 1; ring
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add (le_refl _) hq)
      have hlin := norm_add_le (p i) ((t:ℂ)*v i)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht'] at hlin
      exact (htri.trans (add_le_add hlin (le_refl _))).trans_lt ht
    · let f : ℝ → ℝ := fun t =>
        2*r*C*t+C^2*t^3+2*(conj (p i)*v i).re+t*‖v i‖^2
      have hf : Continuous f := by unfold f; fun_prop
      have hf0 : f 0<0 := by
        have h := hv i heq
        dsimp [f]
        norm_num
        linarith
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, f t<0 :=
        (hf.continuousAt.tendsto (Iio_mem_nhds hf0)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev,self_mem_nhdsWithin] with t ht ht0
      intro q hq
      have ht' : 0<t := ht0
      apply r81_radial_descent (p i) (v i) q r t C hr heq ht' hC hq
      have hh := mul_neg_of_pos_of_neg ht' ht
      convert hh using 1 <;> dsimp [f] <;> ring
  have hall := Filter.eventually_all.mpr he
  have hfalse : ∀ᶠ t : ℝ in 𝓝[>] 0, False := by
    filter_upwards [hall,hreal] with t hsmall ht
    obtain ⟨c,q,hq,hcover⟩ := ht
    let s := c.zeros ∪ c.ones
    have hs : s.Nonempty := by
      obtain ⟨z,hz⟩ := c.zeros_nonempty
      exact ⟨z,Finset.mem_union.mpr (Or.inl hz)⟩
    obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image s (fun z : ℂ => ‖z‖) hs
    have hR : c.Encloses ‖z‖ :=
      ⟨fun a ha => hmax a (Finset.mem_union.mpr (Or.inl ha)),
        fun a ha => hmax a (Finset.mem_union.mpr (Or.inr ha))⟩
    obtain ⟨i,hi⟩ := hcover z hz
    have hlt := hsmall i (q i) (hq i)
    rw [hi] at hlt
    exact (not_lt_of_ge (hmin c ‖z‖ hR)) hlt
  exact hfalse.exists.choose_spec

/-- Derive the SAME two complex stationary equations from an
actual minimizing configuration and its one-sided quadratic
competitor families. The active set is formed from its own marks.
The existence of such competitor families is the analytic surgery
obligation, not an assumption of stationarity. -/
theorem r99_actual_minimizer_dual (c : Configuration) (r : ℝ)
    (hr : 0<r) (hc : c.Encloses r)
    (hmin : ∀ e : Configuration, ∀ R : ℝ,e.Encloses R → r≤R)
    (P Q : ℂ → ℂ)
    (hreal : ∀ a b : ℂ, ∃ (v : ℂ → ℂ) (C : ℝ),0≤C ∧
      (∀ p∈c.zeros ∪ c.ones, ‖p‖=r →
        (conj p*v p).re=(a*P p+b*Q p).re) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ (e : Configuration) (E : ℂ → ℂ),
        (∀ p∈c.zeros ∪ c.ones,‖E p-(p+(t:ℂ)*v p)‖≤C*t^2) ∧
        ∀ z∈e.zeros ∪ e.ones,∃ p∈c.zeros ∪ c.ones,E p=z) :
    let s := (c.zeros ∪ c.ones).filter (fun p => ‖p‖=r)
    ∃ l : s → ℝ, (∀ i,0≤l i) ∧ (∑ i,l i)=1 ∧
      (∑ i,(l i:ℂ)*P i)=0 ∧ (∑ i,(l i:ℂ)*Q i)=0 := by
  classical
  dsimp only
  let S := c.zeros ∪ c.ones
  let s := S.filter (fun p => ‖p‖=r)
  change ∃ l : s → ℝ, (∀ i,0≤l i) ∧ (∑ i,l i)=1 ∧
      (∑ i,(l i:ℂ)*P i)=0 ∧ (∑ i,(l i:ℂ)*Q i)=0
  apply r59_dual_complex (fun i : s => P i) (fun i : s => Q i)
  intro a b hneg
  obtain ⟨v,C,hC,hvel,hcomp⟩ := hreal a b
  have hp (i : S) : ‖(i:ℂ)‖≤r := by
    rcases Finset.mem_union.mp i.property with h|h
    · exact hc.1 i h
    · exact hc.2 i h
  have hreal' : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ (e : Configuration) (q : S → ℂ),
        (∀ i, ‖q i-((i:ℂ)+(t:ℂ)*v i)‖≤C*t^2) ∧
        ∀ z∈e.zeros ∪ e.ones,∃ i,q i=z := by
    filter_upwards [hcomp] with t ht
    obtain ⟨e,E,hE,hcov⟩ := ht
    refine ⟨e,fun i => E i,fun i => hE i i.property,?_⟩
    intro z hz
    obtain ⟨p,hp,hz'⟩ := hcov z hz
    exact ⟨⟨p,hp⟩,hz'⟩
  apply r99_quadratic_no_descent (fun i : S => (i:ℂ)) (fun i : S => v i)
    r C hr hC hp hmin hreal'
  intro i hi
  rw [hvel i i.property hi]
  have his : (i:ℂ)∈s := Finset.mem_filter.mpr ⟨i.property,hi⟩
  exact hneg ⟨i,his⟩

end
end Goldberg

#print axioms Goldberg.r99_quadratic_no_descent
#print axioms Goldberg.r99_actual_minimizer_dual
