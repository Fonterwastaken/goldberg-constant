import PoissonBridge
import Goldberg.R34FiniteFactorization

namespace Goldberg
open Complex Metric Set Real InnerProductSpace
open scoped BigOperators
noncomputable section

/-- Each marked zero is replicated according to its exact local order. -/
def normalizedZeroIndex (c : Configuration) : Finset (Σ _ : ℂ, ℕ) :=
  c.zeros.sigma (fun a => Finset.range (c.zeroOrder a))

theorem normalizedZeroIndex_mem (c : Configuration) (i : Σ _ : ℂ, ℕ)
    (hi : i ∈ normalizedZeroIndex c) : i.1 ∈ c.zeros :=
  (Finset.mem_sigma.mp hi).1

/-- Polynomial factor with no zeros on the normalized closed disk. -/
def normalizedDenom (c : Configuration) (R : ℝ) (z : ℂ) : ℂ :=
  ∏ i ∈ normalizedZeroIndex c, (1-star (i.1/(R:ℂ))*z)

theorem normalizedDenom_diff (c : Configuration) (R : ℝ) :
    Differentiable ℂ (normalizedDenom c R) := by
  classical
  unfold normalizedDenom
  induction normalizedZeroIndex c using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiable_const _
  | insert i s hi ih =>
      have he : (fun z : ℂ => ∏ j ∈ insert i s, (1-star (j.1/(R:ℂ))*z)) =
          fun z => (1-star (i.1/(R:ℂ))*z)*(∏ j ∈ s, (1-star (j.1/(R:ℂ))*z)) := by
        funext z
        rw [Finset.prod_insert hi]
      rw [he]
      exact ((differentiable_const (1:ℂ)).sub ((differentiable_const (star (i.1/(R:ℂ)))).mul differentiable_id)).mul ih

/-- The rescaled actual configuration supplies the analytic Poisson
formula, with multiplicities, from its local HasOrder fields.
No separate zero-free quotient hypothesis occurs in the conclusion. -/
theorem configuration_poisson_at_one (c : Configuration) (r R : ℝ)
    (hrR : r<R) (hR0 : 0<R) (hR1 : R<1) (hc : c.Encloses r)
    (b : ℂ) (hb : b∈c.ones) :
    let a : (Σ _ : ℂ, ℕ) → ℂ := fun i => i.1/(R:ℂ)
    let β := b/(R:ℂ)
    Real.circleAverage (fun z => poissonKernel 0 β z * Real.log ‖c.f ((R:ℂ)*z)‖) 0 1 =
      -Real.log ‖r32_blaschkeProduct (normalizedZeroIndex c) a β‖ := by
  classical
  dsimp only
  let s := normalizedZeroIndex c
  let a : (Σ _ : ℂ, ℕ) → ℂ := fun i => i.1/(R:ℂ)
  let β := b/(R:ℂ)
  have hRn : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hR0.ne'
  have ha (i : Σ _ : ℂ, ℕ) (hi : i∈s) : ‖a i‖<1 := by
    change ‖i.1/(R:ℂ)‖<1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0]
    exact (div_lt_one hR0).2 ((hc.1 _ (normalizedZeroIndex_mem c i hi)).trans_lt hrR)
  have hβ : β∈ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right]
    change ‖b/(R:ℂ)‖<1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0]
    exact (div_lt_one hR0).2 ((hc.2 _ hb).trans_lt hrR)
  have hOne : c.f ((R:ℂ)*β)=1 := by
    have he : (R:ℂ)*β=b := by dsimp [β]; field_simp [hRn]
    rw [he]
    exact ((c.ones_spec b).1 hb).2
  obtain ⟨H,hH,hH0,hfac⟩ := c.zero_factorization
  let G : ℂ → ℂ := fun z => (R:ℂ)^c.zeroMass * H ((R:ℂ)*z) * normalizedDenom c R z
  have hmap : MapsTo (fun z : ℂ => (R:ℂ)*z) (ball (0:ℂ) (1/R)) disk := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    change (R:ℂ)*z ∈ ball (0:ℂ) 1
    rw [mem_ball,dist_zero_right]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0]
    have hh := (lt_div_iff₀ hR0).1 hz
    simpa [mul_comm] using hh
  have hclosed : closedBall (0:ℂ) 1 ⊆ ball (0:ℂ) (1/R) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    rw [mem_ball,dist_zero_right]
    exact hz.trans_lt ((lt_div_iff₀ hR0).2 (by simpa using hR1))
  have hGd : DifferentiableOn ℂ G (ball (0:ℂ) (1/R)) := by
    have hd := hH.comp ((differentiable_const (R:ℂ)).mul differentiable_id).differentiableOn hmap
    exact ((differentiableOn_const ((R:ℂ)^c.zeroMass)).mul hd).mul (normalizedDenom_diff c R).differentiableOn
  have hGa : AnalyticOnNhd ℂ G (closedBall (0:ℂ) 1) :=
    (hGd.analyticOnNhd isOpen_ball).mono hclosed
  have hden (z : ℂ) (hz : z∈closedBall (0:ℂ) 1)
      (i : Σ _ : ℂ, ℕ) (hi : i∈s) : 1-star (a i)*z≠0 := by
    have hzn : ‖z‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hz
    intro he
    have he' : star (a i)*z=1 := (sub_eq_zero.mp he).symm
    have hn := congrArg (fun w : ℂ => ‖w‖) he'
    rw [norm_mul,norm_star,norm_one] at hn
    have hh := mul_le_mul_of_nonneg_left hzn (norm_nonneg (a i))
    rw [hn,mul_one] at hh
    exact (not_le_of_gt (ha i hi)) hh
  have hG0 (z : ℂ) (hz : z∈closedBall (0:ℂ) 1) : G z≠0 := by
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ hRn) (hH0 _ (hmap (hclosed hz))))
    unfold normalizedDenom
    exact Finset.prod_ne_zero_iff.mpr (fun i hi => hden z hz i hi)
  have hprod (z : ℂ) : zeroPolynomial c.zeros c.zeroOrder ((R:ℂ)*z) =
      (R:ℂ)^c.zeroMass * ∏ i ∈ s, (z-a i) := by
    unfold zeroPolynomial Configuration.zeroMass
    have he (p : ℂ) : (R:ℂ)*z-p=(R:ℂ)*(z-p/(R:ℂ)) := by
      field_simp [hRn]
      <;> ring
    simp_rw [he,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    congr 1
    dsimp [s,normalizedZeroIndex,a]
    rw [Finset.prod_sigma]
    simp
  have hB (z : ℂ) (hz : z∈closedBall (0:ℂ) 1) :
      r32_blaschkeProduct s a z * normalizedDenom c R z =
        ∏ i ∈ s, (z-a i) := by
    unfold r32_blaschkeProduct normalizedDenom
    change (∏ i ∈ s, (z-a i)/(1-star (a i)*z))*
      (∏ i ∈ s, (1-star (a i)*z)) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    exact div_mul_cancel₀ _ (hden z hz i hi)
  have hfac' (z : ℂ) (hz : z∈closedBall (0:ℂ) 1) :
      c.f ((R:ℂ)*z)=r32_blaschkeProduct s a z*G z := by
    rw [hfac _ (hmap (hclosed hz)),hprod z]
    dsimp [G]
    rw [← hB z hz]
    ring
  exact r32_poisson_at_one s a ha (fun z => c.f ((R:ℂ)*z)) G hGa hG0 hfac' β hβ hOne

end
end Goldberg
#print axioms Goldberg.normalizedZeroIndex_mem
#print axioms Goldberg.normalizedDenom_diff
#print axioms Goldberg.configuration_poisson_at_one
