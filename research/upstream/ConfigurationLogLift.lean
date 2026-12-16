import AnnulusLift
import Goldberg.R34FiniteFactorization

namespace Goldberg
open Complex Metric Set NoWanderingDomains
open scoped BigOperators
noncomputable section

/-- Use the actual finite zero factorization and a logarithm on the
unit disk to construct a logarithm on the covering strip. Its
increment is precisely the total zero multiplicity. No argument
principle or monodromy premise is required. -/
theorem r52_log_lift_of_factorization
    (f H : ℂ → ℂ) (s : Finset ℂ) (k : ℂ → ℕ) (r : ℝ)
    (hr : 0<r) (hs : ∀ a∈s, ‖a‖≤r)
    (hH : DifferentiableOn ℂ H disk)
    (hH0 : ∀ z∈disk,H z≠0)
    (hfac : ∀ z∈disk,f z=zeroPolynomial s k z*H z) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (goldberg_logStrip r) ∧
      (∀ w∈goldberg_logStrip r, Complex.exp (L w)=f (Complex.exp w)) ∧
      (∀ w : ℂ, L (w+2*(Real.pi:ℂ)*Complex.I)-L w =
        ((∑ a∈s,k a:ℕ):ℂ)*(2*(Real.pi:ℂ)*Complex.I)) := by
  classical
  obtain ⟨G,hG,hGexp⟩ := exists_log_of_ball_of_ne_zero hH hH0
  have hunit : ∀ z∈disk, (1:ℂ)-z≠0 := by
    intro z hz h
    have hz' : z=1 := (sub_eq_zero.mp h).symm
    rw [hz'] at hz
    simpa [disk,mem_ball,dist_zero_right] using hz
  obtain ⟨J,hJ,hJexp⟩ := exists_log_of_ball_of_ne_zero
    ((differentiableOn_const (1:ℂ)).sub differentiableOn_id : DifferentiableOn ℂ (fun z : ℂ => 1-z) disk)
    hunit
  let L : ℂ → ℂ := fun w =>
    G (Complex.exp w)+∑ a∈s, (k a:ℂ)*(w+J (a/Complex.exp w))
  refine ⟨L,?_,?_,?_⟩
  · have he : MapsTo Complex.exp (goldberg_logStrip r) disk := by
      intro w hw
      simpa [disk,mem_ball,dist_zero_right] using (goldberg_exp_in_annulus hr hw).2
    have hGd := hG.comp Complex.differentiable_exp.differentiableOn he
    have hJd (a : ℂ) (ha : a∈s) :
        DifferentiableOn ℂ (fun w : ℂ => J (a/Complex.exp w)) (goldberg_logStrip r) := by
      apply hJ.comp
      · have haD : DifferentiableOn ℂ (fun _ : ℂ => a) (goldberg_logStrip r) := differentiableOn_const a
        exact haD.div Complex.differentiable_exp.differentiableOn (fun w _ => Complex.exp_ne_zero w)
      · intro w hw
        have hn := goldberg_exp_in_annulus hr hw
        have hratio : ‖a/Complex.exp w‖<1 := by
          rw [norm_div]
          exact (div_lt_one (norm_pos_iff.mpr (Complex.exp_ne_zero w))).2
            ((hs a ha).trans_lt hn.1)
        simpa [disk,mem_ball,dist_zero_right] using hratio
    apply hGd.add
    apply DifferentiableOn.fun_sum
    intro a ha
    exact (differentiableOn_const (k a:ℂ)).mul (differentiableOn_id.add (hJd a ha))
  · intro w hw
    have hn := goldberg_exp_in_annulus hr hw
    have hd : Complex.exp w∈disk := by simpa [disk,mem_ball,dist_zero_right] using hn.2
    have hterm (a : ℂ) (ha : a∈s) :
        Complex.exp ((k a:ℂ)*(w+J (a/Complex.exp w))) =
          (Complex.exp w-a)^k a := by
      have hratio : a/Complex.exp w∈disk := by
        have h : ‖a/Complex.exp w‖<1 := by
          rw [norm_div]
          exact (div_lt_one (norm_pos_iff.mpr (Complex.exp_ne_zero w))).2
            ((hs a ha).trans_lt hn.1)
        simpa [disk,mem_ball,dist_zero_right] using h
      rw [Complex.exp_nat_mul,Complex.exp_add,hJexp _ hratio]
      have h : Complex.exp w*(1-a/Complex.exp w)=Complex.exp w-a := by
        field_simp [Complex.exp_ne_zero w]
      change (Complex.exp w*(1-a/Complex.exp w))^k a = (Complex.exp w-a)^k a
      rw [h]
    unfold L
    rw [Complex.exp_add,hGexp _ hd,Complex.exp_sum,hfac _ hd,zeroPolynomial,mul_comm (H _)]
    congr 1
    exact Finset.prod_congr rfl hterm
  · intro w
    let p : ℂ := 2*(Real.pi:ℂ)*Complex.I
    have he : Complex.exp (w+p)=Complex.exp w := by
      rw [Complex.exp_add]
      have hp : Complex.exp p=1 := by dsimp [p]; exact Complex.exp_two_pi_mul_I
      rw [hp,mul_one]
    change L (w+p)-L w=((∑ a∈s,k a:ℕ):ℂ)*p
    dsimp [L]
    rw [he]
    have hs' : (∑ a∈s, (k a:ℂ)*(w+p+J (a/Complex.exp w))) =
        (∑ a∈s, (k a:ℂ)*(w+J (a/Complex.exp w)))+
          (∑ a∈s, (k a:ℂ)*p) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    rw [hs',← Finset.sum_mul]
    push_cast
    ring

/-- The actual zero fibre gives the exact logarithm increment. -/
theorem r52_configuration_zero_log (c : Configuration) (r : ℝ)
    (hr : 0<r) (hc : c.Encloses r) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (goldberg_logStrip r) ∧
      (∀ w∈goldberg_logStrip r, Complex.exp (L w)=c.f (Complex.exp w)) ∧
      (∀ w : ℂ, L (w+2*(Real.pi:ℂ)*Complex.I)-L w =
        (c.zeroMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) := by
  obtain ⟨H,hH,hH0,hfac⟩ := c.zero_factorization
  exact r52_log_lift_of_factorization c.f H c.zeros c.zeroOrder r hr hc.1 hH hH0 hfac

/-- Derive the corresponding factorization for the 1-fibre directly
from HasOrder. No need to port the complement Configuration. -/
theorem r52_configuration_one_log (c : Configuration) (r : ℝ)
    (hr : 0<r) (hc : c.Encloses r) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (goldberg_logStrip r) ∧
      (∀ w∈goldberg_logStrip r, Complex.exp (L w)=c.f (Complex.exp w)-1) ∧
      (∀ w : ℂ, L (w+2*(Real.pi:ℂ)*Complex.I)-L w =
        (c.oneMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) := by
  have hd : DifferentiableOn ℂ (fun z => c.f z-1) disk :=
    c.holomorphic.sub_const 1
  have hz : ∀ z∈disk, c.f z-1=0 ↔ z∈c.ones := by
    intro z hz
    rw [sub_eq_zero,c.ones_spec]
    exact ⟨fun h => ⟨hz,h⟩,And.right⟩
  have ho : ∀ a∈c.ones, HasOrder (fun z => c.f z-1) 0 a (c.oneOrder a) := by
    intro a ha
    simpa [HasOrder] using c.one_order a ha
  obtain ⟨H,hH,hH0,hfac⟩ := finite_zero_factorization _ c.ones c.oneOrder hd hz ho
  exact r52_log_lift_of_factorization _ H c.ones c.oneOrder r hr hc.2 hH hH0 hfac

end
end Goldberg

#print axioms Goldberg.r52_log_lift_of_factorization
#print axioms Goldberg.r52_configuration_zero_log
#print axioms Goldberg.r52_configuration_one_log
