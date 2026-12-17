import R109G8Projection
import R105ActualInput
import Goldberg.R93LaurentEvaluation

namespace Goldberg
open Complex Metric Set NoWanderingDomains
open scoped BigOperators
noncomputable section

def r110_window (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)

def r110_degree (s T : Finset ℤ) (U B : ℤ → ℂ) (k : ℕ) (j : ℤ) : ℂ :=
  ∑ n∈T,B n*CertificateSoundness.exactCoeff s U k (j-n)

/-- Arbitrary target shift into an enlarged Laurent window.
Unlike R93_shift_sum, n need not belong to the source support. -/
theorem r110_shift_eval (s : Finset ℤ) (U : ℤ → ℂ) (m k N : ℕ)
    (hs : ∀ i∈s,-(m:ℤ)≤i ∧ i≤(m:ℤ))
    (n : ℤ) (hl : -(N:ℤ)≤n-(m:ℤ)*(k:ℤ))
    (hh : n+(m:ℤ)*(k:ℤ)≤(N:ℤ)) (z : ℂ) (hz : z≠0) :
    (∑ j∈r110_window N,CertificateSoundness.exactCoeff s U k (j-n)*z^j)=
      z^n*ShortG1.r93_eval s U m k z := by
  let T := (ShortG1.r93_window m k).image (fun j : ℤ => j+n)
  have hsub : T ⊆ r110_window N := by
    intro j hj
    obtain ⟨l,hl',rfl⟩ := Finset.mem_image.mp hj
    have h := Finset.mem_Icc.mp (show l∈Finset.Icc (-(m:ℤ)*(k:ℤ)) ((m:ℤ)*(k:ℤ)) from hl')
    apply Finset.mem_Icc.mpr
    constructor <;> linarith only [h.1,h.2,hl,hh]
  have hout (j : ℤ) (hj : j∈r110_window N) (hn : j∉T) :
      CertificateSoundness.exactCoeff s U k (j-n)*z^j=0 := by
    have hnot : j-n∉ShortG1.r93_window m k := by
      intro h
      exact hn (Finset.mem_image.mpr ⟨j-n,h,by ring⟩)
    have hnot' : j-n < -(m:ℤ)*(k:ℤ) ∨ (m:ℤ)*(k:ℤ)<j-n := by
      simpa only [ShortG1.r93_window,Finset.mem_Icc,not_and_or,not_le] using hnot
    rw [CertificateSoundness.exact_support s U m hs k (j-n) hnot',zero_mul]
  calc
    _ = ∑ j∈T,CertificateSoundness.exactCoeff s U k (j-n)*z^j :=
      (Finset.sum_subset hsub hout).symm
    _ = _ := by
      unfold ShortG1.r93_eval
      dsimp [T]
      rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [add_sub_cancel_right,zpow_add₀ hz]
        ring
      · intro a ha b hb he
        exact add_right_cancel he

/-- Exact evaluation of the SAME convolution as R109. -/
theorem r110_degree_eval (s T : Finset ℤ) (U B : ℤ → ℂ) (m k N : ℕ)
    (hs : ∀ i∈s,-(m:ℤ)≤i ∧ i≤(m:ℤ))
    (hT : ∀ n∈T,-(N:ℤ)≤n-(m:ℤ)*(k:ℤ) ∧ n+(m:ℤ)*(k:ℤ)≤(N:ℤ))
    (z : ℂ) (hz : z≠0) :
    (∑ j∈r110_window N,r110_degree s T U B k j*z^j)=
      (∑ n∈T,B n*z^n)*(∑ i∈s,U i*z^i)^k/(k.factorial:ℂ) := by
  calc
    _ = ∑ n∈T,B n*(∑ j∈r110_window N,
          CertificateSoundness.exactCoeff s U k (j-n)*z^j) := by
      unfold r110_degree
      simp_rw [Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mul_sum]
    _ = (∑ n∈T,B n*z^n)*ShortG1.r93_eval s U m k z := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n hn
      rw [r110_shift_eval s U m k N hs n (hT n hn).1 (hT n hn).2 z hz]
      ring
    _ = _ := by
      rw [ShortG1.r93_exactCoeff_eval s U m hs z hz k]
      ring

/-- The window [-70,70] includes every coefficient of G8.
This is exact support, not a further numerical tail estimate. -/
theorem r110_G8_degree (U B : ℤ → ℂ) (k : ℕ) (hk : k≤10)
    (z : ℂ) (hz : z≠0) :
    (∑ j∈r110_window 70,r110_degree (r110_window 6) (r110_window 10) U B k j*z^j)=
      (∑ n∈r110_window 10,B n*z^n)*(∑ i∈r110_window 6,U i*z^i)^k/(k.factorial:ℂ) := by
  apply r110_degree_eval (r110_window 6) (r110_window 10) U B 6 k 70
    (fun i hi => Finset.mem_Icc.mp hi) _ z hz
  intro n hn
  have h := Finset.mem_Icc.mp (show n∈Finset.Icc (-10:ℤ) 10 from hn)
  have hk' : (k:ℤ)≤10 := by exact_mod_cast hk
  constructor <;> norm_num <;> linarith only [h.1,h.2,hk']

/-- The exponential shift is the integer power of ONE complex phase.
No assumption that the phase is real is introduced. -/
theorem r110_phase_power (c : ℂ) (n : ℤ) :
    Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*c)=
      (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*c))^n := by
  rw [← Complex.exp_int_mul]
  congr 1 <;> ring

/-- The actual target expansion used in R105 at the actual source
point, with the same normalized source perturbation. -/
theorem r110_source_value (J g F u : ℂ → ℂ) (c x : ℂ)
    (hJ : J x=g (F x)+(3:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(F x-x))
    (hu : u x=2*(Real.pi:ℂ)*Complex.I*(F x-x-c)) :
    J x=6*(Real.pi:ℂ)*Complex.I*c+3*u x+g (F x) := by
  rw [hJ,hu]
  ring

/-- At each positive Taylor degree the actual shifted real target
coefficient is exactly D(n,k) times the same phase.
The mass term 3 at (n,k)=(0,1) is included in D. -/
theorem r110_D_identity (A : ℤ → ℝ) (B : ℤ → ℂ) (xi : ℂ)
    (n : ℤ) (k : ℕ) (hk : 0<k) (hn : n.natAbs≤10)
    (hB : B n=(A n:ℂ)*xi^n) :
    (n:ℂ)^k*B n+(if n=0 ∧ k=1 then 3 else 0)=
      (r108_D A n k:ℂ)*xi^n := by
  by_cases hn0 : n=0
  · subst n
    by_cases hk1 : k=1
    · subst k
      norm_num [r108_D]
    · simp [r108_D,hk1,show k≠0 by omega]
  · simp only [r108_D,if_neg hn0,if_pos hn,false_and]
    rw [hB]
    push_cast
    ring

end
end Goldberg

#print axioms Goldberg.r110_shift_eval
#print axioms Goldberg.r110_degree_eval
#print axioms Goldberg.r110_G8_degree
#print axioms Goldberg.r110_phase_power
#print axioms Goldberg.r110_source_value
#print axioms Goldberg.r110_D_identity
