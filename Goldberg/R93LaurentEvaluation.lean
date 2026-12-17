import Goldberg.R48Certificate

namespace Goldberg.ShortG1
open scoped BigOperators
noncomputable section

/-- Finite Laurent evaluation of the existing exact convolution.
The support window is determined by the already proved support
theorem, so it is not a new numerical approximation. -/
def r93_window (m k : ℕ) : Finset ℤ :=
  Finset.Icc (-(m:ℤ)*(k:ℤ)) ((m:ℤ)*(k:ℤ))

def r93_eval (s : Finset ℤ) (U : ℤ → ℂ) (m k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ r93_window m k, CertificateSoundness.exactCoeff s U k j * z^j

theorem r93_shift_sum (s : Finset ℤ) (U : ℤ → ℂ) (m k : ℕ)
    (hs : ∀ i ∈ s, -(m:ℤ) ≤ i ∧ i ≤ (m:ℤ)) (i : ℤ) (hi : i∈s)
    (z : ℂ) (hz : z≠0) :
    (∑ j∈r93_window m (k+1),
      CertificateSoundness.exactCoeff s U k (j-i)*z^j) =
      z^i*r93_eval s U m k z := by
  let T := (r93_window m k).image (fun j : ℤ => j+i)
  have hsub : T ⊆ r93_window m (k+1) := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
    have hl' := Finset.mem_Icc.mp (show l∈Finset.Icc (-(m:ℤ)*(k:ℤ)) ((m:ℤ)*(k:ℤ)) from hl)
    have hi' := hs i hi
    change l+i∈Finset.Icc (-(m:ℤ)*((k+1:ℕ):ℤ)) ((m:ℤ)*((k+1:ℕ):ℤ))
    apply Finset.mem_Icc.mpr
    push_cast
    constructor <;> nlinarith only [hl'.1,hl'.2,hi'.1,hi'.2]
  have hout (j : ℤ) (hj : j∈r93_window m (k+1)) (hn : j∉T) :
      CertificateSoundness.exactCoeff s U k (j-i)*z^j=0 := by
    have hnot : j-i∉r93_window m k := by
      intro h
      apply hn
      exact Finset.mem_image.mpr ⟨j-i,h,by ring⟩
    have hnot' : j-i < -(m:ℤ)*(k:ℤ) ∨ (m:ℤ)*(k:ℤ)<j-i := by
      simp only [r93_window,Finset.mem_Icc,not_and_or,not_le] at hnot
      exact hnot
    rw [CertificateSoundness.exact_support s U m hs k (j-i) hnot',zero_mul]
  calc
    _ = ∑ j∈T,CertificateSoundness.exactCoeff s U k (j-i)*z^j :=
      (Finset.sum_subset hsub hout).symm
    _ = z^i*r93_eval s U m k z := by
      unfold r93_eval
      dsimp [T]
      rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [add_sub_cancel_right,zpow_add₀ hz]
        ring
      · intro a ha b hb he
        exact add_right_cancel he

/-- The kernel recurrence really evaluates u(z)^k/k!.
In particular the integer certificate is about the finite Taylor
polynomial of the original Laurent series, not an arbitrary sequence. -/
theorem r93_exactCoeff_eval (s : Finset ℤ) (U : ℤ → ℂ) (m : ℕ)
    (hs : ∀ i ∈ s, -(m:ℤ) ≤ i ∧ i ≤ (m:ℤ))
    (z : ℂ) (hz : z≠0) (k : ℕ) :
    r93_eval s U m k z =
      (∑ i∈s,U i*z^i)^k/(k.factorial:ℂ) := by
  induction k with
  | zero =>
      simp [r93_eval,r93_window,CertificateSoundness.exactCoeff]
  | succ k ih =>
      have hstep : r93_eval s U m (k+1) z =
          ((∑ i∈s,U i*z^i)*r93_eval s U m k z)/((k+1:ℕ):ℂ) := by
        calc
          _ = (∑ j∈r93_window m (k+1), (∑ i∈s,
                U i*CertificateSoundness.exactCoeff s U k (j-i))*z^j)/((k+1:ℕ):ℂ) := by
            unfold r93_eval
            simp only [CertificateSoundness.exactCoeff]
            simp_rw [div_mul_eq_mul_div]
            rw [Finset.sum_div]
          _ = (∑ i∈s,U i*(∑ j∈r93_window m (k+1),
                CertificateSoundness.exactCoeff s U k (j-i)*z^j))/((k+1:ℕ):ℂ) := by
            congr 1
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
          _ = _ := by
            congr 1
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            rw [r93_shift_sum s U m k hs i hi z hz]
            ring
      rw [hstep,ih,Nat.factorial_succ,Nat.cast_mul,pow_succ]
      have h1 : (k.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
      have h2 : ((k+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero k
      field_simp [h1,h2] <;> ring

/-- The actual seven-index convolution of the short certificate. -/
theorem r93_short_eval (U : ℤ → ℂ) (z : ℂ) (hz : z≠0) (k : ℕ) :
    r93_eval shortSupport U 3 k z =
      (∑ i∈shortSupport,U i*z^i)^k/(k.factorial:ℂ) :=
  r93_exactCoeff_eval shortSupport U 3 shortSupport_bound z hz k

end
end Goldberg.ShortG1

#print axioms Goldberg.ShortG1.r93_shift_sum
#print axioms Goldberg.ShortG1.r93_exactCoeff_eval
#print axioms Goldberg.ShortG1.r93_short_eval
