import Goldberg.R24ShortCertificate

namespace Goldberg
namespace CertificateSoundness
noncomputable section
open scoped BigOperators

/-- Outward-rounded scaled integer convolution bounds one exact complex
Taylor coefficient. The inputs may be arbitrary complex coefficients. -/
theorem scaled_step (s : Finset ℤ) (a b : ℤ → ℂ) (A B : ℤ → ℕ)
    (scale k : ℕ) (j : ℤ) (hs : 0 < scale) (hk : 0 < k)
    (ha : ∀ i, ‖a i‖ * (scale : ℝ) ≤ (A i : ℝ))
    (hb : ∀ i, ‖b i‖ * (scale : ℝ) ≤ (B i : ℝ)) :
    ‖(∑ i ∈ s, a i * b (j-i)) / (k : ℂ)‖ * (scale : ℝ) ≤
      (ShortG1.ceilDiv (∑ i ∈ s, A i * B (j-i)) (scale*k) : ℝ) := by
  have hsR : 0 < (scale : ℝ) := by exact_mod_cast hs
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let N : ℕ := ∑ i ∈ s, A i * B (j-i)
  have hsum : ‖∑ i ∈ s, a i*b (j-i)‖ * (scale : ℝ)^2 ≤ (N : ℝ) := by
    calc
      _ ≤ (∑ i ∈ s, ‖a i*b (j-i)‖) * (scale : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (sq_nonneg _)
      _ = ∑ i ∈ s, ‖a i*b (j-i)‖ * (scale : ℝ)^2 := by rw [Finset.sum_mul]
      _ ≤ (N : ℝ) := by
        dsimp [N]
        push_cast
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul]
        calc
          _ = (‖a i‖ * (scale : ℝ)) * (‖b (j-i)‖ * (scale : ℝ)) := by ring
          _ ≤ (A i : ℝ) * (B (j-i) : ℝ) :=
            mul_le_mul (ha i) (hb (j-i)) (by positivity) (by positivity)
  have hceil : N ≤ (scale*k)*ShortG1.ceilDiv N (scale*k) :=
    ShortG1.ceilDiv_sound N (scale*k) (Nat.mul_pos hs hk)
  have hceilR : (N : ℝ) ≤ (scale : ℝ)*(k : ℝ) *
      (ShortG1.ceilDiv N (scale*k) : ℝ) := by exact_mod_cast hceil
  have hkn : ‖(k : ℂ)‖ = (k : ℝ) := by simp
  rw [norm_div, hkn]
  change ‖∑ i ∈ s, a i*b (j-i)‖ / (k : ℝ) * (scale : ℝ) ≤
    (ShortG1.ceilDiv N (scale*k) : ℝ)
  calc
    _ = (‖∑ i ∈ s, a i*b (j-i)‖ * (scale : ℝ)^2) /
      ((scale : ℝ)*(k : ℝ)) := by
        field_simp [ne_of_gt hsR, ne_of_gt hkR] <;> ring
    _ ≤ _ := (div_le_iff₀ (mul_pos hsR hkR)).2
      (by simpa [mul_comm,mul_left_comm,mul_assoc] using hsum.trans hceilR)

/-- Exact coefficient of u^k/k!, where u is the Laurent polynomial
with coefficients a indexed by the finite set s. -/
def exactCoeff (s : Finset ℤ) (a : ℤ → ℂ) : ℕ → ℤ → ℂ
  | 0, j => if j = 0 then 1 else 0
  | k+1, j => (∑ i ∈ s, a i * exactCoeff s a k (j-i)) / ((k+1 : ℕ) : ℂ)

/-- Rounded integer implementation of the same recurrence. No finite
array representation or truncation of j is needed for this theorem. -/
def intCoeff (s : Finset ℤ) (A : ℤ → ℕ) (scale : ℕ) : ℕ → ℤ → ℕ
  | 0, j => if j = 0 then scale else 0
  | k+1, j => ShortG1.ceilDiv
      (∑ i ∈ s, A i * intCoeff s A scale k (j-i)) (scale*(k+1))

/-- Inductive soundness for every Taylor degree and every Laurent
index, not a check of only finitely many output numbers. -/
theorem all_degrees (s : Finset ℤ) (a : ℤ → ℂ) (A : ℤ → ℕ)
    (scale : ℕ) (hs : 0 < scale)
    (ha : ∀ i, ‖a i‖ * (scale : ℝ) ≤ (A i : ℝ)) :
    ∀ k j, ‖exactCoeff s a k j‖ * (scale : ℝ) ≤
      (intCoeff s A scale k j : ℝ) := by
  intro k
  induction k with
  | zero =>
      intro j
      by_cases hj : j = 0
      · simp [exactCoeff,intCoeff,hj]
      · simp [exactCoeff,intCoeff,hj]
  | succ k ih =>
      intro j
      simp only [exactCoeff,intCoeff]
      exact scaled_step s a (exactCoeff s a k) A (intCoeff s A scale k)
        scale (k+1) j hs (Nat.succ_pos k) ha ih

/-- The exact Laurent coefficient vanishes outside [-mk,mk] if the
input support is contained in [-m,m]. This justifies finite windows
when evaluating any finite number of Taylor degrees. -/
theorem exact_support (s : Finset ℤ) (a : ℤ → ℂ) (m : ℕ)
    (hm : ∀ i ∈ s, -(m:ℤ) ≤ i ∧ i ≤ (m:ℤ)) :
    ∀ (k : ℕ) (j : ℤ), (j < -(m:ℤ)*(k:ℤ) ∨ (m:ℤ)*(k:ℤ) < j) →
      exactCoeff s a k j = 0 := by
  intro k
  induction k with
  | zero =>
      intro j hj
      have hne : j ≠ 0 := by
        simp only [Nat.cast_zero,mul_zero] at hj
        omega
      simp [exactCoeff,hne]
  | succ k ih =>
      intro j hj
      simp only [exactCoeff]
      have hsum : (∑ i ∈ s, a i * exactCoeff s a k (j-i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have h := hm i hi
        have hout : j-i < -(m:ℤ)*(k:ℤ) ∨ (m:ℤ)*(k:ℤ) < j-i := by
          push_cast at hj
          rcases hj with hj | hj
          · left
            nlinarith only [h.1,hj]
          · right
            nlinarith only [h.2,hj]
        rw [ih (j-i) hout,mul_zero]
      rw [hsum,zero_div]

end
end CertificateSoundness
end Goldberg
#print axioms Goldberg.CertificateSoundness.scaled_step
#print axioms Goldberg.CertificateSoundness.all_degrees
#print axioms Goldberg.CertificateSoundness.exact_support
