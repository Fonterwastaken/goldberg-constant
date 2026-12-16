import Goldberg.R45ArraySoundness

namespace Goldberg
namespace ShortG1
noncomputable section
open scoped BigOperators

/-- Outward-rounded multiplication as used by coeff and jweight.
This is the actual ceilDiv operation from the checked certificate. -/
theorem r46_scaled_mul (x y : ℝ) (X Y : ℕ)
    (hx : 0≤x) (hy : 0≤y)
    (hX : x*(S:ℝ)≤(X:ℝ)) (hY : y*(S:ℝ)≤(Y:ℝ)) :
    x*y*(S:ℝ)≤(ceilDiv (X*Y) S:ℝ) := by
  have hs : (0:ℝ)<S := by norm_num [S]
  have h := mul_le_mul hX hY (mul_nonneg hy hs.le) (by positivity)
  have hc : X*Y≤S*ceilDiv (X*Y) S := ceilDiv_sound _ _ (by decide)
  have hc' : (X:ℝ)*(Y:ℝ)≤(S:ℝ)*(ceilDiv (X*Y) S:ℝ) := by exact_mod_cast hc
  apply (le_of_mul_le_mul_left · hs)
  calc
    (S:ℝ)*(x*y*(S:ℝ)) = (x*(S:ℝ))*(y*(S:ℝ)) := by ring
    _ ≤ (X:ℝ)*(Y:ℝ) := h
    _ ≤ _ := hc'

private theorem r46_list_range_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ,Finset.sum_range_succ,ih]

/-- Every actual coeff entry majorizes the finite complex sum to
which it corresponds. B is the already differentiated Fourier
coefficient, bounded by the stored |mode|^k weight. -/
theorem r46_coeff_sound (a v : List ℕ) (k j : ℕ)
    (B : ℕ → ℂ) (c : ℤ → ℂ)
    (hB : ∀ n∈Finset.range 9,
      ‖B n‖*(S:ℝ)≤((a.getD n 0 * ((n:ℤ)-4).natAbs^k : ℕ):ℝ))
    (hc : ∀ i, ‖c i‖*(S:ℝ)≤(getV v i:ℝ)) :
    ‖(if k=1 then 2*c (j:ℤ) else 0)+
      ∑ n∈Finset.range 9,B n*c ((j:ℤ)-((n:ℤ)-4))‖*(S:ℝ)≤
      (coeff a v k j:ℝ) := by
  let T : ℕ → ℂ := fun n => B n*c ((j:ℤ)-((n:ℤ)-4))
  have hT (n : ℕ) (hn : n∈Finset.range 9) :
      ‖T n‖*(S:ℝ)≤
        (ceilDiv (a.getD n 0*((n:ℤ)-4).natAbs^k*
          getV v ((j:ℤ)-((n:ℤ)-4))) S:ℝ) := by
    dsimp [T]
    rw [norm_mul]
    exact r46_scaled_mul _ _ _ _ (norm_nonneg _) (norm_nonneg _) (hB n hn) (hc _)
  have hsum : ‖∑ n∈Finset.range 9,T n‖*(S:ℝ)≤
      ((∑ n∈Finset.range 9,ceilDiv (a.getD n 0*((n:ℤ)-4).natAbs^k*
        getV v ((j:ℤ)-((n:ℤ)-4))) S:ℕ):ℝ) := by
    calc
      _ ≤ (∑ n∈Finset.range 9,‖T n‖)*(S:ℝ) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ = ∑ n∈Finset.range 9,‖T n‖*(S:ℝ) := by rw [Finset.sum_mul]
      _ ≤ _ := by push_cast; exact Finset.sum_le_sum hT
  have hfirst : ‖(if k=1 then (2:ℂ)*c (j:ℤ) else 0)‖*(S:ℝ)≤
      ((if k=1 then 2*getV v (j:ℤ) else 0:ℕ):ℝ) := by
    by_cases h : k=1
    · simp only [h,if_true,norm_mul,Nat.cast_mul,Nat.cast_ofNat]
      rw [show ‖(2:ℂ)‖=2 by norm_num,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc _) (by norm_num)
    · simp [h]
  unfold coeff
  rw [r46_list_range_sum,Nat.cast_add]
  calc
    _ ≤ (‖(if k=1 then (2:ℂ)*c (j:ℤ) else 0)‖+‖∑ n∈Finset.range 9,T n‖)*(S:ℝ) :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
    _ = ‖(if k=1 then (2:ℂ)*c (j:ℤ) else 0)‖*(S:ℝ)+
        ‖∑ n∈Finset.range 9,T n‖*(S:ℝ) := by ring
    _ ≤ _ := add_le_add hfirst hsum

/-- Soundness of one actual derivative weight entry; no replacement
of the stored weight by a floating-point value is made. -/
theorem r46_weight_sound (a v : List ℕ) (k j : ℕ) (x w : ℝ)
    (hx : 0≤x) (hw : 0≤w)
    (hX : x*(S:ℝ)≤(coeff a v k (j+1):ℝ))
    (hW : w*(S:ℝ)≤(jweight.getD j 0:ℝ)) :
    x*w*(S:ℝ)≤(ceilDiv (coeff a v k (j+1)*jweight.getD j 0) S:ℝ) :=
  r46_scaled_mul _ _ _ _ hx hw hX hW

end
end ShortG1
end Goldberg
#print axioms Goldberg.ShortG1.r46_scaled_mul
#print axioms Goldberg.ShortG1.r46_coeff_sound
#print axioms Goldberg.ShortG1.r46_weight_sound
