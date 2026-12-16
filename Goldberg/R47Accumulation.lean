import Goldberg.R46WeightedSoundness

namespace Goldberg
namespace ShortG1
noncomputable section
open scoped BigOperators

/-- This is the actual accumulation increment of upper. -/
def increment (a v : List ℕ) (k : ℕ) : ℕ :=
  ((List.range 6).map fun j =>
    ceilDiv (coeff a v k (j+1)*jweight.getD j 0) S).sum

def foldPrefix (u a : List ℕ) (n : ℕ) : List ℕ × ℕ :=
  (List.range n).foldl (fun st k =>
    let v := next u st.1 (k+1)
    (v,st.2+increment a v (k+1))) (initial,base a)

theorem prefix_succ (u a : List ℕ) (n : ℕ) :
    foldPrefix u a (n+1) =
      let p := foldPrefix u a n
      let v := next u p.1 (n+1)
      (v,p.2+increment a v (n+1)) := by
  unfold foldPrefix
  rw [List.range_succ,List.foldl_append]
  rfl

/-- The state and integer accumulation of the actual fold agree with
the coefficient recurrence and a finite sum of all increments. -/
theorem prefix_exact (u a : List ℕ) (n : ℕ) :
    foldPrefix u a n =
      (iter u n, base a+∑ k ∈ Finset.range n,increment a (iter u (k+1)) (k+1)) := by
  induction n with
  | zero => simp [foldPrefix,iter]
  | succ n ih =>
      rw [prefix_succ,ih,Finset.sum_range_succ]
      simp only [iter]
      congr 1 <;> omega

theorem upper_exact (u a : List ℕ) :
    upper u a = base a+∑ k ∈ Finset.range 8,increment a (iter u (k+1)) (k+1) := by
  have he : upper u a=(foldPrefix u a 8).2 := rfl
  rw [he,prefix_exact]

/-- Every stored derivative weight is an upper enclosure of the
actual rational weight (j+1) R^(j+1), R=.159688. -/
theorem weight_exact (j : Fin 6) :
    ((j.val+1:ℕ):ℝ)*(159688/1000000:ℝ)^(j.val+1)*(S:ℝ) ≤
      (jweight.getD j.val 0:ℝ) := by
  fin_cases j <;> norm_num [jweight,S,List.getD]

private theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ,Finset.sum_range_succ,ih]

/-- All six stored positive output modes can be accumulated without
introducing a new assumption about soundness of the sum. -/
theorem increment_sound (a v : List ℕ) (k : ℕ) (c : ℕ → ℂ)
    (hc : ∀ j ∈ Finset.range 6, ‖c (j+1)‖*(S:ℝ)≤(coeff a v k (j+1):ℝ)) :
    (∑ j ∈ Finset.range 6, ‖c (j+1)‖*((j+1:ℕ):ℝ)*(159688/1000000:ℝ)^(j+1))*(S:ℝ)
      ≤ (increment a v k:ℝ) := by
  unfold increment
  rw [list_sum_range,Finset.sum_mul]
  push_cast
  apply Finset.sum_le_sum
  intro j hj
  have hW := weight_exact ⟨j,Finset.mem_range.mp hj⟩
  have h := r46_weight_sound a v k j ‖c (j+1)‖
    (((j+1:ℕ):ℝ)*(159688/1000000:ℝ)^(j+1))
    (norm_nonneg _) (by positivity) (hc j hj) hW
  simpa only [mul_assoc,Nat.cast_add,Nat.cast_one] using h

/-- The complete integer accumulation, including the base term and
all eight Taylor degrees. Inputs are explicit local majorants; this
does not assert the missing analytic coefficient or tail bounds. -/
theorem upper_sound (u a : List ℕ) (B : ℝ) (C : ℕ → ℕ → ℂ)
    (hB : B*(S:ℝ)≤(base a:ℝ))
    (hC : ∀ k ∈ Finset.range 8, ∀ j ∈ Finset.range 6,
      ‖C (k+1) (j+1)‖*(S:ℝ)≤(coeff a (iter u (k+1)) (k+1) (j+1):ℝ)) :
    (B+∑ k ∈ Finset.range 8,
      ∑ j ∈ Finset.range 6, ‖C (k+1) (j+1)‖*((j+1:ℕ):ℝ)*(159688/1000000:ℝ)^(j+1))*(S:ℝ)
      ≤ (upper u a:ℝ) := by
  rw [upper_exact,Nat.cast_add,add_mul,Finset.sum_mul]
  push_cast
  apply add_le_add hB
  apply Finset.sum_le_sum
  intro k hk
  simpa only [Nat.cast_add,Nat.cast_one] using
    increment_sound a (iter u (k+1)) (k+1) (C (k+1)) (hC k hk)

end
end ShortG1
end Goldberg
#print axioms Goldberg.ShortG1.prefix_succ
#print axioms Goldberg.ShortG1.prefix_exact
#print axioms Goldberg.ShortG1.upper_exact
#print axioms Goldberg.ShortG1.weight_exact
#print axioms Goldberg.ShortG1.increment_sound
#print axioms Goldberg.ShortG1.upper_sound
