import R108G8SignedBoxes

namespace Goldberg
open Complex NoWanderingDomains
open scoped BigOperators
noncomputable section

/-- Interval of D on the same target A, including its mass term
and the exact zero extension outside the retained target modes. -/
def r109_Dlo (L H : ℤ → ℝ) (n : ℤ) (k : ℕ) : ℝ :=
  if n=0 then (if k=1 then 3 else 0)
  else if n.natAbs≤10 then min ((n:ℝ)^k*L n) ((n:ℝ)^k*H n) else 0

def r109_Dhi (L H : ℤ → ℝ) (n : ℤ) (k : ℕ) : ℝ :=
  if n=0 then (if k=1 then 3 else 0)
  else if n.natAbs≤10 then max ((n:ℝ)^k*L n) ((n:ℝ)^k*H n) else 0

theorem r109_Dbox (A L H : ℤ → ℝ) (n : ℤ) (k : ℕ)
    (hA : ∀ j, j≠0 → j.natAbs≤10 → L j≤A j ∧ A j≤H j) :
    r109_Dlo L H n k≤r108_D A n k ∧ r108_D A n k≤r109_Dhi L H n k := by
  by_cases hn : n=0
  · simp [r109_Dlo,r109_Dhi,r108_D,hn]
  by_cases hN : n.natAbs≤10
  · simpa only [r109_Dlo,r109_Dhi,r108_D,if_neg hn,if_pos hN] using
      r108_mul_fixed ((n:ℝ)^k) (A n) (L n) (H n) (hA n hn hN).1 (hA n hn hN).2
  · simp [r109_Dlo,r109_Dhi,r108_D,hn,hN]

def r109_Klo (L H : ℤ → ℝ) (n : ℤ) (k : ℕ) : ℝ :=
  if n=1 ∧ k=1 then 0 else
    r109_Dlo L H n k-r108_prodHi (L 1/3) (H 1/3)
      (r109_Dlo L H (n-1) k) (r109_Dhi L H (n-1) k)

def r109_Khi (L H : ℤ → ℝ) (n : ℤ) (k : ℕ) : ℝ :=
  if n=1 ∧ k=1 then 0 else
    r109_Dhi L H n k-r108_prodLo (L 1/3) (H 1/3)
      (r109_Dlo L H (n-1) k) (r109_Dhi L H (n-1) k)

/-- All signed differences, using the same actual coefficient A1. -/
theorem r109_Kbox (A L H : ℤ → ℝ) (n : ℤ) (k : ℕ)
    (hA : ∀ j, j≠0 → j.natAbs≤10 → L j≤A j ∧ A j≤H j) :
    r109_Klo L H n k≤r108_K A n k ∧ r108_K A n k≤r109_Khi L H n k := by
  by_cases hz : n=1 ∧ k=1
  · obtain ⟨rfl,rfl⟩ := hz
    simp [r109_Klo,r109_Khi,r108_cancel_exact]
  have h1 := hA 1 (by decide) (by decide)
  have ha : L 1/3≤A 1/3 ∧ A 1/3≤H 1/3 :=
    ⟨div_le_div_of_nonneg_right h1.1 (by norm_num),
      div_le_div_of_nonneg_right h1.2 (by norm_num)⟩
  simpa only [r109_Klo,r109_Khi,r108_K,if_neg hz] using
    r108_difference_box _ _ _ _ _ _ _ _ _
      (r109_Dbox A L H n k hA) (r109_Dbox A L H (n-1) k hA) ha

/-- Actual positive projection at one degree. The two successive
ceilings are precisely the R74/R109 algorithm, not an independent
bound on the convolution. -/
theorem r109_positive_degree (T : Finset ℤ) (s : Finset ℤ)
    (U : ℤ → ℂ) (Ub : ℤ → ℕ) (D : ℤ → ℂ) (Db : ℤ → ℕ)
    (scale k : ℕ) (j : ℤ) (w : ℂ) (W : ℕ)
    (hs : 0<scale)
    (hU : ∀ n,‖U n‖*(scale:ℝ)≤(Ub n:ℝ))
    (hD : ∀ n∈T,‖D n‖*(scale:ℝ)≤(Db n:ℝ))
    (hw : ‖w‖*(scale:ℝ)≤(W:ℝ)) :
    ‖(∑ n∈T,D n*CertificateSoundness.exactCoeff s U k (j-n))*w‖*
      (scale:ℝ)≤(ShortG1.ceilDiv
        ((∑ n∈T,ShortG1.ceilDiv (Db n*
          CertificateSoundness.intCoeff s Ub scale k (j-n)) scale)*W) scale:ℝ) := by
  have h := CertificateSoundness.r104_taylor_scaled_sum T s U Ub scale k
    D Db (fun n => j-n) hs hU hD
  rw [norm_mul]
  exact CertificateSoundness.r104_scaled_mul scale _ W _ _ hs
    (norm_nonneg _) (norm_nonneg _) h hw

/-- Sum all positive projections in one degree with the actual
same convolution and independent integer weight bounds. -/
theorem r109_positive_sum (T J : Finset ℤ) (s : Finset ℤ)
    (U : ℤ → ℂ) (Ub : ℤ → ℕ) (D : ℤ → ℂ) (Db : ℤ → ℕ)
    (scale k : ℕ) (w : ℤ → ℂ) (W : ℤ → ℕ)
    (hs : 0<scale)
    (hU : ∀ n,‖U n‖*(scale:ℝ)≤(Ub n:ℝ))
    (hD : ∀ n∈T,‖D n‖*(scale:ℝ)≤(Db n:ℝ))
    (hw : ∀ j∈J,‖w j‖*(scale:ℝ)≤(W j:ℝ)) :
    ‖∑ j∈J,(∑ n∈T,D n*CertificateSoundness.exactCoeff s U k (j-n))*w j‖*
      (scale:ℝ)≤((∑ j∈J,ShortG1.ceilDiv
        ((∑ n∈T,ShortG1.ceilDiv (Db n*
          CertificateSoundness.intCoeff s Ub scale k (j-n)) scale)*W j) scale:ℕ):ℝ) := by
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  push_cast
  exact Finset.sum_le_sum (fun j hj =>
    r109_positive_degree T s U Ub D Db scale k j (w j) (W j) hs hU hD (hw j hj))

end
end Goldberg

#print axioms Goldberg.r109_Dbox
#print axioms Goldberg.r109_Kbox
#print axioms Goldberg.r109_positive_degree
#print axioms Goldberg.r109_positive_sum
