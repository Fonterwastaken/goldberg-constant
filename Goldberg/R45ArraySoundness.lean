import Goldberg.R27CertificateSoundness

namespace Goldberg
namespace ShortG1
noncomputable section
open scoped BigOperators

/-- The seven indices of the actual short certificate, not a new
convolution implementation. -/
def shortSupport : Finset ℤ := (Finset.range 7).image (fun n : ℕ => (n:ℤ)-3)

def getU (u : List ℕ) (j : ℤ) : ℕ :=
  if j+3<0 then 0 else u.getD (j+3).toNat 0

def iter (u : List ℕ) : ℕ → List ℕ
  | 0 => initial
  | k+1 => next u (iter u k) (k+1)

theorem shortSupport_bound (j : ℤ) (hj : j ∈ shortSupport) :
    -(3:ℤ) ≤ j ∧ j ≤ 3 := by
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
  have hn' := Finset.mem_range.mp hn
  omega

private theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

/-- Every stored entry of the actual next function is exactly the
rounded convolution of the preceding stored entries, zero-extended. -/
theorem next_entry (u v : List ℕ) (k : ℕ) (j : ℤ)
    (hj : -24 ≤ j ∧ j ≤ 24) :
    getV (next u v k) j =
      ceilDiv (∑ i ∈ shortSupport, getU u i * getV v (j-i)) (S*k) := by
  have hn : ¬ j+24<0 := by omega
  have hidx : (j+24).toNat < 49 := by omega
  have hcast : ((j+24).toNat:ℤ)-24=j := by omega
  conv_lhs => unfold getV
  rw [if_neg hn]
  unfold next
  have hl : (j+24).toNat <
      ((List.range 49).map (fun n => ceilDiv
        (((List.range 7).map fun i => u.getD i 0 *
          getV v ((n:ℤ)-24-((i:ℤ)-3))).sum) (S*k))).length := by
    simpa using hidx
  rw [List.getD_eq_getElem _ _ hl]
  simp only [List.getElem_map, List.getElem_range, hcast]
  rw [list_sum_range]
  unfold shortSupport
  rw [Finset.sum_image]
  · apply congrArg (fun x : ℕ => ceilDiv x (S*k))
    apply Finset.sum_congr rfl
    intro n _
    have hi : ((n:ℤ)-3)+3=(n:ℤ) := by ring
    have hflat (l : List ℕ) : l.flatMap (fun x => [(x:ℤ)]) = l.map (fun x => (x:ℤ)) := by
      induction l with
      | nil => rfl
      | cons x l ih => simp [ih]
    have hnon : ¬ (n:ℤ)<0 := by omega
    simp [getU,hi,hflat,hcast,hnon]
  · intro x _ y _ h
    omega

/-- The actual finite-window recurrence is sound at every Taylor
degree used by the short G1 certificate. Outside the window, the exact
coefficient is zero by the previously checked support theorem. -/
theorem iter_sound (u : List ℕ) (a : ℤ → ℂ)
    (ha : ∀ i, ‖a i‖*(S:ℝ) ≤ (getU u i:ℝ)) :
    ∀ k ≤ 8, ∀ j : ℤ,
      ‖CertificateSoundness.exactCoeff shortSupport a k j‖*(S:ℝ)
        ≤ (getV (iter u k) j:ℝ) := by
  intro k
  induction k with
  | zero =>
      intro _ j
      by_cases hj : j=0
      · subst j
        have h : getV initial 0=S := by decide
        simp [CertificateSoundness.exactCoeff,iter,h]
      · simp [CertificateSoundness.exactCoeff,hj]
  | succ k ih =>
      intro hk j
      by_cases hj : -24≤j ∧ j≤24
      · rw [iter,next_entry u (iter u k) (k+1) j hj]
        simp only [CertificateSoundness.exactCoeff]
        exact CertificateSoundness.scaled_step shortSupport a
          (CertificateSoundness.exactCoeff shortSupport a k)
          (getU u) (getV (iter u k)) S (k+1) j
          (by decide) (Nat.succ_pos k) ha (ih (by omega))
      · have hout : j< -(3:ℤ)*((k+1:ℕ):ℤ) ∨ (3:ℤ)*((k+1:ℕ):ℤ)<j := by
          push_neg at hj
          have hkk : (k:ℤ)+1≤8 := by omega
          push_cast
          by_cases h : j < -24
          · left; omega
          · right; have hh := hj (by omega); omega
        rw [CertificateSoundness.exact_support shortSupport a 3
          (by intro i hi; simpa using shortSupport_bound i hi) (k+1) j hout]
        simp

end
end ShortG1
end Goldberg
#print axioms Goldberg.ShortG1.shortSupport_bound
#print axioms Goldberg.ShortG1.next_entry
#print axioms Goldberg.ShortG1.iter_sound
