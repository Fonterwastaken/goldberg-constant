import Goldberg.R35ThetaTail
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace Goldberg
noncomputable section
open scoped BigOperators

/-- Exact frequency selection, valid for positive and negative modes.
This is the discrete Fourier aliasing identity for the roots of unity. -/
theorem r36_root_filter (ω : ℂ) (N : ℕ) (k : ℤ)
    (hω : IsPrimitiveRoot ω N) :
    (∑ j ∈ Finset.range N, (ω^k)^j) =
      if (N:ℤ) ∣ k then (N:ℂ) else 0 := by
  classical
  by_cases hk : (N:ℤ) ∣ k
  · have h := (hω.zpow_eq_one_iff_dvd k).2 hk
    simp [hk,h]
  · have hne := fun h : ω^k=1 => hk ((hω.zpow_eq_one_iff_dvd k).1 h)
    have hpow : (ω^k)^N=1 := by
      rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,hω.zpow_eq_one,one_zpow]
    rw [if_neg hk,geom_sum_eq hne,hpow,sub_self,zero_div]

/-- Exchange a finite sampling sum with a summable Laurent series,
without replacing an infinite series by an unverified finite cutoff. -/
theorem r36_sum_tsum_comm {ι κ : Type*} (s : Finset ι) (f : ι → κ → ℂ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun k => ∑ i ∈ s, f i k) ∧
    (∑ i ∈ s, ∑' k, f i k) = ∑' k, ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty,tsum_zero]
      exact ⟨summable_zero,True.intro⟩
  | insert i s hi ih =>
      have hfi := hf i (Finset.mem_insert_self _ _)
      obtain ⟨hs,he⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hsum : (fun k => ∑ j ∈ insert i s, f j k) =
        fun k => f i k+(∑ j ∈ s, f j k) := by
          funext k
          rw [Finset.sum_insert hi]
      rw [hsum]
      refine ⟨hfi.add hs,?_⟩
      rw [Finset.sum_insert hi,he,hfi.tsum_add hs]

/-- Unnormalized DFT of an absolutely convergent Laurent series. The
offset phase is encoded in the coefficients A, so the statement is
valid for any grid origin. -/
theorem r36_dft_alias (ω : ℂ) (N : ℕ) (n : ℤ) (A : ℤ → ℂ)
    (hω : IsPrimitiveRoot ω N)
    (hs : ∀ j ∈ Finset.range N,
      Summable (fun k : ℤ => A k*(ω^(k-n))^j)) :
    (∑ j ∈ Finset.range N, ∑' k : ℤ, A k*(ω^(k-n))^j) =
      ∑' k : ℤ, if (N:ℤ) ∣ (k-n) then (N:ℂ)*A k else 0 := by
  classical
  have h := (r36_sum_tsum_comm (Finset.range N)
    (fun (j : ℕ) (k : ℤ) => A k*(ω^(k-n))^j) hs).2
  rw [h]
  apply tsum_congr
  intro k
  rw [← Finset.mul_sum,r36_root_filter ω N (k-n) hω]
  split_ifs <;> ring

/-- The actual grid root used by the 128-point sampling certificate. -/
theorem r36_grid128_primitive :
    IsPrimitiveRoot (Complex.exp (2*(Real.pi:ℂ)*Complex.I/128)) 128 := by
  exact Complex.isPrimitiveRoot_exp 128 (by decide)

end
end Goldberg
#print axioms Goldberg.r36_root_filter
#print axioms Goldberg.r36_sum_tsum_comm
#print axioms Goldberg.r36_dft_alias
#print axioms Goldberg.r36_grid128_primitive
