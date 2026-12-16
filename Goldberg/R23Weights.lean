import Goldberg.R23Analytic

namespace Goldberg
noncomputable section
open scoped BigOperators
open Set

/-- Gordan's alternative in the finite real velocity space. The
subspace consists of realizable first-order radial velocities.
This theorem does not assume the weights exist. -/
theorem stationary_dual_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Submodule ℝ (ι → ℝ))
    (hno : ∀ v ∈ V, ¬ ∀ i, v i < 0) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i)=1 ∧
      ∀ v ∈ V, (∑ i, lam i*v i)=0 := by
  classical
  let N : Set (ι → ℝ) := {v | ∀ i, v i < 0}
  have hNopen : IsOpen N := by
    have heq : N = ⋂ i : ι, {v : ι → ℝ | v i < 0} := by
      ext v
      simp [N]
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt (continuous_apply i) continuous_const
  have hNconv : Convex ℝ N := by
    intro x hx y hy a b ha hb hab
    intro i
    have hx' : x i < 0 := hx i
    have hy' : y i < 0 := hy i
    change a*x i+b*y i < 0
    by_cases h : 0 < a
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hx')
        (mul_nonpos_of_nonneg_of_nonpos hb hy'.le)
    · have h' : 0 < b := by linarith
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha hx'.le)
        (mul_neg_of_pos_of_neg h' hy')
  have hd : Disjoint N (V : Set (ι → ℝ)) := by
    rw [Set.disjoint_left]
    exact fun v hvN hvV => hno v hvV hvN
  obtain ⟨L,u,hL,hV⟩ := geometric_hahn_banach_open hNconv hNopen V.convex hd
  have hu : u ≤ 0 := by simpa using hV 0 V.zero_mem
  have hz : ∀ v ∈ V, L v=0 := by
    intro v hv
    by_contra hn
    have hh := hV (((u-1)/L v) • v) (V.smul_mem _ hv)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hh
    linarith
  let e : ι → (ι → ℝ) := fun i => Pi.single i 1
  let w : ι → ℝ := fun i => L (e i)
  let minusOne : ι → ℝ := fun _ => -1
  have hm : minusOne ∈ N := by intro i; exact neg_lt_zero.mpr zero_lt_one
  have hmL := hL minusOne hm
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    by_contra! hi
    let t := (u-L minusOne+1)/(-w i)
    have ht : 0 < t := div_pos (by linarith) (by linarith)
    let x := minusOne-t • e i
    have hx : x ∈ N := by
      intro j
      change -1-t*e i j<0
      by_cases hij : j=i
      · subst j
        have he : e i i = 1 := by simp [e]
        rw [he, mul_one]
        linarith
      · have he : e i j = 0 := by simp [e, Pi.single_apply, hij, Ne.symm hij]
        rw [he, mul_zero, sub_zero]
        norm_num
    have hxl := hL x hx
    have hcalc : t*(-w i)=u-L minusOne+1 := by
      dsimp [t]
      exact div_mul_cancel₀ _ (ne_of_gt (by linarith))
    change L (minusOne-t • e i) < u at hxl
    rw [map_sub,map_smul,smul_eq_mul] at hxl
    change L minusOne-t*w i < u at hxl
    nlinarith only [hcalc,hxl]
  have hrepr : ∀ v : ι → ℝ, L v = ∑ i, w i*v i := by
    intro v
    have heq : (∑ i, v i • e i)=v := by
      funext j
      simp [e, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, eq_comm]
    calc
      L v = L (∑ i, v i • e i) := by rw [heq]
      _ = ∑ i, w i*v i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul]
        exact mul_comm _ _
  have hpos : 0 < ∑ i, w i := by
    have hsum := hrepr minusOne
    simp [minusOne] at hsum
    linarith
  refine ⟨fun i => w i/(∑ j, w j), fun i => div_nonneg (hw i) hpos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self (ne_of_gt hpos)]
  · intro v hv
    have h := hrepr v
    rw [hz v hv] at h
    calc
      _ = (∑ i, w i*v i)/(∑ j, w j) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [← h, zero_div]

end
end Goldberg
#print axioms Goldberg.stationary_dual_weights
