import R85ActualComposition
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace NoWanderingDomains
open Complex Set
open scoped BigOperators
noncomputable section

/-- The weaker factor two is sufficient, and follows from the
existing Mathlib inequality for the exponential near zero. -/
theorem r94_exp_difference (x y : ℂ) (h : ‖x-y‖≤1) :
    ‖Complex.exp x-Complex.exp y‖≤
      2*‖x-y‖*Real.exp ‖y‖ := by
  have he : Complex.exp x-Complex.exp y=
      (Complex.exp (x-y)-1)*Complex.exp y := by
    rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel]
  rw [he,norm_mul]
  exact mul_le_mul (Complex.norm_exp_sub_one_le h)
    (Complex.norm_exp_le_exp_norm y) (norm_nonneg _) (by positivity)

def r94_taylor8 (z : ℂ) : ℂ :=
  ∑ k∈Finset.range 9,z^k/(k.factorial:ℂ)

/-- Direct use of Mathlib's general Taylor error, not a bespoke
geometric-factorial remainder. -/
theorem r94_taylor8_error (z : ℂ) (hz : ‖z‖≤5) :
    ‖Complex.exp z-r94_taylor8 z‖≤
      2*‖z‖^9/(Nat.factorial 9:ℝ) := by
  have h := Complex.exp_bound' (x := z) (n := 9)
    (by norm_num; linarith : ‖z‖/((Nat.succ 9:ℕ):ℝ)≤1/2)
  unfold r94_taylor8
  convert h using 1 <;> ring

/-- Tail of the ACTUAL convergent sum, after removing the retained
finite modes. The tail weight is a nonnegative summable majorant. -/
theorem r94_actual_tail {ι : Type*} (T : Finset ι)
    (f : ι → ℂ) (W : ι → ℝ) (S : ℂ) (E : ℝ)
    (hf : HasSum f S)
    (hW : Summable (fun n : {n // n∉T} => W n))
    (hdom : ∀ n∉T,‖f n‖≤W n)
    (hbudget : (∑' n : {n // n∉T},W n)≤E) :
    ‖S-∑ n∈T,f n‖≤E := by
  classical
  have hsum : HasSum (fun n : {n // n∉T} => f n)
      (S-∑ n∈T,f n) := (T.hasSum_iff_compl).1 hf
  have hnorm : Summable (fun n : {n // n∉T} => ‖f n‖) :=
    hW.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hdom n n.property)
  rw [← hsum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum (fun n => hdom n n.property) hW).trans hbudget)

/-- The retained modes with the exact source truncation can be
approximated uniformly using only standard exponential estimates.
This inequality is pointwise in the genuine boundary value, and
does not suppose that a Fourier coefficient of the error is small. -/
theorem r94_actual_approximation
    (T : Finset ℤ) (B : ℤ → ℂ) (W : ℤ → ℝ)
    (C S u v : ℂ)
    (hT : ∀ n∈T,n.natAbs≤4)
    (hu : ‖u‖≤76/100) (hv : ‖v‖≤76/100)
    (huv : ‖u-v‖≤3/1000)
    (hseries : HasSum (fun n : ℤ => B n*Complex.exp ((n:ℂ)*u)) S)
    (hW : ∀ n,‖B n‖*Real.exp ((n.natAbs:ℝ)*(76/100))≤W n)
    (hWtail : Summable (fun n : {n // n∉T} => W n))
    (htail : (∑' n : {n // n∉T},W n)≤443/1000)
    (hweighted : (∑ n∈T,(n.natAbs:ℝ)*W n)≤233/10)
    (hTaylor : (∑ n∈T,‖B n‖*(2*((n.natAbs:ℝ)*(76/100))^9/
        (Nat.factorial 9:ℝ)))≤36/10000) :
    ‖(C+2*u+S)-(C+2*v+∑ n∈T,B n*r94_taylor8 ((n:ℂ)*v))‖
      ≤593/1000 := by
  classical
  have hnormInt (n : ℤ) : ‖(n:ℂ)‖=(n.natAbs:ℝ) := by
    cases n with
    | ofNat n => simp
    | negSucc n => simp [Int.cast_negSucc]
  have hmul (n : ℤ) (x : ℂ) (hx : ‖x‖≤76/100) :
      ‖(n:ℂ)*x‖≤(n.natAbs:ℝ)*(76/100) := by
    rw [norm_mul,hnormInt]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hdom (n : ℤ) : ‖B n*Complex.exp ((n:ℂ)*u)‖≤W n := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left
      ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hmul n u hu)))
      (norm_nonneg _)).trans (hW n)
  have htail' := r94_actual_tail T _ W S (443/1000) hseries hWtail
    (fun n _ => hdom n) htail
  have hfinite (n : ℤ) (hn : n∈T) :
      ‖B n*(Complex.exp ((n:ℂ)*u)-r94_taylor8 ((n:ℂ)*v))‖≤
        (6/1000)*(n.natAbs:ℝ)*W n+
        ‖B n‖*(2*((n.natAbs:ℝ)*(76/100))^9/(Nat.factorial 9:ℝ)) := by
    have hn' : (n.natAbs:ℝ)≤4 := by exact_mod_cast hT n hn
    have hdiff : ‖(n:ℂ)*u-(n:ℂ)*v‖≤(n.natAbs:ℝ)*(3/1000) := by
      rw [← mul_sub,norm_mul,hnormInt]
      exact mul_le_mul_of_nonneg_left huv (by positivity)
    have hsmall : ‖(n:ℂ)*u-(n:ℂ)*v‖≤1 := by linarith only [hdiff,hn']
    have hv' := hmul n v hv
    have h5 : ‖(n:ℂ)*v‖≤5 := by linarith only [hv',hn']
    have hL : ‖Complex.exp ((n:ℂ)*u)-Complex.exp ((n:ℂ)*v)‖≤
        2*((n.natAbs:ℝ)*(3/1000))*Real.exp ((n.natAbs:ℝ)*(76/100)) := by
      exact (r94_exp_difference _ _ hsmall).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hdiff (by norm_num))
          (Real.exp_le_exp.mpr hv') (by positivity) (by positivity))
    have hK : ‖Complex.exp ((n:ℂ)*v)-r94_taylor8 ((n:ℂ)*v)‖≤
        2*((n.natAbs:ℝ)*(76/100))^9/(Nat.factorial 9:ℝ) := by
      apply (r94_taylor8_error _ h5).trans
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv' 9) (by norm_num))
        (by positivity)
    have he : Complex.exp ((n:ℂ)*u)-r94_taylor8 ((n:ℂ)*v)=
        (Complex.exp ((n:ℂ)*u)-Complex.exp ((n:ℂ)*v))+
        (Complex.exp ((n:ℂ)*v)-r94_taylor8 ((n:ℂ)*v)) := by ring
    rw [he,mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      have h := mul_le_mul_of_nonneg_left hL (norm_nonneg (B n))
      have h' := mul_le_mul_of_nonneg_left (hW n)
        (show 0≤(6/1000:ℝ)*(n.natAbs:ℝ) by positivity)
      exact h.trans (by convert h' using 1 <;> ring)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hK (norm_nonneg _)
  have hsum : ‖∑ n∈T,B n*(Complex.exp ((n:ℂ)*u)-r94_taylor8 ((n:ℂ)*v))‖≤
      (6/1000)*(233/10)+36/10000 := by
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_sum hfinite
    rw [Finset.sum_add_distrib] at h
    have he : (∑ n∈T,(6/1000:ℝ)*(n.natAbs:ℝ)*W n)=
        (6/1000:ℝ)*(∑ n∈T,(n.natAbs:ℝ)*W n) := by
      simp_rw [mul_assoc]
      rw [Finset.mul_sum]
    rw [he] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hweighted (by norm_num)) hTaylor)
  have he : (C+2*u+S)-(C+2*v+∑ n∈T,B n*r94_taylor8 ((n:ℂ)*v)) =
      (2:ℂ)*(u-v)+(S-∑ n∈T,B n*Complex.exp ((n:ℂ)*u))+
        ∑ n∈T,B n*(Complex.exp ((n:ℂ)*u)-r94_taylor8 ((n:ℂ)*v)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  rw [he]
  have hfirst : ‖(2:ℂ)*(u-v)‖≤6/1000 := by
    rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
    linarith
  have htri := norm_add_le
    ((2:ℂ)*(u-v)+(S-∑ n∈T,B n*Complex.exp ((n:ℂ)*u)))
    (∑ n∈T,B n*(Complex.exp ((n:ℂ)*u)-r94_taylor8 ((n:ℂ)*v)))
  have htri' := norm_add_le ((2:ℂ)*(u-v))
    (S-∑ n∈T,B n*Complex.exp ((n:ℂ)*u))
  linarith only [htri,htri',hfirst,htail',hsum]

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r94_exp_difference
#print axioms NoWanderingDomains.r94_taylor8_error
#print axioms NoWanderingDomains.r94_actual_tail
#print axioms NoWanderingDomains.r94_actual_approximation
