import Goldberg.R47Accumulation
import Goldberg.R47RoundTrace

namespace Goldberg
noncomputable section

/-- Scalar bridge from the actual radial-slit inequality, for any
2 <= q <= 7. The geometric slit theorem remains a separate input. -/
theorem r48_trace14_slit (r M : ℝ) (q : ℕ)
    (hr0 : 0 < r) (hr : r ≤ 51/2000)
    (hq0 : 2 ≤ q) (hq7 : q ≤ 7)
    (hlo : Real.log (1/r)+(2/(q:ℝ))*Real.log (1+Real.sqrt (1-r^(2*q))) ≤ M)
    (hhi : M ≤ Real.pi^2/Real.log (7+Real.sqrt 48)) : False := by
  have hr1 : r ≤ 1 := by linarith
  have hpow : r^(2*q) ≤ r^2 := by
    have he : 2*q=2+(2*q-2) := by omega
    have hp : r^(2*q-2) ≤ 1 := by
      simpa using pow_le_pow_left₀ hr0.le hr1 (2*q-2)
    calc
      r^(2*q) = r^2*r^(2*q-2) := by rw [← pow_add,← he]
      _ ≤ r^2*1 := mul_le_mul_of_nonneg_left hp (sq_nonneg r)
      _ = r^2 := mul_one _
  have hr2 := pow_le_pow_left₀ hr0.le hr 2
  have hs : (99/100:ℝ) ≤ Real.sqrt (1-r^(2*q)) := by
    have hh : (99/100:ℝ)^2 ≤ 1-r^(2*q) := by
      linarith only [hpow,hr2]
    calc
      _ = Real.sqrt ((99/100:ℝ)^2) := by
        rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤99/100)]
      _ ≤ _ := Real.sqrt_le_sqrt hh
  have hlog : Real.log (199/100:ℝ) ≤ Real.log (1+Real.sqrt (1-r^(2*q))) :=
    Real.log_le_log (by norm_num) (by linarith only [hs])
  have hrad : Real.log (2000/51:ℝ) ≤ Real.log (1/r) := by
    apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ hr0).2
    linarith only [hr]
  have hqpos : (0:ℝ)<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hq7R : (q:ℝ)≤7 := by exact_mod_cast hq7
  have hcoef : (2/7:ℝ)≤2/(q:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hqpos hq7R
  have hlog0 : 0≤Real.log (199/100:ℝ) := by linarith only [r29_log_slit]
  have hcoef0 : 0≤2/(q:ℝ) := by positivity
  have h := add_le_add hrad (mul_le_mul hcoef hlog hlog0 hcoef0)
  exact r29_trace14_scalar M (h.trans hlo) hhi

namespace ShortG1
open scoped BigOperators

/-- Exact error budget for the short certificate's omitted l1 mass
and omitted positive modes. The l1 bounds are analytic obligations. -/
theorem r48_tail_budget :
    (159688/1000000:ℝ)*(473/1000)+30*7*(159688/1000000:ℝ)^7 < 77/1000 := by
  norm_num

/-- The derivative weights decrease for all positive indices. -/
theorem r48_weight_step (j : ℕ) (hj : 0<j) :
    ((j+1:ℕ):ℝ)*(159688/1000000:ℝ)^(j+1)
      ≤ (j:ℝ)*(159688/1000000:ℝ)^j := by
  have hjR : (1:ℝ)≤(j:ℝ) := by exact_mod_cast hj
  have h : ((j+1:ℕ):ℝ)*(159688/1000000:ℝ)≤(j:ℝ) := by
    push_cast
    linarith only [hjR]
  rw [pow_succ]
  calc
    _ = (((j+1:ℕ):ℝ)*(159688/1000000:ℝ))*(159688/1000000:ℝ)^j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

private theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ,Finset.sum_range_succ,ih]

def baseMajor (A : ℕ → ℂ) (e : ℝ) : ℝ :=
  e+∑ j ∈ Finset.range 4, ‖A (j+1)‖*((j+1:ℕ):ℝ)*(159688/1000000:ℝ)^(j+1)

/-- The base term of the actual integer checker is sound once the
four input coefficient bounds and total analytic error are supplied. -/
theorem r48_base_sound (a : List ℕ) (A : ℕ → ℂ) (e : ℝ)
    (he : e*(S:ℝ)≤77000000)
    (hA : ∀ j ∈ Finset.range 4, ‖A (j+1)‖*(S:ℝ)≤(a.getD (j+5) 0:ℝ)) :
    baseMajor A e*(S:ℝ)≤(base a:ℝ) := by
  have hterm (j : ℕ) (hj : j∈Finset.range 4) :
      ‖A (j+1)‖*((j+1:ℕ):ℝ)*(159688/1000000:ℝ)^(j+1)*(S:ℝ)≤
        (ceilDiv (a.getD (j+5) 0*jweight.getD j 0) S:ℝ) := by
    have hW := weight_exact ⟨j,by have := Finset.mem_range.mp hj; omega⟩
    have h := r46_scaled_mul (‖A (j+1)‖)
      (((j+1:ℕ):ℝ)*(159688/1000000:ℝ)^(j+1))
      (a.getD (j+5) 0) (jweight.getD j 0)
      (norm_nonneg _) (by positivity) (hA j hj) hW
    simpa only [mul_assoc] using h
  unfold baseMajor base
  rw [list_sum_range,Nat.cast_add,add_mul,Finset.sum_mul]
  push_cast
  simpa only [Nat.cast_add,Nat.cast_one] using add_le_add he (Finset.sum_le_sum hterm)

def compCoeff (U : ℤ → ℂ) (D : ℕ → ℕ → ℂ) (k j : ℕ) : ℂ :=
  let v := CertificateSoundness.exactCoeff shortSupport U k
  (if k=1 then 2*v (j:ℤ) else 0)+
    ∑ n∈Finset.range 9,D k n*v ((j:ℤ)-((n:ℤ)-4))

def finiteMajor (U : ℤ → ℂ) (D : ℕ → ℕ → ℂ) (A : ℕ → ℂ) (e : ℝ) : ℝ :=
  baseMajor A e+∑ k ∈ Finset.range 8,
    ∑ j ∈ Finset.range 6, ‖compCoeff U D (k+1) (j+1)‖*
      ((j+1:ℕ):ℝ)*(159688/1000000:ℝ)^(j+1)

/-- Compose the finite recurrence, weighted coefficients, base and
actual upper fold. No analytic input enclosures are asserted here. -/
theorem r48_finite_majorization (u a : List ℕ) (U : ℤ → ℂ)
    (D : ℕ → ℕ → ℂ) (A : ℕ → ℂ) (e : ℝ)
    (hU : ∀ i, ‖U i‖*(S:ℝ)≤(getU u i:ℝ))
    (hD : ∀ k∈Finset.range 8, ∀ n∈Finset.range 9,
      ‖D (k+1) n‖*(S:ℝ)≤((a.getD n 0*((n:ℤ)-4).natAbs^(k+1):ℕ):ℝ))
    (hA : ∀ j∈Finset.range 4, ‖A (j+1)‖*(S:ℝ)≤(a.getD (j+5) 0:ℝ))
    (he : e*(S:ℝ)≤77000000) :
    finiteMajor U D A e*(S:ℝ)≤(upper u a:ℝ) := by
  have hC : ∀ k∈Finset.range 8, ∀ j∈Finset.range 6,
      ‖compCoeff U D (k+1) (j+1)‖*(S:ℝ)≤
        (coeff a (iter u (k+1)) (k+1) (j+1):ℝ) := by
    intro k hk j hj
    have hk' : k+1≤8 := by have := Finset.mem_range.mp hk; omega
    unfold compCoeff
    exact r46_coeff_sound a (iter u (k+1)) (k+1) (j+1) (D (k+1))
      (CertificateSoundness.exactCoeff shortSupport U (k+1)) (hD k hk)
      (iter_sound u U hU (k+1) hk')
  exact upper_sound u a (baseMajor A e) (compCoeff U D)
    (r48_base_sound a A e he hA) hC

/-- Single finite certificate interface. The actual analytic quantity
must still be bounded by finiteMajor, with true interval enclosures. -/
theorem r48_four_box_of_finite (i : Fin 4) (x e : ℝ)
    (U : ℤ → ℂ) (D : ℕ → ℕ → ℂ) (A : ℕ → ℂ)
    (hU : ∀ j, ‖U j‖*(S:ℝ)≤(getU (boxU.getD i.val []) j:ℝ))
    (hD : ∀ k∈Finset.range 8, ∀ n∈Finset.range 9,
      ‖D (k+1) n‖*(S:ℝ)≤(((boxA.getD i.val []).getD n 0*((n:ℤ)-4).natAbs^(k+1):ℕ):ℝ))
    (hA : ∀ j∈Finset.range 4, ‖A (j+1)‖*(S:ℝ)≤((boxA.getD i.val []).getD (j+5) 0:ℝ))
    (he : e*(S:ℝ)≤77000000)
    (hx : x≤finiteMajor U D A e) : x < (4/5:ℝ) := by
  apply short_gap_of_majorization x i
  have hs : (0:ℝ)<(S:ℝ) := by norm_num [S]
  have h := r48_finite_majorization (boxU.getD i.val []) (boxA.getD i.val [])
    U D A e hU hD hA he
  have hh := (le_div_iff₀ hs).2 ((mul_le_mul_of_nonneg_right hx hs.le).trans h)
  have hS : (S:ℝ)=10^9 := by norm_num [S]
  rw [hS] at hh
  exact hh

end ShortG1
end
end Goldberg

#print axioms Goldberg.r48_trace14_slit
#print axioms Goldberg.ShortG1.r48_tail_budget
#print axioms Goldberg.ShortG1.r48_weight_step
#print axioms Goldberg.ShortG1.r48_base_sound
#print axioms Goldberg.ShortG1.r48_finite_majorization
#print axioms Goldberg.ShortG1.r48_four_box_of_finite
