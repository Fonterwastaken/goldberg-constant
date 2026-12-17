import Goldberg.R27CertificateSoundness

namespace Goldberg.CertificateSoundness
noncomputable section
open scoped BigOperators

/-- Outward-rounded product at an arbitrary positive integer scale,
in particular 10^12 for the signed G8 certificate. -/
theorem r104_scaled_mul (scale X Y : ℕ) (x y : ℝ)
    (hs : 0<scale) (hx : 0≤x) (hy : 0≤y)
    (hX : x*(scale:ℝ)≤(X:ℝ)) (hY : y*(scale:ℝ)≤(Y:ℝ)) :
    x*y*(scale:ℝ)≤(ShortG1.ceilDiv (X*Y) scale:ℝ) := by
  have hsR : (0:ℝ)<scale := by exact_mod_cast hs
  have h := mul_le_mul hX hY (mul_nonneg hy hsR.le) (by positivity)
  have hc : X*Y≤scale*ShortG1.ceilDiv (X*Y) scale :=
    ShortG1.ceilDiv_sound _ _ hs
  have hc' : (X:ℝ)*(Y:ℝ)≤
      (scale:ℝ)*(ShortG1.ceilDiv (X*Y) scale:ℝ) := by exact_mod_cast hc
  apply (le_of_mul_le_mul_left · hsR)
  calc
    (scale:ℝ)*(x*y*(scale:ℝ))=(x*(scale:ℝ))*(y*(scale:ℝ)) := by ring
    _ ≤ (X:ℝ)*(Y:ℝ) := h
    _ ≤ _ := hc'

/-- The sum of outward rounded products majorizes the exact complex
sum. In G8 the first factor is the SIGNED coefficient difference,
not the difference of two upper bounds on absolute values. -/
theorem r104_scaled_sum {ι : Type*} (T : Finset ι)
    (a b : ι → ℂ) (A B : ι → ℕ) (scale : ℕ) (hs : 0<scale)
    (ha : ∀ i∈T,‖a i‖*(scale:ℝ)≤(A i:ℝ))
    (hb : ∀ i∈T,‖b i‖*(scale:ℝ)≤(B i:ℝ)) :
    ‖∑ i∈T,a i*b i‖*(scale:ℝ)≤
      ((∑ i∈T,ShortG1.ceilDiv (A i*B i) scale:ℕ):ℝ) := by
  calc
    _ ≤ (∑ i∈T,‖a i*b i‖)*(scale:ℝ) :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ = ∑ i∈T,‖a i*b i‖*(scale:ℝ) := by rw [Finset.sum_mul]
    _ ≤ _ := by
      push_cast
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      exact r104_scaled_mul scale (A i) (B i) _ _ hs
        (norm_nonneg _) (norm_nonneg _) (ha i hi) (hb i hi)

/-- Apply the exact, already established convolution soundness
to each retained signed or positive Taylor projection term.
No new independent bound on its Taylor coefficients is required. -/
theorem r104_taylor_scaled_sum {ι : Type*} (T : Finset ι)
    (s : Finset ℤ) (U : ℤ → ℂ) (Ub : ℤ → ℕ)
    (scale k : ℕ) (f : ι → ℂ) (F : ι → ℕ) (j : ι → ℤ)
    (hs : 0<scale)
    (hU : ∀ i,‖U i‖*(scale:ℝ)≤(Ub i:ℝ))
    (hF : ∀ i∈T,‖f i‖*(scale:ℝ)≤(F i:ℝ)) :
    ‖∑ i∈T,f i*exactCoeff s U k (j i)‖*(scale:ℝ)≤
      ((∑ i∈T,ShortG1.ceilDiv
        (F i*intCoeff s Ub scale k (j i)) scale:ℕ):ℝ) := by
  exact r104_scaled_sum T f (fun i => exactCoeff s U k (j i)) F
    (fun i => intCoeff s Ub scale k (j i)) scale hs hF
    (fun i _ => all_degrees s U Ub scale hs hU k (j i))

end
end Goldberg.CertificateSoundness

#print axioms Goldberg.CertificateSoundness.r104_scaled_mul
#print axioms Goldberg.CertificateSoundness.r104_scaled_sum
#print axioms Goldberg.CertificateSoundness.r104_taylor_scaled_sum
