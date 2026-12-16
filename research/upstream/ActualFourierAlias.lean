import FourierReconstruction
import Goldberg.R36FourierAlias

namespace NoWanderingDomains
open Complex Set MeasureTheory Goldberg
open scoped BigOperators
noncomputable section

/-- At the actual equally spaced grid the two Fourier phases multiply
to the corresponding power of a primitive root of unity. -/
theorem r64_grid_phase (N j : ℕ) (k n : ℤ) :
    r55_phase (-k) ((j:ℝ)/N)*r55_phase n ((j:ℝ)/N) =
      ((Complex.exp (2*(Real.pi:ℂ)*Complex.I/(N:ℂ)))^(k-n))^j := by
  unfold r55_phase
  rw [← Complex.exp_nat_mul,← Complex.exp_int_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The root filter now applies to the actual sampled continuous
periodic function. No Laurent representation or alias formula is
supplied as a hypothesis: reconstruction uses its own integrals. -/
theorem r64_actual_dft (f : ℝ → ℂ) (hf : ContinuousOn f (Icc 0 1))
    (hper : f 0=f 1) (hs : Summable (fun n : ℤ => ‖r55_coeff f n‖))
    (N : ℕ) (hN : 0<N) (n : ℤ) :
    (∑ j∈Finset.range N, f ((j:ℝ)/N)*r55_phase n ((j:ℝ)/N)) =
      ∑' k : ℤ, if (N:ℤ) ∣ (k-n) then (N:ℂ)*r55_coeff f k else 0 := by
  let ω := Complex.exp (2*(Real.pi:ℂ)*Complex.I/(N:ℂ))
  have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N (ne_of_gt hN)
  have hsum (j : ℕ) (hj : j∈Finset.range N) :
      Summable (fun k : ℤ => r55_coeff f k*(ω^(k-n))^j) := by
    apply Summable.of_norm
    have he : (fun k : ℤ => ‖r55_coeff f k*(ω^(k-n))^j‖) =
        fun k : ℤ => ‖r55_coeff f k‖ := by
      funext k
      rw [← r64_grid_phase N j k n, norm_mul,norm_mul,
        r55_phase_norm,r55_phase_norm,mul_one,mul_one]
    rwa [he]
  have hgrid (j : ℕ) (hj : j∈Finset.range N) :
      f ((j:ℝ)/N)*r55_phase n ((j:ℝ)/N) =
        ∑' k : ℤ, r55_coeff f k*(ω^(k-n))^j := by
    have hNR : (0:ℝ)<(N:ℝ) := by exact_mod_cast hN
    have hjR : (j:ℝ)<(N:ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    have hx : (j:ℝ)/N ∈ Ico (0:ℝ) 1 :=
      ⟨div_nonneg (by positivity) hNR.le,(div_lt_one hNR).2 hjR⟩
    have h := (r63_reconstruct f hf hper hs _ hx).mul_right
      (r55_phase n ((j:ℝ)/N))
    rw [← h.tsum_eq]
    apply tsum_congr
    intro k
    rw [mul_assoc,r64_grid_phase]
  calc
    _ = ∑ j∈Finset.range N, ∑' k : ℤ, r55_coeff f k*(ω^(k-n))^j := by
      apply Finset.sum_congr rfl
      exact hgrid
    _ = _ := r36_dft_alias ω N n (r55_coeff f) hω hsum

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r64_grid_phase
#print axioms NoWanderingDomains.r64_actual_dft
