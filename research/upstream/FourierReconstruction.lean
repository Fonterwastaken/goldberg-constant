import RealFourierHeight
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace NoWanderingDomains
open Complex Set MeasureTheory AddCircle
open scoped ComplexConjugate
noncomputable section

local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

/-- Connect the exact integrals used throughout R55 with the
Mathlib Fourier coefficients of the corresponding continuous
function on the circle. -/
theorem r63_circle_coeff (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeff (T := (1:ℝ)) (AddCircle.liftIco 1 0 f) n =
      r55_coeff f n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [one_div,inv_one,one_smul,zero_add]
  unfold r55_coeff
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro x hx
  change fourier (-n) (x : AddCircle (1:ℝ)) • AddCircle.liftIco 1 0 f (x : AddCircle (1:ℝ)) = f x*r55_phase n x
  rw [AddCircle.liftIco_zero_coe_apply (Ioo_subset_Ico_self hx),
    fourier_coe_apply]
  simp only [div_one,Int.cast_neg,smul_eq_mul,r55_phase]
  rw [mul_comm (Complex.exp _) (f x)]
  congr 1 <;> norm_num <;> ring

/-- Geometric decay on the two signed tails implies actual
absolute summability on the integer lattice, including its
single zero mode. -/
theorem r63_geometric_coeff (A : ℤ → ℂ) (M q : ℝ)
    (hM : 0≤M) (hq0 : 0≤q) (hq1 : q<1)
    (hb : ∀ n : ℤ, n≠0 → ‖A n‖≤M*q^n.natAbs) :
    Summable (fun n : ℤ => ‖A n‖) := by
  have hg : Summable (fun n : ℕ => M*q^(n+1)) :=
    (summable_nat_add_iff 1).2 ((summable_geometric_of_lt_one hq0 hq1).mul_left M)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · apply (summable_nat_add_iff 1).1
    apply hg.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    have h := hb ((n+1:ℕ):ℤ) (by exact_mod_cast Nat.succ_ne_zero n)
    rw [show (((n+1:ℕ):ℤ)).natAbs=n+1 from rfl] at h
    simpa using h
  · apply (summable_nat_add_iff 1).1
    apply hg.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    have h := hb (-((n+1:ℕ):ℤ)) (by omega)
    rw [Int.natAbs_neg,show (((n+1:ℕ):ℤ)).natAbs=n+1 from rfl] at h
    simpa using h

/-- Pointwise reconstruction of the actual function from its
own integrals, not a series representation assumed as input.
Endpoint equality is all the periodicity needed on one period. -/
theorem r63_reconstruct (f : ℝ → ℂ) (hf : ContinuousOn f (Icc 0 1))
    (hper : f 0=f 1)
    (hs : Summable (fun n : ℤ => ‖r55_coeff f n‖))
    (x : ℝ) (hx : x∈Ico (0:ℝ) 1) :
    HasSum (fun n : ℤ => r55_coeff f n*r55_phase (-n) x) (f x) := by
  let F : C(AddCircle (1:ℝ),ℂ) :=
    ⟨AddCircle.liftIco 1 0 f,AddCircle.liftIco_zero_continuous hper hf⟩
  have he (n : ℤ) : fourierCoeff F n=r55_coeff f n :=
    r63_circle_coeff f n
  have hsum : Summable (fourierCoeff F) := by
    apply Summable.of_norm
    simpa only [he] using hs
  have h := has_pointwise_sum_fourier_series_of_summable hsum
    (x : AddCircle (1:ℝ))
  have hFx : F (x : AddCircle (1:ℝ))=f x :=
    AddCircle.liftIco_zero_coe_apply hx
  rw [hFx] at h
  have hp (n : ℤ) : fourier n (x : AddCircle (1:ℝ))=r55_phase (-n) x := by
    rw [fourier_coe_apply]
    unfold r55_phase
    congr 1
    push_cast
    ring
  simpa only [he,hp,smul_eq_mul] using h

/-- Reconstruction also gives a genuine uniform bound from the
summable norms, for application to source perturbations. -/
theorem r63_reconstruct_bound (f : ℝ → ℂ) (hf : ContinuousOn f (Icc 0 1))
    (hper : f 0=f 1)
    (hs : Summable (fun n : ℤ => ‖r55_coeff f n‖))
    (x : ℝ) (hx : x∈Ico (0:ℝ) 1) :
    ‖f x‖≤∑' n : ℤ, ‖r55_coeff f n‖ := by
  have hh := r63_reconstruct f hf hper hs x hx
  have hn : (fun n : ℤ => ‖r55_coeff f n*r55_phase (-n) x‖) =
      fun n : ℤ => ‖r55_coeff f n‖ := by
    funext n
    rw [norm_mul,r55_phase_norm,mul_one]
  rw [← hh.tsum_eq]
  have hsn : Summable (fun n : ℤ => ‖r55_coeff f n*r55_phase (-n) x‖) := by
    rwa [hn]
  simpa only [hn] using norm_tsum_le_tsum_norm hsn

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r63_circle_coeff
#print axioms NoWanderingDomains.r63_geometric_coeff
#print axioms NoWanderingDomains.r63_reconstruct
#print axioms NoWanderingDomains.r63_reconstruct_bound
