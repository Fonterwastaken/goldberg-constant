import FourierReconstruction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace NoWanderingDomains
open Complex Set MeasureTheory AddCircle
open scoped BigOperators
noncomputable section

local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

/-- Identify the actual interval coefficients with the library's
interval Fourier coefficients, without a periodic extension premise. -/
theorem r64_coeffOn (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn (show (0:ℝ)<1 by norm_num) f n = r55_coeff f n := by
  have h := fourierCoeff_liftIco_eq (T := (1:ℝ)) (a := 0) f n
  have he : fourierCoeff (T := (1:ℝ)) (AddCircle.liftIco 1 0 f) n =
      fourierCoeffOn (show (0:ℝ)<1 by norm_num) f n := by
    simpa only [zero_add] using h
  exact he.symm.trans (r63_circle_coeff f n)

/-- Parseval for the exact interval integrals already used in R55.
The proof consumes the library theorem, not an assumed coefficient
array, and requires only actual continuity and a bound on [0,1]. -/
theorem r64_actual_bessel (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ)
    (hC : 0≤C) (hb : ∀ x∈Icc (0:ℝ) 1, ‖f x‖≤C)
    (s : Finset ℤ) : (∑ j ∈ s, ‖r55_coeff f j‖^2)≤C^2 := by
  have hL2 : MemLp f 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
    apply MemLp.of_bound hf.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hb x (Ioc_subset_Icc_self hx)
  have hs := hasSum_sq_fourierCoeffOn (show (0:ℝ)<1 by norm_num) hL2
  simp only [r64_coeffOn,sub_zero,inv_one,one_smul] at hs
  have hsum : (∑ j ∈ s, ‖r55_coeff f j‖^2)≤
      ∑' j : ℤ, ‖r55_coeff f j‖^2 :=
    hs.summable.sum_le_tsum s (fun j _ => sq_nonneg _)
  rw [hs.tsum_eq] at hsum
  have hconst : Continuous (fun _ : ℝ => C^2) := continuous_const
  have hfI : IntervalIntegrable (fun x : ℝ => ‖f x‖^2) volume 0 1 :=
    (hf.norm.pow 2).intervalIntegrable 0 1
  have hcI : IntervalIntegrable (fun _ : ℝ => C^2) volume 0 1 :=
    hconst.intervalIntegrable 0 1
  have hi := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    hfI hcI
    (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2)
  have hi' : (∫ x in (0:ℝ)..1, ‖f x‖^2)≤C^2 := by simpa using hi
  exact hsum.trans hi'

/-- Weighted finite Bessel projection for the actual error function.
The set may include zero, negative modes, and positive modes with
derivative weights. This is the common R56/G8/G1 analytic bridge. -/
theorem r64_weighted_projection (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ)
    (hC : 0≤C) (hb : ∀ x∈Icc (0:ℝ) 1, ‖f x‖≤C)
    (s : Finset ℤ) (w : ℤ → ℝ) (hw : ∀ j∈s, 0≤w j)
    (B : ℝ) (hB : 0≤B) (hws : (∑ j∈s, w j^2)≤B^2) :
    (∑ j∈s, w j*‖r55_coeff f j‖)≤C*B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s w (fun j => ‖r55_coeff f j‖)
  have hbess := r64_actual_bessel f hf C hC hb s
  have hprod := mul_le_mul hws hbess
    (Finset.sum_nonneg fun j _ => sq_nonneg _) (sq_nonneg B)
  have hsq : (∑ j∈s, w j*‖r55_coeff f j‖)^2≤(C*B)^2 := by
    calc
      _≤(∑ j∈s, w j^2)*(∑ j∈s, ‖r55_coeff f j‖^2) := hcs
      _≤B^2*C^2 := hprod
      _=_ := by ring
  have hn : 0≤C*B := mul_nonneg hC hB
  have hp : 0≤∑ j∈s, w j*‖r55_coeff f j‖ :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (norm_nonneg _)
  nlinarith only [hsq,hn,hp]

/-- Infinite weighted projection: both summability and the numerical
bound follow from square summability of the weights. -/
theorem r64_weighted_tsum (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ)
    (hC : 0≤C) (hb : ∀ x∈Icc (0:ℝ) 1, ‖f x‖≤C)
    (w : ℤ → ℝ) (hw : ∀ j, 0≤w j)
    (B : ℝ) (hB : 0≤B)
    (hs : Summable (fun j => w j^2))
    (hws : (∑' j, w j^2)≤B^2) :
    Summable (fun j => w j*‖r55_coeff f j‖) ∧
      (∑' j, w j*‖r55_coeff f j‖)≤C*B := by
  have hn : 0≤(fun j => w j*‖r55_coeff f j‖) :=
    fun j => mul_nonneg (hw j) (norm_nonneg _)
  have hfinite (s : Finset ℤ) :
      (∑ j∈s,w j*‖r55_coeff f j‖)≤C*B :=
    r64_weighted_projection f hf C hC hb s w (fun j _ => hw j) B hB
      ((hs.sum_le_tsum s (fun j _ => sq_nonneg _)).trans hws)
  exact ⟨summable_of_sum_le hn hfinite,Real.tsum_le_of_sum_le hn hfinite⟩

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r64_coeffOn
#print axioms NoWanderingDomains.r64_actual_bessel
#print axioms NoWanderingDomains.r64_weighted_projection
#print axioms NoWanderingDomains.r64_weighted_tsum
