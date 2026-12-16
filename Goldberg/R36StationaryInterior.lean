import Goldberg.R36StationaryKernel

namespace Goldberg
noncomputable section
open scoped BigOperators

/-- The nonnegative weights of the realized variations force the
critical coordinate into the open enclosing disk. In particular,
this norm bound is derived, not included as an assumed part of
the normalized stationary data. -/
theorem r36_stationary_inside {ι : Type*} [Fintype ι]
    (x : ι → ℂ) (l : ι → ℝ) (s t : ℂ)
    (hx : ∀ i, ‖x i‖=1) (hl : ∀ i, 0≤l i)
    (hsum : ∑ i, l i=1)
    (hm : ∑ i, (l i:ℂ)*x i=0)
    (hsmall : ‖s*t‖<1)
    (h1 : ∀ i, 1-t*x i≠0)
    (h2 : ∀ i, 1-s*t*x i≠0)
    (hQ : ∑ i, (l i:ℂ)*x i^2*(1/(1-t*x i)-s^2/(1-s*t*x i))=0) :
    ‖t‖<1 := by
  classical
  by_contra! ht
  have he := stationary_moment_identity x (fun i => (l i:ℂ)) t s h1 h2 hm
  rw [hQ,mul_zero,sub_eq_zero] at he
  have hre := congrArg Complex.re he
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hre
  have hleft : (∑ i, l i*((1+t*x i)/(1-t*x i)).re)≤0 := by
    apply Finset.sum_nonpos
    intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (hl i)
    rw [r36_cayley_kernel_re,norm_mul,hx i,mul_one]
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith
    · exact Complex.normSq_nonneg _
  have hterm (i : ι) : 0<((1+s*t*x i)/(1-s*t*x i)).re := by
    rw [r36_cayley_kernel_re,norm_mul,hx i,mul_one]
    apply div_pos
    · nlinarith [norm_nonneg (s*t)]
    · exact Complex.normSq_pos.mpr (h2 i)
  have hpos : ∃ i, 0<l i := by
    by_contra! hn
    have hh : (∑ i,l i)≤0 := Finset.sum_nonpos (fun i _ => hn i)
    linarith
  obtain ⟨i,hi⟩ := hpos
  have hr : 0<(∑ j, l j*((1+s*t*x j)/(1-s*t*x j)).re) := by
    calc
      0 < l i*((1+s*t*x i)/(1-s*t*x i)).re := mul_pos hi (hterm i)
      _ ≤ _ := Finset.single_le_sum (fun j _ => mul_nonneg (hl j) (hterm j).le)
        (Finset.mem_univ i)
  linarith only [hre,hleft,hr]

/-- At every non-pole point of the closed disk the real part of the
Cauchy kernel is at least one half. -/
theorem r36_reciprocal_half (z : ℂ) (hz : ‖z‖≤1) (hne : 1-z≠0) :
    (1/2:ℝ)≤(1/(1-z)).re := by
  have h := r36_cayley_kernel_re z
  have hp : 0≤((1+z)/(1-z)).re := by
    rw [h]
    apply div_nonneg
    · nlinarith [norm_nonneg z]
    · exact Complex.normSq_nonneg _
  have he : (1+z)/(1-z)=2*(1/(1-z))-1 := by
    field_simp [hne]
    <;> ring
  rw [he] at hp
  have h2re : (2:ℂ).re = 2 := by norm_num
  have h2im : (2:ℂ).im = 0 := by norm_num
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,h2re,h2im,zero_mul,sub_zero] at hp
  linarith

end
end Goldberg
#print axioms Goldberg.r36_stationary_inside
#print axioms Goldberg.r36_reciprocal_half
