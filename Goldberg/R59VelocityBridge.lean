import Goldberg.R23Weights
import Goldberg.R36StationaryInterior
import Goldberg.R53StationaryAssembly

namespace Goldberg
noncomputable section
open scoped BigOperators

private theorem r59_sum_zero {ι : Type*} [Fintype ι] (l : ι → ℝ)
    (p : ι → ℂ) (hr : (∑ i, l i*(p i).re)=0)
    (hi : (∑ i, l i*(-(p i).im))=0) :
    (∑ i, (l i:ℂ)*p i)=0 := by
  apply Complex.ext
  · change Complex.reAddGroupHom (∑ i, (l i:ℂ)*p i)=0
    rw [map_sum]
    simpa only [Complex.coe_reAddGroupHom,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] using hr
  · change Complex.imAddGroupHom (∑ i, (l i:ℂ)*p i)=0
    rw [map_sum]
    simp only [mul_neg,Finset.sum_neg_distrib,neg_eq_zero] at hi
    simpa only [Complex.coe_imAddGroupHom,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero] using hi

/-- Separate the actual four-real-parameter velocity image, rather
than assuming independent dual weights for the two complex equations.
Analytic realization of the velocity family is a distinct hypothesis. -/
theorem r59_dual_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι → ℂ)
    (hno : ∀ a b : ℂ, ¬ ∀ i, (a*p i+b*q i).re<0) :
    ∃ l : ι → ℝ, (∀ i, 0≤l i) ∧ (∑ i,l i)=1 ∧
      (∑ i,(l i:ℂ)*p i)=0 ∧ (∑ i,(l i:ℂ)*q i)=0 := by
  classical
  let V : Submodule ℝ (ι → ℝ) :=
    { carrier := {v | ∃ a b : ℂ, v=fun i => (a*p i+b*q i).re}
      zero_mem' := by
        refine ⟨0,0,?_⟩
        funext i
        simp
      add_mem' := by
        rintro v w ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
        refine ⟨a+c,b+d,?_⟩
        funext i
        simp [Pi.add_apply,add_mul,Complex.add_re] <;> ring
      smul_mem' := by
        rintro k v ⟨a,b,rfl⟩
        refine ⟨(k:ℂ)*a,(k:ℂ)*b,?_⟩
        funext i
        simp only [Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.mul_re,
          Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring }
  obtain ⟨l,hl,hs,hV⟩ := stationary_dual_weights V (by
    rintro v ⟨a,b,rfl⟩
    exact hno a b)
  have he (a b : ℂ) : (∑ i,l i*(a*p i+b*q i).re)=0 :=
    hV _ ⟨a,b,rfl⟩
  refine ⟨l,hl,hs,?_,?_⟩
  · apply r59_sum_zero l p
    · simpa using he 1 0
    · simpa [Complex.mul_re] using he Complex.I 0
  · apply r59_sum_zero l q
    · simpa using he 0 1
    · simpa [Complex.mul_re] using he 0 Complex.I

/-- Normalization of the unscaled variation kernel. There is no
division by the critical coordinate t, so t=0 is included. -/
theorem r59_kernel_rescale (r : ℝ) (u t : ℂ)
    (hr : r≠0) (hu : star u*u=1) (hut : u-t≠0)
    (hden : 1-t*star u≠0) :
    star ((r:ℂ)*u)/((r:ℂ)*u-(r:ℂ)*t) -
      (r:ℂ)^2*(star ((r:ℂ)*u))^2/(1-(r:ℂ)*t*star ((r:ℂ)*u)) =
      (star u)^2/(1-t*star u) -
      (r:ℂ)^4*(star u)^2/(1-(r:ℂ)^2*t*star u) := by
  have hstar : star ((r:ℂ)*u)=(r:ℂ)*star u := by
    simp [star_mul,Complex.star_def,mul_comm]
  have h1 : (r:ℂ)*u-(r:ℂ)*t≠0 := by
    rw [← mul_sub]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) hut
  have hratio : (r:ℂ)*star u/((r:ℂ)*u-(r:ℂ)*t)=
      (star u)^2/(1-t*star u) := by
    apply (div_eq_div_iff h1 hden).2
    linear_combination -(r:ℂ)*star u*hu
  rw [hstar,hratio]
  rw [show (r:ℂ)^2*((r:ℂ)*star u)^2=(r:ℂ)^4*(star u)^2 by ring,
    show (r:ℂ)*t*((r:ℂ)*star u)=(r:ℂ)^2*t*star u by ring]

/-- From a single no-descent velocity family to the exact normalized
barycenter and stationary kernel. Still conditional on realization
of the velocities by actual admissible holomorphic configurations. -/
theorem r59_normalized_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (t : ℂ) (r : ℝ)
    (hno : ∀ a b : ℂ, ¬ ∀ i,
      (a*star (u i)+b*((star (u i))^2/(1-t*star (u i)) -
      (r:ℂ)^4*(star (u i))^2/(1-(r:ℂ)^2*t*star (u i)))).re<0) :
    ∃ l : ι → ℝ, (∀ i, 0≤l i) ∧ (∑ i,l i)=1 ∧
      (∑ i,(l i:ℂ)*star (u i))=0 ∧
      (∑ i,(l i:ℂ)*((star (u i))^2/(1-t*star (u i)))) =
      (r:ℂ)^4*(∑ i,(l i:ℂ)*((star (u i))^2/(1-(r:ℂ)^2*t*star (u i)))) := by
  obtain ⟨l,hl,hs,hb,hQ⟩ := r59_dual_complex (fun i => star (u i))
    (fun i => (star (u i))^2/(1-t*star (u i)) -
      (r:ℂ)^4*(star (u i))^2/(1-(r:ℂ)^2*t*star (u i))) hno
  refine ⟨l,hl,hs,hb,?_⟩
  have he (i : ι) :
      (l i:ℂ)*((star (u i))^2/(1-t*star (u i)) -
      (r:ℂ)^4*(star (u i))^2/(1-(r:ℂ)^2*t*star (u i))) =
      (l i:ℂ)*((star (u i))^2/(1-t*star (u i))) -
      (r:ℂ)^4*((l i:ℂ)*((star (u i))^2/(1-(r:ℂ)^2*t*star (u i)))) := by
    ring
  simp_rw [he] at hQ
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hQ
  exact sub_eq_zero.mp hQ

end
end Goldberg

#print axioms Goldberg.r59_dual_complex
#print axioms Goldberg.r59_kernel_rescale
#print axioms Goldberg.r59_normalized_dual
