import Goldberg.R80SecondOrder
import SmoothStraightening

namespace Goldberg
open Complex NoWanderingDomains
open scoped ComplexConjugate
noncomputable section

/-- The residual coefficient after an actual change of coordinates.
It is defined by the coefficients of the two maps, not by dividing
by the derivative of the transformed surgery (which can vanish). -/
def r91_residual (α u v : ℂ) : ℂ :=
  (α/conj α)*(u-v)/(1-u*conj v)

theorem r91_residual_denominator (u v : ℂ)
    (huv : ‖u‖*‖v‖≤1/2) : 1/2≤‖1-u*conj v‖ := by
  have hh := norm_sub_le (1-u*conj v) (-(u*conj v))
  rw [sub_neg_eq_add,sub_add_cancel,norm_one,norm_neg,norm_mul,Complex.norm_conj] at hh
  linarith

/-- Exact chain cancellation also when x = 0. No local injectivity
of the perturbed holomorphic function is required. -/
theorem r91_residual_equation (α β x y u v : ℂ)
    (hα : α≠0) (hv : β=v*α)
    (hchain : x*β+y*conj α=u*(x*α+y*conj β))
    (huv : ‖u‖*‖v‖≤1/2) :
    y=r91_residual α u v*x := by
  have hc : conj α≠0 := by simpa using hα
  have hd : 1-u*conj v≠0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (r91_residual_denominator u v huv))
  have he : y*conj α*(1-u*conj v)=x*α*(u-v) := by
    rw [hv,map_mul] at hchain
    linear_combination hchain
  unfold r91_residual
  field_simp [hc,hd]
  linear_combination he

theorem r91_residual_bound (α u v : ℂ) (hα : α≠0)
    (huv : ‖u‖*‖v‖≤1/2) :
    ‖r91_residual α u v‖≤2*‖u-v‖ := by
  have ha : ‖α‖≠0 := norm_ne_zero_iff.mpr hα
  have hd := r91_residual_denominator u v huv
  have hp : 0<‖1-u*conj v‖ := by linarith
  rw [r91_residual,norm_div,norm_mul,norm_div,Complex.norm_conj,div_self ha,one_mul]
  apply (div_le_iff₀ hp).2
  have h := mul_le_mul_of_nonneg_left hd (norm_nonneg (u-v))
  nlinarith only [h]

theorem r91_residual_second_order (α u v A : ℂ) (t C D : ℝ)
    (hα : α≠0) (huv : ‖u‖*‖v‖≤1/2)
    (hu : ‖u-(t:ℂ)*A‖≤C*t^2)
    (hv : ‖v-(t:ℂ)*A‖≤D*t^2) :
    ‖r91_residual α u v‖≤2*(C+D)*t^2 := by
  have hh : u-v=(u-(t:ℂ)*A)-(v-(t:ℂ)*A) := by ring
  have hb : ‖u-v‖≤(C+D)*t^2 := by
    rw [hh]
    have h := (norm_sub_le (u-(t:ℂ)*A) (v-(t:ℂ)*A)).trans (add_le_add hu hv)
    linarith only [h]
  have h := r91_residual_bound α u v hα huv
  linarith only [h,hb]

/-- At each actual point, the residual gives the Beltrami equation
of g after transport through a differentiable diffeomorphism. -/
theorem r91_actual_residual_equation (θ G : ℂ → ℂ) (z u v : ℂ)
    (hθ : DifferentiableAt ℝ θ z)
    (hG : DifferentiableAt ℝ G (θ z))
    (hα : dz θ z≠0)
    (hθb : dzbar θ z=v*dz θ z)
    (hg : dzbar (fun w => G (θ w)) z=u*dz (fun w => G (θ w)) z)
    (huv : ‖u‖*‖v‖≤1/2) :
    dzbar G (θ z)=r91_residual (dz θ z) u v*dz G (θ z) := by
  rw [dzbar_comp hθ hG,dz_comp hθ hG] at hg
  exact r91_residual_equation (dz θ z) (dzbar θ z) (dz G (θ z))
    (dzbar G (θ z)) u v hα hθb hg huv

/-- The actual local cutoff surgery has coefficient t A/(1+t B).
The first-order approximation has a uniform quadratic error if A
and B are bounded and the denominator stays away from zero. -/
theorem r91_cutoff_coefficient_error (A B : ℂ) (t M N : ℝ)
    (hA : ‖A‖≤M) (hB : ‖B‖≤N)
    (hsmall : |t|*‖B‖≤1/2) :
    ‖(t:ℂ)*A/(1+(t:ℂ)*B)-(t:ℂ)*A‖≤2*M*N*t^2 := by
  have hm : 0≤M := (norm_nonneg A).trans hA
  have hn : 0≤N := (norm_nonneg B).trans hB
  have hd : 1/2≤‖1+(t:ℂ)*B‖ := by
    have hh := norm_sub_le (1+(t:ℂ)*B) ((t:ℂ)*B)
    rw [add_sub_cancel_right,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hh
    linarith only [hh,hsmall]
  have hp : 0<‖1+(t:ℂ)*B‖ := by linarith
  have he : (t:ℂ)*A/(1+(t:ℂ)*B)-(t:ℂ)*A =
      -((t:ℂ)^2*A*B)/(1+(t:ℂ)*B) := by
    field_simp [norm_pos_iff.mp hp] <;> ring
  rw [he,norm_div,norm_neg,norm_mul,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  apply (div_le_iff₀ hp).2
  have hprod := mul_le_mul hA hB (norm_nonneg B) hm
  have hnum := mul_le_mul_of_nonneg_left hprod (sq_nonneg t)
  have hden := mul_le_mul_of_nonneg_left hd (show 0≤2*M*N*t^2 by positivity)
  nlinarith only [hnum,hden]

end
end Goldberg

#print axioms Goldberg.r91_residual_denominator
#print axioms Goldberg.r91_residual_equation
#print axioms Goldberg.r91_residual_bound
#print axioms Goldberg.r91_residual_second_order
#print axioms Goldberg.r91_actual_residual_equation
#print axioms Goldberg.r91_cutoff_coefficient_error
