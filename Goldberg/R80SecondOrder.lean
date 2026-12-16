import Goldberg.R71Transport
import Goldberg.R23Analytic

namespace Goldberg
open Complex
open scoped ComplexConjugate
noncomputable section

/-- Composition of two changes of coordinate with the same
first-order Beltrami coefficient cancels that order exactly. -/
theorem r80_beltrami_cancel (α β x y u v : ℂ)
    (hα : α≠0) (hx : x≠0) (hv : β=v*α)
    (hchain : x*β+y*conj α=u*(x*α+y*conj β))
    (huv : ‖u‖*‖v‖≤1/2) :
    ‖y/x‖≤2*‖u-v‖ := by
  have he : y*conj α*(1-u*conj v)=x*α*(u-v) := by
    rw [hv,map_mul] at hchain
    linear_combination -hchain
  have hn : ‖1-u*conj v‖≥1/2 := by
    have hh := norm_sub_le (1-u*conj v) (-(u*conj v))
    rw [sub_neg_eq_add,sub_add_cancel,norm_one,norm_neg,norm_mul,Complex.norm_conj] at hh
    linarith only [hh,huv]
  have hnorm := congrArg (fun z : ℂ => ‖z‖) he
  simp only [norm_mul,Complex.norm_conj] at hnorm
  have hαn : 0<‖α‖ := norm_pos_iff.mpr hα
  have hxn : 0<‖x‖ := norm_pos_iff.mpr hx
  have hcancel : ‖y‖*‖1-u*conj v‖=‖x‖*‖u-v‖ := by
    apply mul_right_cancel₀ (ne_of_gt hαn)
    calc
      _ = ‖y‖*‖α‖*‖1-u*conj v‖ := by ring
      _ = ‖x‖*‖α‖*‖u-v‖ := hnorm
      _ = _ := by ring
  rw [norm_div]
  apply (div_le_iff₀ hxn).2
  have hhalf := mul_le_mul_of_nonneg_left hn (norm_nonneg y)
  nlinarith only [hcancel,hhalf]

theorem r80_beltrami_second_order (α β x y u v A : ℂ) (t C D : ℝ)
    (hα : α≠0) (hx : x≠0) (hv : β=v*α)
    (hchain : x*β+y*conj α=u*(x*α+y*conj β))
    (huv : ‖u‖*‖v‖≤1/2)
    (hu : ‖u-(t:ℂ)*A‖≤C*t^2)
    (hv' : ‖v-(t:ℂ)*A‖≤D*t^2) :
    ‖y/x‖≤2*(C+D)*t^2 := by
  have hsub : u-v=(u-(t:ℂ)*A)-(v-(t:ℂ)*A) := by ring
  have hdiff : ‖u-v‖≤(C+D)*t^2 := by
    rw [hsub]
    calc
      _ ≤ ‖u-(t:ℂ)*A‖+‖v-(t:ℂ)*A‖ := norm_sub_le _ _
      _ ≤ C*t^2+D*t^2 := add_le_add hu hv'
      _ = _ := by ring
  have h := r80_beltrami_cancel α β x y u v hα hx hv hchain huv
  linarith only [h,hdiff]

/-- A principal solution with uniformly small displacement has
uniformly small displacement on the unit disk after fixing 0 and 1.
No derivative of the solution with respect to the coefficient is used. -/
theorem r80_normalized_displacement (ψ : ℂ → ℂ) (ε : ℝ)
    (hε : 0≤ε) (hε' : ε≤1/4)
    (h0 : ‖ψ 0‖≤ε) (h1 : ‖ψ 1-1‖≤ε)
    (z : ℂ) (hz : ‖z‖≤1) (h : ‖ψ z-z‖≤ε) :
    ‖(ψ z-ψ 0)/(ψ 1-ψ 0)-z‖≤8*ε := by
  let d := ψ 1-ψ 0
  have hd : ‖d-1‖≤2*ε := by
    have he : d-1=(ψ 1-1)-ψ 0 := by dsimp [d]; ring
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith only [h0,h1])
  have hd' : 1/2≤‖d‖ := by
    have hh := norm_sub_le d (d-1)
    rw [sub_sub_cancel,norm_one] at hh
    linarith only [hh,hd,hε']
  have hdn : d≠0 := norm_pos_iff.mp (by linarith only [hd'])
  have he : (ψ z-ψ 0)/d-z=((ψ z-z)-ψ 0-z*(d-1))/d := by
    field_simp [hdn] <;> ring
  change ‖(ψ z-ψ 0)/d-z‖≤_
  rw [he,norm_div]
  have hnum : ‖(ψ z-z)-ψ 0-z*(d-1)‖≤4*ε := by
    have hprod : ‖z*(d-1)‖≤2*ε := by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul hz hd (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    calc
      _ ≤ ‖(ψ z-z)-ψ 0‖+‖z*(d-1)‖ := norm_sub_le _ _
      _ ≤ (‖ψ z-z‖+‖ψ 0‖)+‖z*(d-1)‖ :=
        add_le_add_right (norm_sub_le _ _) _
      _ ≤ 4*ε := by linarith only [h,h0,hprod]
  apply (div_le_iff₀ (by linarith only [hd'] : 0<‖d‖)).2
  have hb := mul_le_mul_of_nonneg_left hd' (by linarith only [hε] : 0≤8*ε)
  linarith only [hnum,hb]

/-- The order-two coordinate correction preserves the first-order
velocity of every actual mark, uniformly without differentiating
a nonlinear MRMT solution family. -/
theorem r80_velocity_error (p v θ η : ℂ) (t C D : ℝ)
    (hθ : ‖θ-p-(t:ℂ)*v‖≤C*t^2)
    (hη : ‖η-θ‖≤D*t^2) :
    ‖η-p-(t:ℂ)*v‖≤(C+D)*t^2 := by
  have he : η-p-(t:ℂ)*v=(η-θ)+(θ-p-(t:ℂ)*v) := by ring
  rw [he]
  exact (norm_add_le _ _).trans (by linarith only [hθ,hη])

end
end Goldberg

#print axioms Goldberg.r80_beltrami_cancel
#print axioms Goldberg.r80_beltrami_second_order
#print axioms Goldberg.r80_normalized_displacement
#print axioms Goldberg.r80_velocity_error
