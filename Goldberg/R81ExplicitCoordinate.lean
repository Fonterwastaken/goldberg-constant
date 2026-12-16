import Goldberg.R80SecondOrder
import Mathlib.Topology.MetricSpace.Contracting

namespace Goldberg
open Complex Metric
open scoped ComplexConjugate NNReal
noncomputable section

def r81_cayleyStep (z W : ℂ) (t : ℝ) : ℂ :=
  z*(1+(t:ℂ)*W/2)/(1-(t:ℂ)*W/2)

/-- The rational first-order coordinate preserves the unit circle
exactly when W is purely imaginary on that circle. -/
theorem r81_cayley_boundary (z W : ℂ) (t : ℝ)
    (hz : ‖z‖=1) (hW : W.re=0)
    (hd : 1-(t:ℂ)*W/2≠0) :
    ‖r81_cayleyStep z W t‖=1 := by
  let v : ℂ := (t:ℂ)*W/2
  have hv : v.re=0 := by
    dsimp [v]
    rw [Complex.div_re]
    norm_num [Complex.mul_re,Complex.mul_im,hW]
  have hc : conj v= -v := by
    apply Complex.ext
    · simp [hv,Complex.conj_re]
    · simp [Complex.conj_im]
  have he : ‖1+v‖=‖1-v‖ := by
    rw [← Complex.norm_conj (1+v),map_add,map_one,hc,sub_eq_add_neg]
  change ‖z*(1+v)/(1-v)‖=1
  rw [norm_div,norm_mul,hz,one_mul,he,div_self (norm_ne_zero_iff.mpr hd)]

theorem r81_cayley_error_identity (z W : ℂ) (t : ℝ)
    (hd : 1-(t:ℂ)*W/2≠0) :
    r81_cayleyStep z W t-z-(t:ℂ)*(z*W)=
      ((t:ℂ)^2*z*W^2)/(2*(1-(t:ℂ)*W/2)) := by
  let v : ℂ := (t:ℂ)*W/2
  have hv : 1-v≠0 := hd
  have h2 : (t:ℂ)*W=2*v := by dsimp [v]; ring
  have hsq : (t:ℂ)^2*z*W^2=4*z*v^2 := by dsimp [v]; ring
  change z*(1+v)/(1-v)-z-(t:ℂ)*(z*W)=_ 
  rw [show (t:ℂ)*(z*W)=z*(2*v) by rw [← h2]; ring,hsq]
  change _=4*z*v^2/(2*(1-v))
  field_simp [hv] <;> ring

/-- A Lipschitz perturbation of the identity with constant below one
is a global bijection, not merely a local change of coordinate. -/
theorem r81_small_lipschitz_bijective (E : ℂ → ℂ) (K : ℝ≥0)
    (hK : K<1) (hE : LipschitzWith K E) :
    Function.Bijective (fun z => z+E z) := by
  classical
  constructor
  · intro x y he
    have hh : x-y=E y-E x := by linear_combination he
    have hd := hE.dist_le_mul y x
    rw [dist_eq_norm,dist_eq_norm,← hh,norm_sub_rev y x] at hd
    have hk : (K:ℝ)<1 := by exact_mod_cast hK
    have hn : ‖x-y‖=0 := by
      by_contra hn
      have hp : 0<‖x-y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
      have ht := mul_lt_mul_of_pos_right hk hp
      linarith only [hd,ht]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  · intro w
    let F : ℂ → ℂ := fun z => w-E z
    have hF : ContractingWith K F := by
      refine ⟨hK,LipschitzWith.of_dist_le_mul ?_⟩
      intro x y
      have he : F x-F y=E y-E x := by dsimp [F]; ring
      rw [dist_eq_norm,he,← dist_eq_norm,dist_comm (E y) (E x)]
      exact hE.dist_le_mul x y
    obtain ⟨z,hz,_,_⟩ := hF.exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨z,?_⟩
    change w-E z=z at hz
    linear_combination -hz

/-- Every active mark with negative first-order radial motion
moves inside the old radius when the quadratic error is small.
This is the quantitative scalar endpoint of the surgery. -/
theorem r81_radial_descent (p v q : ℂ) (r t C : ℝ)
    (hr : 0<r) (hp : ‖p‖=r) (ht : 0<t) (hC : 0≤C)
    (he : ‖q-(p+(t:ℂ)*v)‖≤C*t^2)
    (hsmall : 2*r*(C*t^2)+(C*t^2)^2+
      2*t*(conj p*v).re+t^2*‖v‖^2<0) :
    ‖q‖<r := by
  -- Use the stronger convenient sufficient condition through
  -- the exact squared norm and a nonnegative error margin.
  have hsq : ‖p+(t:ℂ)*v‖^2 =
      r^2+2*t*(conj p*v).re+t^2*‖v‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,← hp,← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  have hCt : 0≤C*t^2 := by positivity
  have hpr : ‖p+(t:ℂ)*v‖<r := by
    classical
    have h := mul_nonneg (show 0≤2*r by positivity) hCt
    have hsq' := sq_nonneg (C*t^2)
    by_contra! hbad
    have hh := pow_le_pow_left₀ hr.le hbad 2
    linarith only [hh,hsq,hsmall,h,hsq']
  have htriangle : ‖q‖≤‖p+(t:ℂ)*v‖+C*t^2 := by
    have hEq : q=(p+(t:ℂ)*v)+(q-(p+(t:ℂ)*v)) := by ring
    calc
      _ = ‖(p+(t:ℂ)*v)+(q-(p+(t:ℂ)*v))‖ := congrArg (fun w : ℂ => ‖w‖) hEq
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left he _)
  have ha := norm_nonneg (p+(t:ℂ)*v)
  have hq := norm_nonneg q
  have hsum : 0≤‖p+(t:ℂ)*v‖+C*t^2 := add_nonneg ha hCt
  have hq2 := pow_le_pow_left₀ hq htriangle 2
  have hc := mul_le_mul_of_nonneg_right hpr.le hCt
  have hlt : ‖q‖^2<r^2 := by nlinarith only [hq2,hc,hsq,hsmall]
  classical
  by_contra! hbad
  have hh := pow_le_pow_left₀ hr.le hbad 2
  linarith

end
end Goldberg

#print axioms Goldberg.r81_cayley_boundary
#print axioms Goldberg.r81_cayley_error_identity
#print axioms Goldberg.r81_small_lipschitz_bijective
#print axioms Goldberg.r81_radial_descent
