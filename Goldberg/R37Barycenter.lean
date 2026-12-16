import Goldberg.R36StationaryInterior

namespace Goldberg
noncomputable section

/-- Three distinct unit marks carrying strictly positive barycentric
weights have their unweighted sum strictly inside the disk.
The proof also rules out a zero of the Cauchy numerator located
at a boundary pole, so it is valid in collision limits. -/
theorem r37_three_barycenter_norm (x y z : ℂ) (l m n : ℝ)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hs : l+m+n=1)
    (hfirst : (l:ℂ)*x+(m:ℂ)*y+(n:ℂ)*z=0)
    (hpair : (l:ℂ)*y*z+(m:ℂ)*x*z+(n:ℂ)*x*y=0) :
    ‖x+y+z‖<1 := by
  by_contra! h
  let a := x+y+z
  let t := a⁻¹
  have ha : a≠0 := by
    intro he
    change 1≤‖a‖ at h
    rw [he,norm_zero] at h
    norm_num at h
  have ht0 : t≠0 := inv_ne_zero ha
  have ht : ‖t‖≤1 := by
    dsimp [t]
    rw [norm_inv,← one_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr ha)).2 (by simpa [a] using h)
  have hc : (l:ℂ)+(m:ℂ)+(n:ℂ)=1 := by exact_mod_cast hs
  have hnum := r21_three_numerator x y z (l:ℂ) (m:ℂ) (n:ℂ) t hc hfirst hpair
  have hS : 1-t*(x+y+z)=0 := by
    change 1-a⁻¹*a=0
    rw [inv_mul_cancel₀ ha,sub_self]
  rw [hS] at hnum
  have hpole (p q : ℂ) (hpq : p≠q) (hp : 1-t*p=0) : 1-t*q≠0 := by
    intro hq
    apply hpq
    have hh : t*(p-q)=0 := by linear_combination hq-hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ht0)
  have hlc : (l:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hl)
  have hmc : (m:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm)
  have hnc : (n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn)
  have h1 : 1-t*x≠0 := by
    intro h0
    have hh := hnum
    simp only [h0,mul_zero,zero_mul,add_zero] at hh
    exact (mul_ne_zero (mul_ne_zero hlc (hpole x y hxy h0))
      (hpole x z hxz h0)) hh
  have h2 : 1-t*y≠0 := by
    intro h0
    have hh := hnum
    simp only [h0,mul_zero,zero_mul,zero_add,add_zero] at hh
    exact (mul_ne_zero (mul_ne_zero hmc (hpole y x hxy.symm h0))
      (hpole y z hyz h0)) hh
  have h3 : 1-t*z≠0 := by
    intro h0
    have hh := hnum
    simp only [h0,mul_zero,zero_mul,zero_add,add_zero] at hh
    exact (mul_ne_zero (mul_ne_zero hnc (hpole z x hxz.symm h0))
      (hpole z y hyz.symm h0)) hh
  have hrat : (l:ℂ)/(1-t*x)+(m:ℂ)/(1-t*y)+(n:ℂ)/(1-t*z)=0 := by
    field_simp [h1,h2,h3]
    linear_combination hnum
  have hre := congrArg Complex.re hrat
  simp only [div_eq_mul_inv,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re] at hre
  have hreal (p : ℂ) (hp : ‖p‖=1) (hne : 1-t*p≠0) :
      (1/2:ℝ)≤((1-t*p)⁻¹).re := by
    have hb : ‖t*p‖≤1 := by rw [norm_mul,hp,mul_one]; exact ht
    simpa only [one_div] using r36_reciprocal_half (t*p) hb hne
  have hL := mul_le_mul_of_nonneg_left (hreal x hx h1) hl.le
  have hM := mul_le_mul_of_nonneg_left (hreal y hy h2) hm.le
  have hN := mul_le_mul_of_nonneg_left (hreal z hz h3) hn.le
  linarith only [hL,hM,hN,hre,hs]

end
end Goldberg
#print axioms Goldberg.r37_three_barycenter_norm
