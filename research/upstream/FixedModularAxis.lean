import ModularPeriodicLog

namespace NoWanderingDomains
open Complex Set Matrix
open scoped MatrixGroups ComplexConjugate
noncomputable section

/-- All three remaining oriented words use this same axis formula. -/
def r64_axis (c a L : ℝ) (w : ℂ) : ℂ :=
  let t := Complex.I * Complex.exp ((L:ℂ)*w)
  (c:ℂ)+(a:ℂ)*(t-1)/(1+t)

def r64_axisT (L : ℝ) (w : ℂ) : ℂ :=
  Complex.I * Complex.exp ((L:ℂ)*w)

theorem r64_axisT_im (L : ℝ) (w : ℂ) :
    (r64_axisT L w).im = Real.exp (L*w.re)*Real.cos (L*w.im) := by
  simp [r64_axisT,Complex.mul_im,Complex.mul_re,Complex.exp_re]
  <;> ring

/-- The axis maps its genuine target strip into the upper half-plane.
In particular its denominator cannot vanish on that strip. -/
theorem r64_axis_positive (c a L : ℝ) (w : ℂ)
    (ha : 0<a) (hL : 0<L)
    (hw : |w.im|<Real.pi/(2*L)) :
    0<(r64_axis c a L w).im := by
  let t := r64_axisT L w
  have hh : |L*w.im|<Real.pi/2 := by
    rw [abs_mul,abs_of_pos hL]
    have h := (lt_div_iff₀ (show 0<2*L by positivity)).1 hw
    linarith only [h]
  have hcos : 0<Real.cos (L*w.im) :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2⟩
  have ht : 0<t.im := by dsimp [t]; rw [r64_axisT_im]; positivity
  have hden : 0<Complex.normSq (1+t) := by
    rw [Complex.normSq_pos]
    intro he
    have him := congrArg Complex.im he
    simp [Complex.add_im] at him
    linarith
  have he : (r64_axis c a L w).im = 2*a*t.im/Complex.normSq (1+t) := by
    change ((c:ℂ)+(a:ℂ)*(t-1)/(1+t)).im=_
    simp only [Complex.add_im,Complex.div_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.one_re,Complex.one_im,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
    ring
  rw [he]
  positivity

/-- Reflection of the actual Möbius-axis expression. It does not use
a choice of logarithm or symmetry of the source map. -/
theorem r64_axis_reflect (c a L : ℝ) (w : ℂ)
    (ht : 1+r64_axisT L w≠0) :
    r64_axis c a L (-conj w)=2*(c:ℂ)-conj (r64_axis c a L w) := by
  let t := r64_axisT L w
  have ht0 : t≠0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  have hc0 : conj t≠0 := by simpa using ht0
  have hc : 1+conj t≠0 := by
    have hh : conj (1+t)≠0 := by simpa using ht
    simpa using hh
  have htr : r64_axisT L (-conj w)=(conj t)⁻¹ := by
    dsimp [t,r64_axisT]
    rw [map_mul,Complex.conj_I,← Complex.exp_conj,
      show (L:ℂ)*(-conj w) = -conj ((L:ℂ)*w) by simp; ring,
      Complex.exp_neg]
    rw [mul_inv_rev₀]
    have hi : (-Complex.I)⁻¹=Complex.I := by
      apply (inv_eq_iff_eq_mul₀ (neg_ne_zero.mpr Complex.I_ne_zero)).2
      rw [mul_neg,← pow_two,Complex.I_sq,neg_neg]
    rw [hi]
    ring
  change (c:ℂ)+(a:ℂ)*(r64_axisT L (-conj w)-1)/
      (1+r64_axisT L (-conj w))=2*(c:ℂ)-conj ((c:ℂ)+(a:ℂ)*(t-1)/(1+t))
  rw [htr]
  simp only [map_add,map_sub,map_mul,map_div,map_one,Complex.conj_ofReal]
  have hi : 1+(conj t)⁻¹≠0 := by
    intro he
    apply hc
    field_simp [hc0] at he
    linear_combination he
  field_simp [hc0,hc,hi] <;> ring

/-- Algebraic diagonalization of the deck matrix. The eigenvalues
are k+m*a and k-m*a; their product is one. This single identity
covers W31, W32 and W21. -/
theorem r64_axis_mobius (c a k m t : ℂ)
    (hdet : k^2-m^2*a^2=1)
    (h1 : 1+t≠0)
    (h2 : 1+(k+m*a)^2*t≠0)
    (h3 : m*(c+a*(t-1)/(1+t))+k-m*c≠0) :
    c+a*((k+m*a)^2*t-1)/(1+(k+m*a)^2*t) =
      ((k+m*c)*(c+a*(t-1)/(1+t))-m*(c^2-a^2))/
      (m*(c+a*(t-1)/(1+t))+k-m*c) := by
  have hp : (k+m*a)*(k-m*a)=1 := by linear_combination hdet
  have hp0 : k+m*a≠0 := by
    intro he
    rw [he,zero_mul] at hp
    norm_num at hp
  have hden : (k+m*a)*t+(k-m*a)≠0 := by
    intro he
    apply h2
    linear_combination (k+m*a)*he-hp
  apply (eq_div_iff h3).2
  field_simp [h1,h2] <;> ring_nf at * <;>
    first | ring | linear_combination (a*m*t^2+a*m*t+a*k*t-a^2*m*t)*hdet

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r64_axisT_im
#print axioms NoWanderingDomains.r64_axis_positive
#print axioms NoWanderingDomains.r64_axis_reflect
#print axioms NoWanderingDomains.r64_axis_mobius
