import FixedModularAxis
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace NoWanderingDomains
open Complex Set
open scoped ComplexConjugate
noncomputable section

/-- Inverse Möbius coordinate of the fixed modular axis. -/
def r73_cross (c a : ℝ) (z : ℂ) : ℂ :=
  ((a:ℂ)+(z-(c:ℂ)))/((a:ℂ)-(z-(c:ℂ)))

def r73_axisInv (c a L : ℝ) (z : ℂ) : ℂ :=
  Complex.log (-Complex.I*r73_cross c a z)/(L:ℂ)

theorem r73_cross_den (c a : ℝ) (z : ℂ) (hz : 0<z.im) :
    (a:ℂ)-(z-(c:ℂ))≠0 := by
  intro he
  have hh := congrArg Complex.im he
  simp [Complex.sub_im] at hh
  linarith

theorem r73_cross_positive (c a : ℝ) (z : ℂ) (ha : 0<a) (hz : 0<z.im) :
    0<(r73_cross c a z).im := by
  have hd := r73_cross_den c a z hz
  have he : (r73_cross c a z).im =
      2*a*z.im/Complex.normSq ((a:ℂ)-(z-(c:ℂ))) := by
    unfold r73_cross
    rw [Complex.div_im,← sub_div]
    simp only [Complex.add_im,Complex.sub_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.add_re,Complex.sub_re,zero_sub,sub_zero,zero_add]
    ring
  rw [he]
  have hn := Complex.normSq_pos.mpr hd
  positivity

theorem r73_axisInv_strip (c a L : ℝ) (z : ℂ)
    (ha : 0<a) (hL : 0<L) (hz : 0<z.im) :
    |(r73_axisInv c a L z).im|<Real.pi/(2*L) := by
  have hp := r73_cross_positive c a z ha hz
  have hre : 0<(-Complex.I*r73_cross c a z).re := by
    simpa [Complex.mul_re,Complex.neg_re,Complex.neg_im] using hp
  have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have he : (r73_axisInv c a L z).im =
      (Complex.log (-Complex.I*r73_cross c a z)).im/L := by
    unfold r73_axisInv
    exact Complex.div_ofReal_im _ _
  rw [he,Complex.log_im,abs_div,abs_of_pos hL]
  have hh := div_lt_div_of_pos_right harg hL
  have he' : Real.pi/2/L=Real.pi/(2*L) := by
    field_simp [hL.ne'] <;> ring
  rw [he'] at hh
  exact hh

theorem r73_axisInv_diff (c a L : ℝ) (z : ℂ)
    (ha : 0<a) (hz : 0<z.im) :
    DifferentiableAt ℂ (r73_axisInv c a L) z := by
  have hd := r73_cross_den c a z hz
  have hp := r73_cross_positive c a z ha hz
  have hre : 0<(-Complex.I*r73_cross c a z).re := by
    simpa [Complex.mul_re,Complex.neg_re,Complex.neg_im] using hp
  have hs : -Complex.I*r73_cross c a z∈Complex.slitPlane := by
    exact Or.inl hre
  have hd1 : DifferentiableAt ℂ (r73_cross c a) z := by
    unfold r73_cross
    have hconst : DifferentiableAt ℂ (fun _ : ℂ => (a:ℂ)) z := differentiableAt_const _
    have hsub : DifferentiableAt ℂ (fun w : ℂ => w-(c:ℂ)) z := differentiableAt_id.sub_const _
    have hu := hconst.add hsub
    have hv := hconst.sub hsub
    exact hu.div hv hd
  have hd2 : DifferentiableAt ℂ (fun w => -Complex.I*r73_cross c a w) z :=
    (differentiableAt_const (-Complex.I)).mul hd1
  unfold r73_axisInv
  exact (hd2.clog hs).div_const _

/-- Direct algebra gives the right inverse on the whole half-plane.
No topological covering or inverse-axis hypothesis is assumed. -/
theorem r73_axis_right_inverse (c a L : ℝ) (z : ℂ)
    (ha : 0<a) (hL : 0<L) (hz : 0<z.im) :
    r64_axis c a L (r73_axisInv c a L z)=z := by
  let t := r73_cross c a z
  have hd := r73_cross_den c a z hz
  have ht := r73_cross_positive c a z ha hz
  have ht0 : t≠0 := by
    intro he
    have hh := congrArg Complex.im he
    change t.im=0 at hh
    linarith
  have hL0 : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hex : r64_axisT L (r73_axisInv c a L z)=t := by
    unfold r64_axisT r73_axisInv
    rw [mul_div_cancel₀ _ hL0,Complex.exp_log (mul_ne_zero
      (neg_ne_zero.mpr Complex.I_ne_zero) ht0)]
    change Complex.I*(-Complex.I*t)=t
    rw [← mul_assoc,mul_neg,← pow_two,Complex.I_sq]
    simp
  have h1 : 1+t≠0 := by
    intro he
    have hh := congrArg Complex.im he
    simp [Complex.add_im] at hh
    linarith
  have ha0 : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  change (c:ℂ)+(a:ℂ)*(r64_axisT L (r73_axisInv c a L z)-1)/
      (1+r64_axisT L (r73_axisInv c a L z))=z
  rw [hex]
  have hfrac : (a:ℂ)*(t-1)/(1+t)=z-(c:ℂ) := by
    apply (div_eq_iff h1).2
    dsimp [t,r73_cross]
    field_simp [hd] <;> ring
  rw [hfrac]
  ring

/-- The left inverse on the open strip follows from the principal
logarithm, since the argument of exp(Lw) stays in (-π/2,π/2). -/
theorem r73_axis_left_inverse (c a L : ℝ) (w : ℂ)
    (ha : 0<a) (hL : 0<L) (hw : |w.im|<Real.pi/(2*L)) :
    r73_axisInv c a L (r64_axis c a L w)=w := by
  let t := r64_axisT L w
  have h1 : 1+t≠0 := r64_axisT_den L w hL hw
  have hp := r64_axis_positive c a L w ha hL hw
  have hd := r73_cross_den c a (r64_axis c a L w) hp
  have hcross : r73_cross c a (r64_axis c a L w)=t := by
    unfold r73_cross
    apply (div_eq_iff hd).2
    change (a:ℂ)+((c:ℂ)+(a:ℂ)*(t-1)/(1+t)-(c:ℂ)) =
      t*((a:ℂ)-((c:ℂ)+(a:ℂ)*(t-1)/(1+t)-(c:ℂ)))
    field_simp [h1] <;> ring
  have hL0 : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hI : -Complex.I*t=Complex.exp ((L:ℂ)*w) := by
    dsimp [t,r64_axisT]
    rw [← mul_assoc,neg_mul,← pow_two,Complex.I_sq]
    simp
  have hm : |((L:ℂ)*w).im|<Real.pi/2 := by
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rw [abs_mul,abs_of_pos hL]
    have hh := (lt_div_iff₀ (show 0<2*L by positivity)).1 hw
    linarith only [hh]
  have hb := abs_lt.mp hm
  unfold r73_axisInv
  rw [hcross,hI,Complex.log_exp (by linarith [Real.pi_pos] : -Real.pi<((L:ℂ)*w).im)
    (by linarith [Real.pi_pos] : ((L:ℂ)*w).im≤Real.pi)]
  field_simp [hL0]

/-- Every actual lift with the classified deck matrix automatically
induces a degree-one map of strips. The classification is an explicit
remaining premise, not the periodicity or target width. -/
theorem r73_degree_one_of_axis_deck {h : ℝ} (G : ℂ → ℂ)
    (c a L k m : ℝ) (ha : 0<a) (hL : 0<L) (hm : 0<m)
    (hdet : k^2-m^2*a^2=1) (he : Real.exp L=(k+m*a)^2)
    (hG : DifferentiableOn ℂ G (goldberg_horizStrip h))
    (hupper : ∀ w∈goldberg_horizStrip h,0<(G w).im)
    (hdeck : ∀ w∈goldberg_horizStrip h,
      G (w+1)=(((k:ℂ)+(m:ℂ)*c)*G w-(m:ℂ)*((c:ℂ)^2-(a:ℂ)^2))/
        ((m:ℂ)*G w+(k:ℂ)-(m:ℂ)*c)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (goldberg_horizStrip h) ∧
      (∀ w∈goldberg_horizStrip h, |(F w).im|<Real.pi/(2*L)) ∧
      (∀ w∈goldberg_horizStrip h,F (w+1)=F w+1) ∧
      (∀ w∈goldberg_horizStrip h,r64_axis c a L (F w)=G w) := by
  let F : ℂ → ℂ := fun w => r73_axisInv c a L (G w)
  have hstrip (w : ℂ) (hw : w∈goldberg_horizStrip h) :=
    r73_axisInv_strip c a L (G w) ha hL (hupper w hw)
  have hback (w : ℂ) (hw : w∈goldberg_horizStrip h) :
      r64_axis c a L (F w)=G w :=
    r73_axis_right_inverse c a L (G w) ha hL (hupper w hw)
  refine ⟨F,?_,hstrip,?_,hback⟩
  · intro w hw
    exact ((r73_axisInv_diff c a L (G w) ha (hupper w hw)).comp w
      (hG.differentiableAt ((goldberg_horizStrip_open h).mem_nhds hw))).differentiableWithinAt
  · intro w hw
    have hw' : w+1∈goldberg_horizStrip h := by
      change -h<w.im ∧ w.im<h at hw
      change -h<(w+1).im ∧ (w+1).im<h
      simpa using hw
    have hF' : |(F w+1).im|<Real.pi/(2*L) := by simpa using hstrip w hw
    have hh := r64_axis_deck c a L k m (F w) ha hL hm hdet he (hstrip w hw)
    rw [hback w hw,← hdeck w hw,← hback (w+1) hw'] at hh
    have heq := congrArg (r73_axisInv c a L) hh
    rw [r73_axis_left_inverse c a L _ ha hL hF',
      r73_axis_left_inverse c a L _ ha hL (hstrip (w+1) hw')] at heq
    exact heq.symm

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r73_cross_den
#print axioms NoWanderingDomains.r73_cross_positive
#print axioms NoWanderingDomains.r73_axisInv_strip
#print axioms NoWanderingDomains.r73_axisInv_diff
#print axioms NoWanderingDomains.r73_axis_right_inverse
#print axioms NoWanderingDomains.r73_axis_left_inverse
#print axioms NoWanderingDomains.r73_degree_one_of_axis_deck
