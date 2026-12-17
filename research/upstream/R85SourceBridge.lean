import GlobalDeck
import ActualSourceWinding
import Goldberg.R40Orientation

namespace Goldberg
open Complex Metric Set NoWanderingDomains
open scoped MatrixGroups
noncomputable section

/-- Reparametrize the actual global lift on a period-one horizontal
strip. The half-plane-valued lift and deck relation are constructed
from the configuration, not hypotheses of a new abstract model. -/
theorem r85_halfplane_lift (c : Configuration) (r : ℝ)
    (hr : 0<r) (hr1 : r<1) (hc : c.Encloses r) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (goldberg_horizStrip (r73_sourceH r)) ∧
      ∃ hu : ∀ w∈goldberg_horizStrip (r73_sourceH r),0<(G w).im,
      (∀ w∈goldberg_horizStrip (r73_sourceH r),
        modularLambdaH (G w)=c.f (Complex.exp (r73_sourceZ r w))) ∧
      ∃ γ∈CongruenceSubgroup.Gamma 2,
        ∀ w (hw : w∈goldberg_horizStrip (r73_sourceH r))
          (hw' : w+1∈goldberg_horizStrip (r73_sourceH r)),
          γ • (⟨G w,hu w hw⟩ : UpperHalfPlane)=⟨G (w+1),hu (w+1) hw'⟩ := by
  obtain ⟨F,hF,hm,hcomp,γ,hγ,hdeck⟩ := configuration_modular_deck_global c r hr hr1 hc
  let V := goldberg_horizStrip (r73_sourceH r)
  let Z := r73_sourceZ r
  let G : ℂ → ℂ := fun w => cayleyToHalfPlane (F (Z w))
  have hZ : Differentiable ℂ Z := by unfold Z r73_sourceZ; fun_prop
  have hmaps : MapsTo Z V (goldberg_logStrip r) :=
    fun w hw => r73_sourceZ_maps r w hw
  have hFD : DifferentiableOn ℂ (fun w => F (Z w)) V :=
    hF.comp hZ.differentiableOn hmaps
  have hFm : ∀ w∈V,F (Z w)∈ball (0:ℂ) 1 :=
    fun w hw => hm (hmaps hw)
  have hG : DifferentiableOn ℂ G V := by
    unfold G cayleyToHalfPlane
    exact ((differentiableOn_const _).mul ((differentiableOn_const _).add hFD)).div
      ((differentiableOn_const _).sub hFD)
      (fun w hw => one_sub_ne_zero_of_mem_ball (hFm w hw))
  have hu : ∀ w∈V,0<(G w).im := by
    intro w hw
    exact (diskToHalfPlane (hFm w hw)).2
  refine ⟨G,hG,hu,?_,γ,hγ,?_⟩
  · intro w hw
    exact hcomp (Z w) (hmaps hw)
  · intro w hw hw'
    have hshift : Z w+2*(Real.pi:ℂ)*Complex.I∈goldberg_logStrip r := by
      rw [← r73_sourceZ_shift]
      exact hmaps hw'
    have he := hdeck (Z w) (hmaps hw) hshift
    have he' : (diskToHalfPlane (hm hshift) : UpperHalfPlane)=⟨G (w+1),hu (w+1) hw'⟩ := by
      apply UpperHalfPlane.ext
      change cayleyToHalfPlane (F (Z w+2*(Real.pi:ℂ)*Complex.I))=G (w+1)
      rw [← r73_sourceZ_shift]
    rw [he'] at he
    exact he

/-- After a fixed-axis deck representative has been identified, the
actual source configuration supplies an actual degree-one map and
a strip-width inequality in the original radius. -/
theorem r85_axis_source (c : Configuration) (r b a L k m : ℝ)
    (hr : 0<r) (hr1 : r<1)
    (ha : 0<a) (hL : 0<L) (hm : 0 < m)
    (hdet : k^2-m^2*a^2=1) (hex : Real.exp L=(k+m*a)^2)
    (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G (goldberg_horizStrip (r73_sourceH r)))
    (hu : ∀ w∈goldberg_horizStrip (r73_sourceH r),0<(G w).im)
    (hcomp : ∀ w∈goldberg_horizStrip (r73_sourceH r),
      modularLambdaH (G w)=c.f (Complex.exp (r73_sourceZ r w)))
    (hdeck : ∀ w∈goldberg_horizStrip (r73_sourceH r),
      G (w+1)=(((k:ℂ)+(m:ℂ)*b)*G w-(m:ℂ)*((b:ℂ)^2-(a:ℂ)^2))/
        ((m:ℂ)*G w+(k:ℂ)-(m:ℂ)*b)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (goldberg_horizStrip (r73_sourceH r)) ∧
      MapsTo F (goldberg_horizStrip (r73_sourceH r)) (goldberg_horizStrip (Real.pi/(2*L))) ∧
      (∀ w∈goldberg_horizStrip (r73_sourceH r),F (w+1)=F w+1) ∧
      (∀ w∈goldberg_horizStrip (r73_sourceH r),
        modularLambdaH (r64_axis b a L (F w))=c.f (Complex.exp (r73_sourceZ r w))) ∧
      Real.log (1/r)≤2*Real.pi^2/L := by
  obtain ⟨F,hF,hstrip,hper,hback⟩ :=
    r73_degree_one_of_axis_deck G b a L k m ha hL hm hdet hex hG hu hdeck
  have hmap : MapsTo F (goldberg_horizStrip (r73_sourceH r))
      (goldberg_horizStrip (Real.pi/(2*L))) :=
    fun w hw => abs_lt.mp (hstrip w hw)
  have hw := goldberg_strip_width (r73_sourceH_pos r hr hr1) hF
    (fun w hw => hmap hw) hper
  refine ⟨F,hF,hmap,hper,?_,?_⟩
  · intro w hw
    rw [hback w hw]
    exact hcomp w hw
  · unfold r73_sourceH at hw
    rw [Real.log_div (by norm_num : (1:ℝ)≠0) hr.ne',Real.log_one,zero_sub]
    have h1 := (div_le_div_iff₀ (show 0<4*Real.pi by positivity)
      (show 0<2*L by positivity)).mp hw
    apply (le_div_iff₀ hL).2
    nlinarith only [h1]

/-- Winding of the complementary target function P-1 equals the
actual total one multiplicity. Applying the same logarithm argument
to both fibres avoids any assumption about its index. -/
theorem r85_actual_one_winding (c : Configuration) (r H : ℝ)
    (hr : 0<r) (hr1 : r<1) (hc : c.Encloses r)
    (F P g : ℂ → ℂ) (k : ℤ)
    (hF : DifferentiableOn ℂ F (goldberg_horizStrip (r73_sourceH r)))
    (hmap : MapsTo F (goldberg_horizStrip (r73_sourceH r)) (goldberg_horizStrip H))
    (hper : ∀ w∈goldberg_horizStrip (r73_sourceH r),F (w+1)=F w+1)
    (hg : DifferentiableOn ℂ g (goldberg_horizStrip H))
    (hgp : ∀ z∈goldberg_horizStrip H,g (z+1)=g z)
    (hge : ∀ z∈goldberg_horizStrip H,
      Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=P z-1)
    (hcomp : ∀ w∈goldberg_horizStrip (r73_sourceH r),
      P (F w)=c.f (Complex.exp (r73_sourceZ r w))) :
    k=(c.oneMass:ℤ) := by
  obtain ⟨A,hA,hAe,hAp⟩ := r52_configuration_one_log c r hr hc
  let U := goldberg_horizStrip (r73_sourceH r)
  let Q : ℂ → ℂ := fun w => A (r73_sourceZ r w)
  let B : ℂ → ℂ := fun w => g (F w)+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*F w
  have hZ : Differentiable ℂ (r73_sourceZ r) := by unfold r73_sourceZ; fun_prop
  have hQ : DifferentiableOn ℂ Q U :=
    hA.comp hZ.differentiableOn (fun w hw => r73_sourceZ_maps r w hw)
  have hB : DifferentiableOn ℂ B U :=
    (hg.comp hF hmap).add ((differentiableOn_const _).mul hF)
  have he : ∀ w∈U,Complex.exp (B w)=Complex.exp (Q w) := by
    intro w hw
    dsimp [B,Q]
    rw [hge _ (hmap hw),hcomp w hw,hAe _ (r73_sourceZ_maps r w hw)]
  have hh := r73_sourceH_pos r hr hr1
  have h0 : (0:ℂ)∈U := by
    change -r73_sourceH r<(0:ℂ).im ∧ (0:ℂ).im<r73_sourceH r
    simp only [Complex.zero_im]
    exact ⟨by linarith,hh⟩
  have hi := r73_log_increment_unique hh B Q hB hQ he 0 h0
  have hBi : B (0+1)-B 0=(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    dsimp [B]
    rw [hper 0 h0,hgp _ (hmap h0)]
    ring
  have hQi : Q (0+1)-Q 0=(c.oneMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    dsimp [Q]
    rw [r73_sourceZ_shift,hAp]
  rw [hBi,hQi] at hi
  have hn : (2*(Real.pi:ℂ)*Complex.I)≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hcast : (k:ℂ)=(c.oneMass:ℂ) := mul_right_cancel₀ hn hi
  exact_mod_cast hcast

/-- Exact source logarithm composition in the original annulus
coordinate, using the winding integer derived from the actual
configuration. This is the identity needed before Wiener estimates. -/
theorem r85_source_log_identity (c : Configuration) (r H : ℝ)
    (hr : 0<r) (hr1 : r<1) (hc : c.Encloses r)
    (F P g : ℂ → ℂ) (k : ℤ)
    (hF : DifferentiableOn ℂ F (goldberg_horizStrip (r73_sourceH r)))
    (hmap : MapsTo F (goldberg_horizStrip (r73_sourceH r)) (goldberg_horizStrip H))
    (hper : ∀ w∈goldberg_horizStrip (r73_sourceH r),F (w+1)=F w+1)
    (hg : DifferentiableOn ℂ g (goldberg_horizStrip H))
    (hgp : ∀ z∈goldberg_horizStrip H,g (z+1)=g z)
    (hge : ∀ z∈goldberg_horizStrip H,
      Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=P z)
    (hcomp : ∀ w∈goldberg_horizStrip (r73_sourceH r),
      P (F w)=c.f (Complex.exp (r73_sourceZ r w))) :
    k=(c.zeroMass:ℤ) ∧
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (goldberg_horizStrip (r73_sourceH r)) ∧
      (∀ w∈goldberg_horizStrip (r73_sourceH r),J (w+1)=J w) ∧
      (∀ w∈goldberg_horizStrip (r73_sourceH r),
        Complex.exp (J w+(c.zeroMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*w)=
          c.f (Complex.exp (r73_sourceZ r w))) ∧
      (∀ w : ℂ,J w=g (F w)+(c.zeroMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(F w-w)) := by
  have hk := r73_actual_winding c r H hr hr1 hc F P g k hF hmap hper hg hgp hge hcomp
  have hkC : (k:ℂ)=(c.zeroMass:ℂ) := by exact_mod_cast hk
  let J : ℂ → ℂ := fun w => g (F w)+(c.zeroMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(F w-w)
  refine ⟨hk,J,(hg.comp hF hmap).add ((differentiableOn_const _).mul
    (hF.sub differentiableOn_id)),?_,?_,fun w => rfl⟩
  · intro w hw
    dsimp [J]
    rw [hper w hw,hgp _ (hmap hw)]
    ring
  · intro w hw
    have he : J w+(c.zeroMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*w=
        g (F w)+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*F w := by
      rw [hkC]
      dsimp [J]
      ring
    rw [he,hge _ (hmap hw),hcomp w hw]

end
end Goldberg

#print axioms Goldberg.r85_halfplane_lift
#print axioms Goldberg.r85_axis_source
#print axioms Goldberg.r85_actual_one_winding
#print axioms Goldberg.r85_source_log_identity
