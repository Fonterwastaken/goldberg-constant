import AxisInverse
import ConfigurationLogLift

namespace Goldberg
open Complex Metric Set NoWanderingDomains
open scoped Topology
noncomputable section

def r73_sourceH (r : ℝ) : ℝ := -Real.log r/(4*Real.pi)
def r73_sourceZ (r : ℝ) (w : ℂ) : ℂ :=
  ((Real.log r/2:ℝ):ℂ)+(2*(Real.pi:ℂ)*Complex.I)*w

theorem r73_sourceH_pos (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    0<r73_sourceH r :=
  div_pos (neg_pos.mpr (Real.log_neg hr hr1)) (by positivity)

theorem r73_sourceZ_maps (r : ℝ) (w : ℂ)
    (hw : w∈goldberg_horizStrip (r73_sourceH r)) :
    r73_sourceZ r w∈goldberg_logStrip r := by
  change -r73_sourceH r<w.im ∧ w.im<r73_sourceH r at hw
  change Real.log r<(r73_sourceZ r w).re ∧ (r73_sourceZ r w).re<0
  have he : (r73_sourceZ r w).re=Real.log r/2-2*Real.pi*w.im := by
    simp [r73_sourceZ,Complex.add_re,Complex.mul_re,Complex.mul_im] <;> ring
  rw [he]
  have hpos : 0<4*Real.pi := by positivity
  have hhi := (lt_div_iff₀ hpos).1 (show w.im< -Real.log r/(4*Real.pi) from hw.2)
  have hlo := (lt_div_iff₀ hpos).1
    (show -w.im< -Real.log r/(4*Real.pi) by
      have hh := hw.1
      unfold r73_sourceH at hh
      linarith)
  constructor <;> nlinarith only [hhi,hlo]

theorem r73_sourceZ_shift (r : ℝ) (w : ℂ) :
    r73_sourceZ r (w+1)=r73_sourceZ r w+2*(Real.pi:ℂ)*Complex.I := by
  unfold r73_sourceZ
  ring

/-- Two genuine holomorphic logarithms of the same function have
identical increments. This avoids assigning a winding integer
from the desired multiplicity rather than from the actual lift. -/
theorem r73_log_increment_unique {h : ℝ} (hh : 0<h)
    (P Q : ℂ → ℂ) (hP : DifferentiableOn ℂ P (goldberg_horizStrip h))
    (hQ : DifferentiableOn ℂ Q (goldberg_horizStrip h))
    (he : ∀ w∈goldberg_horizStrip h,Complex.exp (P w)=Complex.exp (Q w))
    (w : ℂ) (hw : w∈goldberg_horizStrip h) :
    P (w+1)-P w=Q (w+1)-Q w := by
  let U := goldberg_horizStrip h
  let D : ℂ → ℂ := fun z => P z-Q z
  have hU : IsOpen U := goldberg_horizStrip_open h
  have hC : Convex ℝ U := goldberg_horizStrip_convex h
  have hd : DifferentiableOn ℂ D U := hP.sub hQ
  have hex : ∀ z∈U,Complex.exp (D z)=1 := by
    intro z hz
    dsimp [D]
    rw [Complex.exp_sub,he z hz,div_self (Complex.exp_ne_zero _)]
  have hder : ∀ z∈U, HasDerivAt D 0 z := by
    intro z hz
    have h := (hd.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have heq : (fun x => Complex.exp (D x))=ᶠ[𝓝 z] (fun _ : ℂ => (1:ℂ)) := by
      filter_upwards [hU.mem_nhds hz] with x hx
      exact hex x hx
    have h0 := (hasDerivAt_const z (1:ℂ)).congr_of_eventuallyEq heq
    have hv := h.cexp.unique h0
    have hv' : deriv D z=0 := (mul_eq_zero.mp hv).resolve_left (Complex.exp_ne_zero _)
    simpa only [hv'] using h
  have hfd : ∀ z∈U,fderivWithin ℂ D U z=0 := by
    intro z hz
    have h := (hder z hz).hasFDerivAt
    rw [ContinuousLinearMap.toSpanSingleton_zero] at h
    exact h.hasFDerivWithinAt.fderivWithin (hU.uniqueDiffWithinAt hz)
  have hw' : w+1∈U := by
    change -h<w.im ∧ w.im<h at hw
    change -h<(w+1).im ∧ (w+1).im<h
    simpa using hw
  have hconst := hC.is_const_of_fderivWithin_eq_zero hd hfd hw' hw
  change P (w+1)-Q (w+1)=P w-Q w at hconst
  linear_combination hconst

/-- The target logarithm's winding integer equals the total zero
multiplicity of the original configuration. The only geometric
input is the actual degree-one map satisfying the covering identity. -/
theorem r73_actual_winding (c : Configuration) (r H : ℝ)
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
    k=(c.zeroMass:ℤ) := by
  obtain ⟨A,hA,hAe,hAp⟩ := r52_configuration_zero_log c r hr hc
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
  have hQi : Q (0+1)-Q 0=(c.zeroMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    dsimp [Q]
    rw [r73_sourceZ_shift,hAp]
  rw [hBi,hQi] at hi
  have hn : (2*(Real.pi:ℂ)*Complex.I)≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hcast : (k:ℂ)=(c.zeroMass:ℂ) := mul_right_cancel₀ hn hi
  exact_mod_cast hcast

end
end Goldberg

#print axioms Goldberg.r73_sourceH_pos
#print axioms Goldberg.r73_sourceZ_maps
#print axioms Goldberg.r73_sourceZ_shift
#print axioms Goldberg.r73_log_increment_unique
#print axioms Goldberg.r73_actual_winding
