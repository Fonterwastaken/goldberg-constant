import R85SourceBridge
import ModularPeriodicLog
import Goldberg.R86GammaGeneration

namespace NoWanderingDomains
open Complex Set Filter
open scoped Topology
noncomputable section

def r86_upper : Set ℂ := {z | 0<z.im}

theorem r86_upper_open : IsOpen r86_upper :=
  isOpen_lt continuous_const Complex.continuous_im

theorem r86_upper_convex : Convex ℝ r86_upper := by
  intro x hx y hy a b ha hb hab
  change 0<x.im at hx
  change 0<y.im at hy
  change 0<(a • x+b • y).im
  simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
  by_cases hp : 0<a
  · exact add_pos_of_pos_of_nonneg (mul_pos hp hx) (mul_nonneg hb hy.le)
  · have hb' : 0<b := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hb' hy)

/-- Genuine global logarithms of the two modular fibres. No
choice of a deck word or of a logarithm on its axis is required. -/
theorem r86_modular_logs :
    ∃ L₀ L₁ : ℂ → ℂ,
      DifferentiableOn ℂ L₀ r86_upper ∧ DifferentiableOn ℂ L₁ r86_upper ∧
      (∀ z∈r86_upper,Complex.exp (L₀ z)=modularLambdaH z) ∧
      (∀ z∈r86_upper,Complex.exp (L₁ z)=modularLambdaH z-1) := by
  have hI : Complex.I∈r86_upper := by simp [r86_upper]
  have hd : DifferentiableOn ℂ modularLambdaH r86_upper := by
    intro z hz
    exact (modularLambdaH_differentiableAt_of_im_pos hz).differentiableWithinAt
  obtain ⟨L₀,h₀,he₀⟩ := r61_convex_log r86_upper_open r86_upper_convex hI hd
    (fun z hz => modularLambdaH_ne_zero hz)
  obtain ⟨L₁,h₁,he₁⟩ := r61_convex_log r86_upper_open r86_upper_convex hI
    (hd.sub_const 1) (fun z hz => sub_ne_zero.mpr (modularLambdaH_ne_one hz))
  exact ⟨L₀,L₁,h₀,h₁,he₀,he₁⟩

/-- Two holomorphic logarithms of the same function on a convex
domain differ by a constant. This is the general cocycle lemma,
independent of a periodic strip or a preclassified deck word. -/
theorem r86_log_difference_constant {U : Set ℂ} (hU : IsOpen U)
    (hC : Convex ℝ U) (P Q : ℂ → ℂ)
    (hP : DifferentiableOn ℂ P U) (hQ : DifferentiableOn ℂ Q U)
    (he : ∀ z∈U,Complex.exp (P z)=Complex.exp (Q z))
    (z w : ℂ) (hz : z∈U) (hw : w∈U) :
    P z-Q z=P w-Q w := by
  let D : ℂ → ℂ := fun z => P z-Q z
  have hd : DifferentiableOn ℂ D U := hP.sub hQ
  have hex : ∀ z∈U,Complex.exp (D z)=1 := by
    intro z hz
    dsimp [D]
    rw [Complex.exp_sub,he z hz,div_self (Complex.exp_ne_zero _)]
  have hder : ∀ z∈U,HasDerivAt D 0 z := by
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
  exact hC.is_const_of_fderivWithin_eq_zero hd hfd hz hw

/-- The increment of a global logarithm under a holomorphic
deck map is a single integer, independent of the base point.
Its proof uses the actual exponential identity. -/
theorem r86_deck_increment {U : Set ℂ} (hU : IsOpen U) (hC : Convex ℝ U)
    (z₀ : ℂ) (hz₀ : z₀∈U) (L T : ℂ → ℂ)
    (hL : DifferentiableOn ℂ L U) (hT : DifferentiableOn ℂ T U)
    (hm : MapsTo T U U)
    (he : ∀ z∈U,Complex.exp (L (T z))=Complex.exp (L z)) :
    ∃ k : ℤ, ∀ z∈U,L (T z)-L z=(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
  have hd := hL.comp hT hm
  have h0 : Complex.exp (L (T z₀)-L z₀)=1 := by
    rw [Complex.exp_sub,he z₀ hz₀,div_self (Complex.exp_ne_zero _)]
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h0
  exact ⟨k,fun z hz =>
    (r86_log_difference_constant hU hC (fun z => L (T z)) L hd hL he z z₀ hz hz₀).trans hk⟩

/-- Deck increments compose additively. This is the algebraic
homomorphism law before identifying the two generator increments. -/
theorem r86_increment_comp {U : Set ℂ} (L S T : ℂ → ℂ) (a b : ℤ)
    (hm : MapsTo T U U)
    (hS : ∀ z∈U,L (S z)-L z=(a:ℂ)*(2*(Real.pi:ℂ)*Complex.I))
    (hT : ∀ z∈U,L (T z)-L z=(b:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) :
    ∀ z∈U,L (S (T z))-L z=((a+b:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
  intro z hz
  have h1 := hS (T z) (hm hz)
  have h2 := hT z hz
  push_cast
  linear_combination h1+h2

end
end NoWanderingDomains

namespace Goldberg
open Complex Metric Set NoWanderingDomains
open scoped MatrixGroups
noncomputable section

/-- The actual lift of an arbitrary configuration has the genuine
zero and one logarithm increments before any axis classification.
This eliminates the need to assign winding indices from a proposed
target profile. -/
theorem r86_actual_fibre_increments (c : Configuration) (r : ℝ)
    (hr : 0<r) (hr1 : r<1) (hc : c.Encloses r) :
    ∃ G L₀ L₁ : ℂ → ℂ,
      DifferentiableOn ℂ G (goldberg_horizStrip (r73_sourceH r)) ∧
      ∃ hu : ∀ w∈goldberg_horizStrip (r73_sourceH r),0<(G w).im,
      (∀ w∈goldberg_horizStrip (r73_sourceH r),
        modularLambdaH (G w)=c.f (Complex.exp (r73_sourceZ r w))) ∧
      (DifferentiableOn ℂ L₀ r86_upper ∧ DifferentiableOn ℂ L₁ r86_upper) ∧
      (∀ z∈r86_upper,Complex.exp (L₀ z)=modularLambdaH z) ∧
      (∀ z∈r86_upper,Complex.exp (L₁ z)=modularLambdaH z-1) ∧
      (∀ w∈goldberg_horizStrip (r73_sourceH r),
        L₀ (G (w+1))-L₀ (G w)=(c.zeroMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) ∧
      (∀ w∈goldberg_horizStrip (r73_sourceH r),
        L₁ (G (w+1))-L₁ (G w)=(c.oneMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) ∧
      ∃ γ∈CongruenceSubgroup.Gamma 2,
        ∀ w (hw : w∈goldberg_horizStrip (r73_sourceH r))
          (hw' : w+1∈goldberg_horizStrip (r73_sourceH r)),
          γ • (⟨G w,hu w hw⟩ : UpperHalfPlane)=⟨G (w+1),hu (w+1) hw'⟩ := by
  obtain ⟨G,hG,hu,hcomp,γ,hγ,hdeck⟩ := r85_halfplane_lift c r hr hr1 hc
  obtain ⟨L₀,L₁,hL₀,hL₁,he₀,he₁⟩ := r86_modular_logs
  obtain ⟨A₀,hA₀,hAe₀,hAp₀⟩ := r52_configuration_zero_log c r hr hc
  obtain ⟨A₁,hA₁,hAe₁,hAp₁⟩ := r52_configuration_one_log c r hr hc
  let U := goldberg_horizStrip (r73_sourceH r)
  have hZ : Differentiable ℂ (r73_sourceZ r) := by unfold r73_sourceZ; fun_prop
  have hz : MapsTo (r73_sourceZ r) U (goldberg_logStrip r) :=
    fun w hw => r73_sourceZ_maps r w hw
  have hmap : MapsTo G U r86_upper := hu
  have hd₀ := hL₀.comp hG hmap
  have hd₁ := hL₁.comp hG hmap
  have hAd₀ := hA₀.comp hZ.differentiableOn hz
  have hAd₁ := hA₁.comp hZ.differentiableOn hz
  have hh := r73_sourceH_pos r hr hr1
  have hmatch₀ : ∀ w∈U,Complex.exp (L₀ (G w))=Complex.exp (A₀ (r73_sourceZ r w)) := by
    intro w hw
    rw [he₀ _ (hmap hw),hcomp w hw,hAe₀ _ (hz hw)]
  have hmatch₁ : ∀ w∈U,Complex.exp (L₁ (G w))=Complex.exp (A₁ (r73_sourceZ r w)) := by
    intro w hw
    rw [he₁ _ (hmap hw),hcomp w hw,hAe₁ _ (hz hw)]
  refine ⟨G,L₀,L₁,hG,hu,hcomp,⟨hL₀,hL₁⟩,he₀,he₁,?_,?_,γ,hγ,hdeck⟩
  · intro w hw
    have he := r73_log_increment_unique hh (fun w => L₀ (G w))
      (fun w => A₀ (r73_sourceZ r w)) hd₀ hAd₀ hmatch₀ w hw
    change L₀ (G (w+1))-L₀ (G w)=_ at he
    rw [r73_sourceZ_shift,hAp₀] at he
    exact he
  · intro w hw
    have he := r73_log_increment_unique hh (fun w => L₁ (G w))
      (fun w => A₁ (r73_sourceZ r w)) hd₁ hAd₁ hmatch₁ w hw
    change L₁ (G (w+1))-L₁ (G w)=_ at he
    rw [r73_sourceZ_shift,hAp₁] at he
    exact he

end
end Goldberg

#print axioms NoWanderingDomains.r86_upper_open
#print axioms NoWanderingDomains.r86_upper_convex
#print axioms NoWanderingDomains.r86_modular_logs
#print axioms NoWanderingDomains.r86_log_difference_constant
#print axioms NoWanderingDomains.r86_deck_increment
#print axioms NoWanderingDomains.r86_increment_comp
#print axioms Goldberg.r86_actual_fibre_increments
