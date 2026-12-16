import R85FullTarget
import Goldberg.R77WordConjugacy
import LeanCert.API.Bounds

namespace NoWanderingDomains
open Complex Set Matrix MeasureTheory
open scoped MatrixGroups ComplexConjugate BigOperators
noncomputable section

def r85_W41 : SL(2,ℤ) := ⟨!![15,-8;2,-1],by norm_num [Matrix.det_fin_two]⟩
def r85_W43 : SL(2,ℤ) := ⟨!![19,-16;6,-5],by norm_num [Matrix.det_fin_two]⟩

theorem r85_W41_mem : r85_W41∈CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  decide

theorem r85_W43_mem : r85_W43∈CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  decide

def r85_L14 : ℝ := 2*Real.log (7+Real.sqrt 48)
def r85_H14 : ℝ := Real.pi/(2*r85_L14)
def r85_T41 : ℂ → ℂ := r64_axis 4 (Real.sqrt 12) r85_L14
def r85_T43 : ℂ → ℂ := r64_axis 2 (Real.sqrt (4/3)) r85_L14

theorem r85_L14_pos : 0<r85_L14 := by
  unfold r85_L14
  exact mul_pos (by norm_num) (Real.log_pos (by linarith [Real.sqrt_nonneg (48:ℝ)]))

theorem r85_T41_deck (w : ℂ) (hw : |w.im|<r85_H14) :
    r85_T41 (w+1)=(15*r85_T41 w-8)/(2*r85_T41 w-1) := by
  have ha : 0<Real.sqrt (12:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs : (Real.sqrt (12:ℝ))^2=12 := Real.sq_sqrt (by norm_num)
  have hs48 : Real.sqrt (48:ℝ)=2*Real.sqrt 12 := by
    rw [show (48:ℝ)=4*12 by norm_num,Real.sqrt_mul (by norm_num),
      ← show (2:ℝ)^2=4 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
  have he : Real.exp r85_L14=(7+2*Real.sqrt 12)^2 := by
    unfold r85_L14
    rw [two_mul,Real.exp_add,Real.exp_log (by positivity),hs48]
    ring
  have h := r64_axis_deck 4 (Real.sqrt 12) r85_L14 7 2 w
    ha r85_L14_pos (by norm_num) (by nlinarith only [hs]) he hw
  have hsc : ((Real.sqrt (12:ℝ):ℝ):ℂ)^2=12 := by exact_mod_cast hs
  change r85_T41 (w+1)=
    ((7+2*(4:ℂ))*r85_T41 w-2*((4:ℂ)^2-((Real.sqrt (12:ℝ):ℝ):ℂ)^2))/
    (2*r85_T41 w+7-2*4) at h
  rw [hsc] at h
  convert h using 1 <;> ring

theorem r85_T43_deck (w : ℂ) (hw : |w.im|<r85_H14) :
    r85_T43 (w+1)=(19*r85_T43 w-16)/(6*r85_T43 w-5) := by
  have ha : 0<Real.sqrt (4/3:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs : (Real.sqrt (4/3:ℝ))^2=4/3 := Real.sq_sqrt (by norm_num)
  have hs48 : Real.sqrt (48:ℝ)=6*Real.sqrt (4/3) := by
    rw [show (48:ℝ)=36*(4/3) by norm_num,Real.sqrt_mul (by norm_num),
      ← show (6:ℝ)^2=36 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤6)]
  have he : Real.exp r85_L14=(7+6*Real.sqrt (4/3))^2 := by
    unfold r85_L14
    rw [two_mul,Real.exp_add,Real.exp_log (by positivity),hs48]
    ring
  have h := r64_axis_deck 2 (Real.sqrt (4/3)) r85_L14 7 6 w
    ha r85_L14_pos (by norm_num) (by nlinarith only [hs]) he hw
  have hsc : ((Real.sqrt (4/3:ℝ):ℝ):ℂ)^2=4/3 := by
    rw [← Complex.ofReal_pow,hs]
    norm_num
  change r85_T43 (w+1)=
    ((7+6*(2:ℂ))*r85_T43 w-6*((2:ℂ)^2-((Real.sqrt (4/3:ℝ):ℝ):ℂ)^2))/
    (6*r85_T43 w+7-6*2) at h
  rw [hsc] at h
  convert h using 1 <;> ring

theorem r85_T41_log :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip r85_H14) ∧
      (∀ z∈goldberg_horizStrip r85_H14,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip r85_H14,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (r85_T41 z)) ∧
      (∀ z∈goldberg_horizStrip r85_H14,
        (g z).re=Real.log ‖modularLambdaH (r85_T41 z)‖+2*Real.pi*(k:ℝ)*z.im) := by
  have hH : 0<r85_H14 := div_pos Real.pi_pos (mul_pos (by norm_num) r85_L14_pos)
  have ha : 0<Real.sqrt 12 := Real.sqrt_pos.2 (by norm_num)
  have hu (z : ℂ) (hz : z∈goldberg_horizStrip r85_H14) : 0<(r85_T41 z).im :=
    r64_axis_positive 4 (Real.sqrt 12) r85_L14 z ha r85_L14_pos (abs_lt.mpr hz)
  have hd : DifferentiableOn ℂ r85_T41 (goldberg_horizStrip r85_H14) := by
    intro z hz
    exact (r64_axis_differentiable 4 (Real.sqrt 12) r85_L14 z r85_L14_pos
      (abs_lt.mpr hz)).differentiableWithinAt
  apply r61_modular_periodic_log hH r85_T41 hd hu r85_W41 r85_W41_mem
  intro z hz hz'
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq,eq_intCast]
  norm_num [r85_W41,Matrix.cons_val_zero,Matrix.cons_val_one]
  simpa [sub_eq_add_neg] using (r85_T41_deck z (abs_lt.mpr hz)).symm

theorem r85_T41_log_even (w : ℂ) (hw : |w.im|<r85_H14) :
    Real.log ‖modularLambdaH (r85_T41 (-conj w))‖ =
      Real.log ‖modularLambdaH (r85_T41 w)‖ := by
  have hp := r64_axis_positive 4 (Real.sqrt 12) r85_L14 w
    (Real.sqrt_pos.2 (by norm_num)) r85_L14_pos hw
  have hr := r64_axis_reflect 4 (Real.sqrt 12) r85_L14 w
    (r64_axisT_den r85_L14 w r85_L14_pos hw)
  change r85_T41 (-conj w)=2*(4:ℂ)-conj (r85_T41 w) at hr
  rw [hr]
  have h := r61_lambda_reflection 4 (r85_T41 w) hp
  norm_num at h ⊢
  rw [h,Complex.norm_conj]

theorem r85_T43_log :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip r85_H14) ∧
      (∀ z∈goldberg_horizStrip r85_H14,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip r85_H14,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (r85_T43 z)) ∧
      (∀ z∈goldberg_horizStrip r85_H14,
        (g z).re=Real.log ‖modularLambdaH (r85_T43 z)‖+2*Real.pi*(k:ℝ)*z.im) := by
  have hH : 0<r85_H14 := div_pos Real.pi_pos (mul_pos (by norm_num) r85_L14_pos)
  have ha : 0<Real.sqrt (4/3) := Real.sqrt_pos.2 (by norm_num)
  have hu (z : ℂ) (hz : z∈goldberg_horizStrip r85_H14) : 0<(r85_T43 z).im :=
    r64_axis_positive 2 (Real.sqrt (4/3)) r85_L14 z ha r85_L14_pos (abs_lt.mpr hz)
  have hd : DifferentiableOn ℂ r85_T43 (goldberg_horizStrip r85_H14) := by
    intro z hz
    exact (r64_axis_differentiable 2 (Real.sqrt (4/3)) r85_L14 z r85_L14_pos
      (abs_lt.mpr hz)).differentiableWithinAt
  apply r61_modular_periodic_log hH r85_T43 hd hu r85_W43 r85_W43_mem
  intro z hz hz'
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq,eq_intCast]
  norm_num [r85_W43,Matrix.cons_val_zero,Matrix.cons_val_one]
  simpa [sub_eq_add_neg] using (r85_T43_deck z (abs_lt.mpr hz)).symm

theorem r85_T43_log_even (w : ℂ) (hw : |w.im|<r85_H14) :
    Real.log ‖modularLambdaH (r85_T43 (-conj w))‖ =
      Real.log ‖modularLambdaH (r85_T43 w)‖ := by
  have hp := r64_axis_positive 2 (Real.sqrt (4/3)) r85_L14 w
    (Real.sqrt_pos.2 (by norm_num)) r85_L14_pos hw
  have hr := r64_axis_reflect 2 (Real.sqrt (4/3)) r85_L14 w
    (r64_axisT_den r85_L14 w r85_L14_pos hw)
  change r85_T43 (-conj w)=2*(2:ℂ)-conj (r85_T43 w) at hr
  rw [hr]
  have h := r61_lambda_reflection 2 (r85_T43 w) hp
  norm_num at h ⊢
  rw [h,Complex.norm_conj]

/-- Exact positive-trace representatives of the remaining two
words in the already kernel-checked finite catalogue. -/
theorem r85_trace14_fixed_words :
    Goldberg.WordCertificate.neg (Goldberg.WordCertificate.wordMatrix
      [.A,.A,.A,.A,.B])=⟨15,-8,2,-1⟩ ∧
    Goldberg.WordCertificate.neg (Goldberg.WordCertificate.wordMatrix
      [.A,.A,.B,.A,.B,.A,.B])=⟨19,-16,6,-5⟩ := by decide

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r85_W41_mem
#print axioms NoWanderingDomains.r85_W43_mem
#print axioms NoWanderingDomains.r85_L14_pos
#print axioms NoWanderingDomains.r85_T41_deck
#print axioms NoWanderingDomains.r85_T43_deck
#print axioms NoWanderingDomains.r85_T41_log
#print axioms NoWanderingDomains.r85_T43_log
#print axioms NoWanderingDomains.r85_T41_log_even
#print axioms NoWanderingDomains.r85_T43_log_even
#print axioms NoWanderingDomains.r85_trace14_fixed_words
