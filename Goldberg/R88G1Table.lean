import Goldberg.R60UniformG1
import Goldberg.R64G1Integration

namespace Goldberg.ShortG1
noncomputable section

/-- Outward rounded coefficients computed from the actual current
DFT65_21 endpoints, not the slightly narrower historical table.
The source-deficit input table boxU and convolution are unchanged. -/
def r88_boxA : List (List ℕ) :=
  [[27553,773583,25234434,541967504,0,2304819608,456374061,59497362,9011727],
   [189833,3289807,66237312,878067316,0,1422598596,173864864,13990526,1307946],
   [1307946,13990526,173864864,1422598596,0,878067316,66237312,3289807,189833],
   [9011727,59497362,456374061,2304819608,0,541967504,25234434,773583,27553]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r88_box0 : upper (boxU.getD 0 []) (r88_boxA.getD 0 [])=789012636 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r88_box1 : upper (boxU.getD 1 []) (r88_boxA.getD 1 [])=567624176 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r88_box2 : upper (boxU.getD 2 []) (r88_boxA.getD 2 [])=512904158 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r88_box3 : upper (boxU.getD 3 []) (r88_boxA.getD 3 [])=624940946 := by decide

theorem r88_box_max (i : Fin 4) :
    upper (boxU.getD i.val []) (r88_boxA.getD i.val [])≤789012636 := by
  fin_cases i
  · rw [r88_box0]
  · rw [r88_box1]; decide
  · rw [r88_box2]; decide
  · rw [r88_box3]; decide

/-- With the corrected actual DFT endpoints and the conservative
.091 error budget, the existing finite recurrence yields .81.
No .8 assertion is made for this seven-mode truncation. -/
theorem r88_corrected_four_box (i : Fin 4) (x e : ℝ)
    (U : ℤ → ℂ) (D : ℕ → ℕ → ℂ) (A : ℕ → ℂ)
    (hU : ∀ j, ‖U j‖*(S:ℝ)≤(getU (boxU.getD i.val []) j:ℝ))
    (hD : ∀ k∈Finset.range 8, ∀ n∈Finset.range 9,
      ‖D (k+1) n‖*(S:ℝ)≤(((r88_boxA.getD i.val []).getD n 0*((n:ℤ)-4).natAbs^(k+1):ℕ):ℝ))
    (hA : ∀ j∈Finset.range 4, ‖A (j+1)‖*(S:ℝ)≤((r88_boxA.getD i.val []).getD (j+5) 0:ℝ))
    (he : e≤91/1000)
    (hx : x≤finiteMajor U D A e) : x < (81/100:ℝ) := by
  let e' : ℝ := e-14/1000
  have he' : e'*(S:ℝ)≤77000000 := by
    dsimp [e']
    norm_num [S]
    linarith only [he]
  have hshift : finiteMajor U D A e = finiteMajor U D A e'+14/1000 := by
    unfold finiteMajor baseMajor
    dsimp [e']
    ring
  have hh := r48_finite_majorization (boxU.getD i.val []) (r88_boxA.getD i.val [])
    U D A e' hU hD hA he'
  have hu : (upper (boxU.getD i.val []) (r88_boxA.getD i.val []):ℝ)≤789012636 := by
    exact_mod_cast r88_box_max i
  have hcap := hh.trans hu
  rw [show (S:ℝ)=(1000000000:ℝ) by norm_num [S]] at hcap
  rw [hshift] at hx
  linarith only [hcap,hx]

end
end Goldberg.ShortG1

#print axioms Goldberg.ShortG1.r88_box0
#print axioms Goldberg.ShortG1.r88_box1
#print axioms Goldberg.ShortG1.r88_box2
#print axioms Goldberg.ShortG1.r88_box3
#print axioms Goldberg.ShortG1.r88_box_max
#print axioms Goldberg.ShortG1.r88_corrected_four_box

namespace Goldberg
open Metric Set Filter
noncomputable section

/-- The conservative corrected .81 bound is still sufficient for the actual unmarked critical point. -/
theorem r88_g1_actual_critical (c : Configuration) (hc : G1 c)
    (hm : c.zeroMass=2) (r : ℝ) (hr : c.Encloses r)
    (hr0 : r<(51/2000:ℝ))
    (hFourier : ∀ a b : ℂ, ∀ H : ℂ → ℂ,
      a∈c.zeros → b∈c.zeros → a≠b →
      DifferentiableOn ℂ H disk → (∀ z∈disk,H z≠0) →
      (∀ z∈disk,c.f z=(z-a)*(z-b)*H z) →
      ∀ z, ‖z‖≤(51/2000:ℝ) →
        (51/2000:ℝ)*‖deriv H z/H z‖<(81/100:ℝ)) :
    ∃ a b : ℂ, a∈c.zeros ∧ b∈c.zeros ∧ a≠b ∧
      ∃ H : ℂ → ℂ, DifferentiableOn ℂ H disk ∧
        (∀ z∈disk,H z≠0) ∧ (∀ z∈disk,c.f z=(z-a)*(z-b)*H z) ∧
        ∃ d : ℂ, ‖d‖<(51/2000:ℝ) ∧ deriv c.f d=0 ∧
          d∉c.zeros ∧ d∉c.ones := by
  obtain ⟨a,b,ha,hb,hab,H,hHd,hH0,hfac⟩ := r52_g1_factor c hc hm
  obtain ⟨hz,ho⟩ := r52_g1_simple c hc
  let R : ℝ := (r+51/2000)/2
  have hrnon := c.encloses_nonnegative hr
  have hR : 0<R := by dsimp [R]; linarith
  have hrR : r<R := by dsimp [R]; linarith
  have hR0 : R<(51/2000:ℝ) := by dsimp [R]; linarith
  have hR1 : R<1 := by linarith
  have hbound (z : ℂ) (hz : z∈sphere (0:ℂ) R) :
      R*‖deriv H z/H z‖<1 := by
    have hn : ‖z‖=R := by simpa [mem_sphere,dist_zero_right] using hz
    have hf := hFourier a b H ha hb hab hHd hH0 hfac z (hn.le.trans hR0.le)
    have hmul := mul_le_mul_of_nonneg_right hR0.le (norm_nonneg (deriv H z/H z))
    linarith only [hf,hmul]
  obtain ⟨d,hd,hcrit,hdz,hdo⟩ := r43_critical_unmarked c H a b R
    hR hR1 ((hr.1 a ha).trans_lt hrR) ((hr.1 b hb).trans_lt hrR)
    hHd hH0 hfac hbound hz ho
  have hdR : ‖d‖<R := by simpa [mem_ball,dist_zero_right] using hd
  exact ⟨a,b,ha,hb,hab,H,hHd,hH0,hfac,d,hdR.trans hR0,hcrit,hdz,hdo⟩


/-- The gap .81 < .99 leaves the actual stationary contradiction unchanged. -/
theorem r88_g1_actual_contradiction (c : Configuration) (H : ℂ → ℂ)
    (a b d : ℂ) (r : ℝ) (hr : r≤51/2000)
    (hd : d∈disk) (ha : a∈c.zeros) (hb : b∈c.zeros) (hnot : d∉c.zeros)
    (hH : DifferentiableOn ℂ H disk) (hH0 : ∀ z∈disk,H z≠0)
    (hfac : ∀ z∈disk,c.f z=(z-a)*(z-b)*H z)
    (hc : deriv c.f d=0)
    (hstat : (99/100:ℝ)<r*‖1/(d-a)+1/(d-b)‖)
    (hFourier : (51/2000:ℝ)*‖deriv H d/H d‖<(81/100:ℝ)) : False := by
  have he := r64_actual_critical_log c H a b d hd ha hb hnot hH hH0 hfac hc
  have hn : ‖deriv H d/H d‖=‖1/(d-a)+1/(d-b)‖ := by
    rw [he,norm_neg]
  rw [← hn] at hstat
  have hmul := mul_le_mul_of_nonneg_right hr (norm_nonneg (deriv H d/H d))
  linarith only [hstat,hFourier,hmul]

end
end Goldberg

#print axioms Goldberg.r88_g1_actual_critical
#print axioms Goldberg.r88_g1_actual_contradiction
