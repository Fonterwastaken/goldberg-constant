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
