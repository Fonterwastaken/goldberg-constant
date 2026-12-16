import Goldberg.R88G1Table

namespace Goldberg.ShortG1
noncomputable section

/-- The exact L1 kernel replaces the square-summability estimate.
The R88 uniform error and polynomial bounds are retained. -/
theorem r90_kernel_budget :
    (533/1000:ℝ)*(159688/1000000)/(1-(159688/1000000:ℝ)^2)+
      18*(159688/1000000:ℝ)^7*(7-6*(159688/1000000))/(1-159688/1000000)^2
    < 878/10000 := by
  norm_num

/-- Reuse the R88 finite recurrence with the improved error budget;
this restores the strict original 4/5 interface with its corrected
outward rounded coefficient tables. -/
theorem r90_cauchy_four_box (i : Fin 4) (x e : ℝ)
    (U : ℤ → ℂ) (D : ℕ → ℕ → ℂ) (A : ℕ → ℂ)
    (hU : ∀ j, ‖U j‖*(S:ℝ)≤(getU (boxU.getD i.val []) j:ℝ))
    (hD : ∀ k∈Finset.range 8, ∀ n∈Finset.range 9,
      ‖D (k+1) n‖*(S:ℝ)≤(((r88_boxA.getD i.val []).getD n 0*((n:ℤ)-4).natAbs^(k+1):ℕ):ℝ))
    (hA : ∀ j∈Finset.range 4, ‖A (j+1)‖*(S:ℝ)≤((r88_boxA.getD i.val []).getD (j+5) 0:ℝ))
    (he : e≤878/10000)
    (hx : x≤finiteMajor U D A e) : x < (4/5:ℝ) := by
  let e' : ℝ := e-108/10000
  have he' : e'*(S:ℝ)≤77000000 := by
    dsimp [e']
    norm_num [S]
    linarith only [he]
  have hshift : finiteMajor U D A e = finiteMajor U D A e'+108/10000 := by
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

#print axioms Goldberg.ShortG1.r90_kernel_budget
#print axioms Goldberg.ShortG1.r90_cauchy_four_box
