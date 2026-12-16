import ActualHalfGrid
import FixedModularAxis
import DFT65_21
import DFT65_32

namespace NoWanderingDomains
open Complex Set MeasureTheory
open scoped ComplexConjugate BigOperators
noncomputable section

def r79_line (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I
def r79_y (s : Bool) : ℝ := if s then -1/20 else 1/20
def r79_signed (s : Bool) (n : ℕ) : ℤ := if s then -(n:ℤ) else (n:ℤ)
def r79_A (g : ℂ → ℂ) (s : Bool) (n : ℕ) : ℝ :=
  (r55_coeff (fun x => g (x:ℂ)) (r79_signed s n)).re

theorem r79_line_im (x y : ℝ) : (r79_line x y).im=y := by
  simp [r79_line,Complex.add_im,Complex.mul_im]

theorem r79_line_mem {h : ℝ} (x y : ℝ) (hy0 : -h<y) (hy1 : y<h) :
    r79_line x y∈goldberg_horizStrip h := by
  change -h<(r79_line x y).im ∧ (r79_line x y).im<h
  rw [r79_line_im]
  exact ⟨hy0,hy1⟩

theorem r79_log_reflection_period {h : ℝ} (g : ℂ → ℂ) (U : ℝ → ℝ → ℝ)
    (k : ℝ) (hp : ∀ z∈goldberg_horizStrip h,g (z+1)=g z)
    (hr : ∀ x y, -h<y → y<h → (g (r79_line x y)).re=U x y+k*y)
    (hs : ∀ x y, -h<y → y<h → U (-x) y=U x y)
    (x y : ℝ) (hy0 : -h<y) (hy1 : y<h) :
    U (1-x) y=U x y := by
  have he : r79_line (1-x) y=r79_line (-x) y+1 := by
    unfold r79_line
    push_cast
    ring
  have h := hp (r79_line (-x) y) (r79_line_mem _ _ hy0 hy1)
  rw [← he] at h
  have h' := congrArg Complex.re h
  rw [hr (1-x) y hy0 hy1,hr (-x) y hy0 hy1,hs x y hy0 hy1] at h'
  linarith

theorem r79_actual_line_continuous {h : ℝ} (g : ℂ → ℂ) (U : ℝ → ℝ → ℝ)
    (k y : ℝ) (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hr : ∀ x y, -h<y → y<h → (g (r79_line x y)).re=U x y+k*y)
    (hy0 : -h<y) (hy1 : y<h) : Continuous (fun x => U x y) := by
  have he : (fun x => U x y)=fun x : ℝ => (g (r79_line x y)).re-k*y := by
    funext x
    rw [hr x y hy0 hy1]
    ring
  rw [he]
  exact (Complex.continuous_re.comp (r62_line_continuous g hd y hy0 hy1)).sub continuous_const

namespace R79Profile21

def U (x y : ℝ) : ℝ := Real.log ‖modularLambdaH (r66_T21 (r79_line x y))‖
def B (s : Bool) (n : ℕ) : ℝ :=
  (r55_coeff (fun x => (U x (r79_y s):ℂ)) (n:ℤ)).re

theorem sample_eq (s : Bool) (i : ℕ) : DFT65_21.sample s i=U ((i:ℝ)/32) (r79_y s) := by
  rfl

theorem reflected (x y : ℝ) (hy0 : -r66_H21<y) (hy1 : y<r66_H21) :
    U (-x) y=U x y := by
  have hz : |(r79_line x y).im|<r66_H21 := by
    rw [r79_line_im]
    exact abs_lt.mpr ⟨hy0,hy1⟩
  have he : r79_line (-x) y= -conj (r79_line x y) := by
    apply Complex.ext <;> simp [r79_line,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im] <;> ring
  unfold U
  rw [he]
  exact r66_T21_log_even _ hz

/-- Apply the exact signed DFT boxes to the genuine modular logarithm.
Only the geometric envelope on the two sampling lines remains an
explicit analytic input; no DFT identity, inversion, zero-mode or
branch-realness assumption occurs in this statement. -/
theorem actual_boxes (hheight : (1/20:ℝ)<r66_H21)
    (hEnv : ∀ s j, j≠0 →
      ‖r55_coeff (fun x => (U x (r79_y s):ℂ)) j‖≤1500*(113/1000:ℝ)^j.natAbs) :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip r66_H21) ∧
      (∀ z∈goldberg_horizStrip r66_H21,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip r66_H21,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (r66_T21 z)) ∧
      ((DFT65_21.lowerQ false 0:ℝ)≤r79_A g false 0 ∧ r79_A g false 0≤(DFT65_21.upperQ false 0:ℝ)) ∧
      (∀ s n, 0<n → n≤16 →
        (DFT65_21.lowerQ s n:ℝ)≤r79_A g s n ∧ r79_A g s n≤(DFT65_21.upperQ s n:ℝ)) := by
  obtain ⟨k,g,hd,hp,hex,hreal⟩ := r66_T21_log
  have hH : 0<r66_H21 := by linarith
  have hr (x y : ℝ) (hy0 : -r66_H21<y) (hy1 : y<r66_H21) :
      (g (r79_line x y)).re=U x y+(2*Real.pi*(k:ℝ))*y := by
    have h := hreal (r79_line x y) (r79_line_mem x y hy0 hy1)
    simpa only [U,r79_line_im] using h
  have hs (x y : ℝ) (hy0 : -r66_H21<y) (hy1 : y<r66_H21) :
      U (1-x) y=U x y :=
    r79_log_reflection_period g U (2*Real.pi*(k:ℝ)) hp hr reflected x y hy0 hy1
  have hy (s : Bool) : -r66_H21<r79_y s ∧ r79_y s<r66_H21 := by
    cases s <;> simp [r79_y] <;> linarith
  have hAlias : ∀ s n, n<17 → |B s n-DFT65_21.dft s n|≤DFT65_21.aliasBound := by
    intro s n hn
    obtain ⟨hy0,hy1⟩ := hy s
    have hc := r79_actual_line_continuous g U (2*Real.pi*(k:ℝ)) (r79_y s) hd hr hy0 hy1
    have hh := r79_actual_half_alias (fun x => U x (r79_y s)) hc
      (fun x => hs x (r79_y s) hy0 hy1) 1500 (113/1000) (by norm_num)
      (by norm_num) (by norm_num) (hEnv s) n (by omega)
    have hD : DFT65_21.dft s n=
        (∑ j∈Finset.range 17,(if j=0 ∨ j=16 then 1 else 2)*
          U ((j:ℝ)/32) (r79_y s)*Real.cos (Real.pi*((n*j:ℕ):ℝ)/16))/32 := by
      unfold DFT65_21.dft DFT65_21.weight
      simp only [sample_eq]
    rw [← hD] at hh
    simpa [B,DFT65_21.aliasBound] using hh
  have hInv : ∀ s n, 0<n → n≤16 →
      r79_A g s n=DFT65_21.inverse n (B s n) (B (!s) n) := by
    intro s n hn h16
    have hi := r77_actual_inverse hH g hd hp U (fun y => (2*Real.pi*(k:ℝ))*y)
      hr hs (n:ℤ) (by exact_mod_cast hn) (1/20) (by norm_num) hheight
    dsimp only at hi
    have hq : Real.exp (-(2*Real.pi)*((n:ℤ):ℝ)*(1/20))=DFT65_21.qR n := by
      unfold DFT65_21.qR
      congr 1
      push_cast
      ring
    rw [hq] at hi
    cases s
    · simpa [r79_A,r79_signed,B,r79_y,DFT65_21.inverse,r79_line] using hi.2.2.1
    · simpa [r79_A,r79_signed,B,r79_y,DFT65_21.inverse,r79_line] using hi.2.2.2
  have hZero : r79_A g false 0=(B false 0+B true 0)/2 := by
    have hh := r77_actual_zero_mode hH g hd hp U (2*Real.pi*(k:ℝ)) (1/20) hr (by norm_num) hheight
    simpa [r79_A,r79_signed,B,r79_y,r79_line] using hh
  have hh := DFT65_21.recover B (r79_A g) hAlias hInv hZero
  exact ⟨k,g,hd,hp,hex,hh.1,hh.2⟩

end R79Profile21

namespace R79Profile32

def U (x y : ℝ) : ℝ := Real.log ‖modularLambdaH (r66_T32 (r79_line x y))‖
def B (s : Bool) (n : ℕ) : ℝ :=
  (r55_coeff (fun x => (U x (r79_y s):ℂ)) (n:ℤ)).re

theorem sample_eq (s : Bool) (i : ℕ) : DFT65_32.sample s i=U ((i:ℝ)/32) (r79_y s) := by
  rfl

theorem reflected (x y : ℝ) (hy0 : -r64_H31<y) (hy1 : y<r64_H31) :
    U (-x) y=U x y := by
  have hz : |(r79_line x y).im|<r64_H31 := by
    rw [r79_line_im]
    exact abs_lt.mpr ⟨hy0,hy1⟩
  have he : r79_line (-x) y= -conj (r79_line x y) := by
    apply Complex.ext <;> simp [r79_line,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im] <;> ring
  unfold U
  rw [he]
  exact r66_T32_log_even _ hz

/-- Apply the exact signed DFT boxes to the genuine modular logarithm.
Only the geometric envelope on the two sampling lines remains an
explicit analytic input; no DFT identity, inversion, zero-mode or
branch-realness assumption occurs in this statement. -/
theorem actual_boxes (hheight : (1/20:ℝ)<r64_H31)
    (hEnv : ∀ s j, j≠0 →
      ‖r55_coeff (fun x => (U x (r79_y s):ℂ)) j‖≤640*(29/100:ℝ)^j.natAbs) :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip r64_H31) ∧
      (∀ z∈goldberg_horizStrip r64_H31,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip r64_H31,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (r66_T32 z)) ∧
      ((DFT65_32.lowerQ false 0:ℝ)≤r79_A g false 0 ∧ r79_A g false 0≤(DFT65_32.upperQ false 0:ℝ)) ∧
      (∀ s n, 0<n → n≤16 →
        (DFT65_32.lowerQ s n:ℝ)≤r79_A g s n ∧ r79_A g s n≤(DFT65_32.upperQ s n:ℝ)) := by
  obtain ⟨k,g,hd,hp,hex,hreal⟩ := r66_T32_log
  have hH : 0<r64_H31 := by linarith
  have hr (x y : ℝ) (hy0 : -r64_H31<y) (hy1 : y<r64_H31) :
      (g (r79_line x y)).re=U x y+(2*Real.pi*(k:ℝ))*y := by
    have h := hreal (r79_line x y) (r79_line_mem x y hy0 hy1)
    simpa only [U,r79_line_im] using h
  have hs (x y : ℝ) (hy0 : -r64_H31<y) (hy1 : y<r64_H31) :
      U (1-x) y=U x y :=
    r79_log_reflection_period g U (2*Real.pi*(k:ℝ)) hp hr reflected x y hy0 hy1
  have hy (s : Bool) : -r64_H31<r79_y s ∧ r79_y s<r64_H31 := by
    cases s <;> simp [r79_y] <;> linarith
  have hAlias : ∀ s n, n<17 → |B s n-DFT65_32.dft s n|≤DFT65_32.aliasBound := by
    intro s n hn
    obtain ⟨hy0,hy1⟩ := hy s
    have hc := r79_actual_line_continuous g U (2*Real.pi*(k:ℝ)) (r79_y s) hd hr hy0 hy1
    have hh := r79_actual_half_alias (fun x => U x (r79_y s)) hc
      (fun x => hs x (r79_y s) hy0 hy1) 640 (29/100) (by norm_num)
      (by norm_num) (by norm_num) (hEnv s) n (by omega)
    have hD : DFT65_32.dft s n=
        (∑ j∈Finset.range 17,(if j=0 ∨ j=16 then 1 else 2)*
          U ((j:ℝ)/32) (r79_y s)*Real.cos (Real.pi*((n*j:ℕ):ℝ)/16))/32 := by
      unfold DFT65_32.dft DFT65_32.weight
      simp only [sample_eq]
    rw [← hD] at hh
    simpa [B,DFT65_32.aliasBound] using hh
  have hInv : ∀ s n, 0<n → n≤16 →
      r79_A g s n=DFT65_32.inverse n (B s n) (B (!s) n) := by
    intro s n hn h16
    have hi := r77_actual_inverse hH g hd hp U (fun y => (2*Real.pi*(k:ℝ))*y)
      hr hs (n:ℤ) (by exact_mod_cast hn) (1/20) (by norm_num) hheight
    dsimp only at hi
    have hq : Real.exp (-(2*Real.pi)*((n:ℤ):ℝ)*(1/20))=DFT65_32.qR n := by
      unfold DFT65_32.qR
      congr 1
      push_cast
      ring
    rw [hq] at hi
    cases s
    · simpa [r79_A,r79_signed,B,r79_y,DFT65_32.inverse,r79_line] using hi.2.2.1
    · simpa [r79_A,r79_signed,B,r79_y,DFT65_32.inverse,r79_line] using hi.2.2.2
  have hZero : r79_A g false 0=(B false 0+B true 0)/2 := by
    have hh := r77_actual_zero_mode hH g hd hp U (2*Real.pi*(k:ℝ)) (1/20) hr (by norm_num) hheight
    simpa [r79_A,r79_signed,B,r79_y,r79_line] using hh
  have hh := DFT65_32.recover B (r79_A g) hAlias hInv hZero
  exact ⟨k,g,hd,hp,hex,hh.1,hh.2⟩

end R79Profile32

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r79_line_im
#print axioms NoWanderingDomains.r79_line_mem
#print axioms NoWanderingDomains.r79_log_reflection_period
#print axioms NoWanderingDomains.r79_actual_line_continuous
#print axioms NoWanderingDomains.R79Profile21.sample_eq
#print axioms NoWanderingDomains.R79Profile21.reflected
#print axioms NoWanderingDomains.R79Profile21.actual_boxes
#print axioms NoWanderingDomains.R79Profile32.sample_eq
#print axioms NoWanderingDomains.R79Profile32.reflected
#print axioms NoWanderingDomains.R79Profile32.actual_boxes
