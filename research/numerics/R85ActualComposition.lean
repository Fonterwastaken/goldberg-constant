import R85FullTarget
import R85SourceBridge

namespace NoWanderingDomains
open Complex Set MeasureTheory
open scoped BigOperators ComplexConjugate
noncomputable section

/-- The height factor is bounded by the exponential of the absolute
height for either signed mode. -/
theorem r85_height_factor (j : ℤ) (y : ℝ) :
    ‖Complex.exp (-(2*(Real.pi:ℂ))*(j:ℂ)*(y:ℂ))‖≤
      (Real.exp (2*Real.pi*|y|))^j.natAbs := by
  rw [Complex.norm_exp,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have he : |(j:ℝ)|=(j.natAbs:ℝ) := by
    cases j with
    | ofNat n => simp
    | negSucc n => simp [Int.cast_negSucc]
  have ha : -(j:ℝ)*y≤(j.natAbs:ℝ)*|y| := by
    calc
      _ ≤ |-(j:ℝ)*y| := le_abs_self _
      _ = _ := by rw [abs_mul,abs_neg,he]
  have hb := mul_le_mul_of_nonneg_left ha (show 0≤2*Real.pi by positivity)
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,sub_zero,
    zero_add,add_zero,neg_zero]
  linarith only [hb]

/-- Geometric central decay yields the actual Laurent series on every
line where the same envelope is summable. Integer translation extends
the reconstruction from [0,1) to the entire line. -/
theorem r85_actual_log_series {h : ℝ} (hh : 0<h) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hp : ∀ z∈goldberg_horizStrip h,g (z+1)=g z)
    (M q : ℝ) (hM : 0≤M) (hq : 0≤q)
    (hb : ∀ j : ℤ,j≠0 → ‖r55_coeff (fun x => g (x:ℂ)) j‖≤M*q^j.natAbs)
    (x y : ℝ) (hy0 : -h<y) (hy1 : y<h)
    (hdecay : q*Real.exp (2*Real.pi*|y|)<1) :
    HasSum (fun j : ℤ => r55_coeff (fun x => g (x:ℂ)) j*
      Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*r79_line x y))
      (g (r79_line x y)) := by
  let f : ℝ → ℂ := fun t => g (r79_line t y)
  have hf : Continuous f := r62_line_continuous g hd y hy0 hy1
  have hper : Function.Periodic f 1 := by
    intro t
    have he : r79_line (t+1) y=r79_line t y+1 := by
      unfold r79_line
      push_cast
      ring
    change g (r79_line (t+1) y)=g (r79_line t y)
    rw [he,hp _ (r79_line_mem t y hy0 hy1)]
  have hs : Summable (fun j : ℤ => ‖r55_coeff f j‖) := by
    apply r63_geometric_coeff _ M (q*Real.exp (2*Real.pi*|y|)) hM
      (mul_nonneg hq (Real.exp_pos _).le) hdecay
    intro j hj
    have he := r62_center_height hh g hd hp j y hy0 hy1
    change r55_coeff f j=_
      at he
    rw [he,norm_mul,mul_pow]
    have h := mul_le_mul (r85_height_factor j y) (hb j hj)
      (norm_nonneg _) (by positivity : 0≤(Real.exp (2*Real.pi*|y|))^j.natAbs)
    convert h using 1 <;> ring
  let x0 := x-(⌊x⌋:ℝ)
  have hx : x0∈Ico (0:ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr (Int.floor_le x)
    · have h := Int.lt_floor_add_one x
      dsimp [x0]
      linarith
  have hf0 : f x0=f x := by
    simpa [x0] using hper.sub_int_mul_eq (x := x) ⌊x⌋
  have hphase (j : ℤ) : r55_phase (-j) x0=r55_phase (-j) x := by
    unfold r55_phase
    dsimp [x0]
    have he : -((-j:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I)*((x-(⌊x⌋:ℝ):ℝ):ℂ) =
        -((-j:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(x:ℂ) +
        ((-(j*⌊x⌋):ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
      push_cast
      ring
    rw [he,Complex.exp_add,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,
      _root_.one_zpow,mul_one]
  have h01 : f 0=f 1 := by simpa using (hper 0).symm
  have H := r63_reconstruct f hf.continuousOn h01 hs x0 hx
  rw [hf0] at H
  simp_rw [hphase] at H
  have hterm (j : ℤ) : r55_coeff f j*r55_phase (-j) x=
      r55_coeff (fun x => g (x:ℂ)) j*
        Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*r79_line x y) := by
    have he := r62_center_height hh g hd hp j y hy0 hy1
    change r55_coeff f j=_ at he
    rw [he,r55_phase]
    rw [mul_comm (Complex.exp _) (r55_coeff _ j),mul_assoc,← Complex.exp_add]
    congr 1
    unfold r79_line
    push_cast
    ring_nf <;> simp [Complex.I_sq] <;> ring
  simpa only [hterm,f] using H

/-- Exact source logarithm expansion after actual normalized strip
composition. The source real mean may be arbitrary; no unproved
rotation normalization is needed for the identity. -/
theorem r85_composed_log_series {h : ℝ} (hh : 0<h) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hp : ∀ z∈goldberg_horizStrip h,g (z+1)=g z)
    (M q : ℝ) (hM : 0≤M) (hq : 0≤q)
    (hb : ∀ j : ℤ,j≠0 → ‖r55_coeff (fun x => g (x:ℂ)) j‖≤M*q^j.natAbs)
    (F u : ℂ → ℂ) (c w : ℂ)
    (hF : F w∈goldberg_horizStrip h)
    (hu : u w=(2*(Real.pi:ℂ)*Complex.I)*(F w-w-c))
    (hdecay : q*Real.exp (2*Real.pi*|(F w).im|)<1) :
    HasSum (fun j : ℤ => r55_coeff (fun x => g (x:ℂ)) j*
      (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*c)*
       Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*w)*
       Complex.exp ((j:ℂ)*u w))) (g (F w)) := by
  have he : r79_line (F w).re (F w).im=F w := by
    apply Complex.ext <;> simp [r79_line,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im]
  have hs := r85_actual_log_series hh g hd hp M q hM hq hb
    (F w).re (F w).im hF.1 hF.2 hdecay
  rw [he] at hs
  have ht (j : ℤ) :
      Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*F w)=
        Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*c)*
        Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*w)*
        Complex.exp ((j:ℂ)*u w) := by
    rw [← Complex.exp_add,← Complex.exp_add,hu]
    congr 1
    ring
  simpa only [ht] using hs

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r85_height_factor
#print axioms NoWanderingDomains.r85_actual_log_series
#print axioms NoWanderingDomains.r85_composed_log_series
