import R84AxisEnvelope
import FourierReconstruction

namespace NoWanderingDomains
open Complex Set MeasureTheory
open scoped BigOperators ComplexConjugate
noncomputable section

/-- The exponential identity fixes the real part of any returned
periodic logarithm; no branch matching hypothesis is required. -/
theorem r85_log_real_part {h : ℝ} (g P : ℂ → ℂ) (k : ℤ)
    (hex : ∀ z∈goldberg_horizStrip h,
      Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=P z)
    (x y : ℝ) (hy0 : -h<y) (hy1 : y<h) :
    (g (r79_line x y)).re=Real.log ‖P (r79_line x y)‖+2*Real.pi*(k:ℝ)*y := by
  have he := hex (r79_line x y) (r79_line_mem x y hy0 hy1)
  have hn := congrArg (fun z : ℂ => Real.log ‖z‖) he
  rw [Complex.norm_exp,Real.log_exp] at hn
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
    Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,mul_zero,sub_zero,zero_add,add_zero,zero_sub,mul_one,r79_line_im] at hn
  linarith

/-- Central coefficient tails with the original certificate budget.
The bound is uniform for all nonzero signed modes, not only the
33 coefficient intervals of the finite DFT. -/
theorem r85_central_decay {h : ℝ} (hh : 0<h) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hp : ∀ z∈goldberg_horizStrip h,g (z+1)=g z)
    (U : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (hrel : ∀ x y : ℝ,-h<y → y<h →
      (g ((x:ℂ)+(y:ℂ)*Complex.I)).re=U x y+c y)
    (Y C M q0 : ℝ) (hY0 : 0<Y) (hY : Y<h)
    (hC : 0≤C) (hM : 0≤M) (hq0 : 0≤q0) (hq1 : q0<1)
    (he : Real.exp (-(2*Real.pi)*Y)≤q0)
    (hbudget : 2*C≤M*(1-q0^2))
    (hplus : ∀ x∈Icc (0:ℝ) 1, |U x Y|≤C)
    (hminus : ∀ x∈Icc (0:ℝ) 1, |U x (-Y)|≤C) :
    ∀ j : ℤ,j≠0 → ‖r55_coeff (fun x => g (x:ℂ)) j‖≤M*q0^j.natAbs := by
  have hpos (n : ℕ) (hn : 0<n) :
      ‖r55_coeff (fun x => g (x:ℂ)) (n:ℤ)‖≤M*q0^n ∧
      ‖r55_coeff (fun x => g (x:ℂ)) (-(n:ℤ))‖≤M*q0^n := by
    let Q := Real.exp (-(2*Real.pi)*(n:ℝ)*Y)
    have hQpos : 0<Q := Real.exp_pos _
    have hQpow : Q≤q0^n := by
      have hEq : Q=(Real.exp (-(2*Real.pi)*Y))^n := by
        dsimp [Q]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hEq]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he n
    have hn1 : (1:ℝ)≤(n:ℝ) := by
      have hnat : 1≤n := hn
      exact_mod_cast hnat
    have hQ0 : Q≤q0 := by
      apply le_trans (Real.exp_le_exp.mpr ?_) he
      dsimp [Q]
      have h := mul_nonneg (show 0≤2*Real.pi*Y by positivity) (sub_nonneg.mpr hn1)
      nlinarith only [h]
    have hden : 0<1-Q^2 := sub_pos.mpr
      (by simpa using pow_lt_pow_left₀ (hQ0.trans_lt hq1) hQpos.le (n := 2) (by decide))
    have hQsq := pow_le_pow_left₀ hQpos.le hQ0 2
    have hB : 2*C*Q/(1-Q^2)≤M*Q := by
      apply (div_le_iff₀ hden).2
      have hb := hbudget.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hQsq 1) hM)
      have hh := mul_le_mul_of_nonneg_right hb hQpos.le
      nlinarith only [hh]
    have hdcy := r70_target_decay hh g hd hp U c hrel (n:ℤ)
      (by exact_mod_cast hn) Y C hY0 hY hC hplus hminus
    simp only [Int.cast_natCast] at hdcy
    change ‖r55_coeff (fun x => g (x:ℂ)) (n:ℤ)‖≤2*C*Q/(1-Q^2) ∧
      ‖r55_coeff (fun x => g (x:ℂ)) (-(n:ℤ))‖≤2*C*Q/(1-Q^2) at hdcy
    have hf := hB.trans (mul_le_mul_of_nonneg_left hQpow hM)
    exact ⟨hdcy.1.trans hf,hdcy.2.trans hf⟩
  intro j hj
  cases j with
  | ofNat n =>
    have hn : 0<n := by omega
    simpa using (hpos n hn).1
  | negSucc n =>
    have hEq : Int.negSucc n= -((n+1:ℕ):ℤ) := by omega
    simpa only [hEq,Int.natAbs_neg,Int.natAbs_natCast] using (hpos (n+1) (by omega)).2

/-- At these original tail rates, the downstream numerical
certificate is unchanged: .082 and .208, not .083 and .21. -/
theorem r85_original_tail_rates :
    Real.exp (-(2*Real.pi)*(2/5))≤(82/1000:ℝ) ∧
    Real.exp (-(2*Real.pi)*(1/4))≤(208/1000:ℝ) := by
  constructor
  · apply le_trans (Real.exp_le_exp.mpr
      (show -(2*Real.pi)*(2/5)≤ -(314/125:ℝ) by linarith [Real.pi_gt_d2]))
    exact r84_exp_neg_bound _ _ (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ,Nat.factorial])
  · apply le_trans (Real.exp_le_exp.mpr
      (show -(2*Real.pi)*(1/4)≤ -(15705/10000:ℝ) by linarith [Real.pi_gt_d4]))
    exact r84_exp_neg_bound _ _ (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ,Nat.factorial])

namespace R79Profile21

/-- One and the same genuine target logarithm has the checked finite
coefficient boxes, the original all-mode central envelope, and real
nonzero coefficients. No separate unidentified logarithm is used. -/
theorem r85_actual_full_boxes :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip r66_H21) ∧
      (∀ z∈goldberg_horizStrip r66_H21,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip r66_H21,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (r66_T21 z)) ∧
      ((DFT65_21.lowerQ false 0:ℝ)≤r79_A g false 0 ∧ r79_A g false 0≤(DFT65_21.upperQ false 0:ℝ)) ∧
      (∀ s n, 0<n → n≤16 →
        (DFT65_21.lowerQ s n:ℝ)≤r79_A g s n ∧ r79_A g s n≤(DFT65_21.upperQ s n:ℝ)) ∧
      (∀ j : ℤ,j≠0 → ‖r55_coeff (fun x => g (x:ℂ)) j‖≤1500*(82/1000:ℝ)^j.natAbs) ∧
      (∀ j : ℤ,j≠0 → (r55_coeff (fun x => g (x:ℂ)) j).im=0) := by
  obtain ⟨hY,hplus,hminus⟩ := r84_outer_lines
  obtain ⟨k,g,hd,hp,hex,hzero,hboxes⟩ := r84_actual_boxes
  have hH : 0<r66_H21 := by linarith
  have hr (x y : ℝ) (hy0 : -r66_H21<y) (hy1 : y<r66_H21) :
      (g ((x:ℂ)+(y:ℂ)*Complex.I)).re=U x y+(2*Real.pi*(k:ℝ))*y := by
    exact r85_log_real_part g (fun z => modularLambdaH (r66_T21 z)) k hex x y hy0 hy1
  have hs (x y : ℝ) (hy0 : -r66_H21<y) (hy1 : y<r66_H21) : U (1-x) y=U x y :=
    r79_log_reflection_period g U (2*Real.pi*(k:ℝ)) hp hr reflected x y hy0 hy1
  have htail := r85_central_decay hH g hd hp U (fun y => (2*Real.pi*(k:ℝ))*y) hr
    (2/5) 700 1500 (82/1000) (by norm_num) hY
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    r85_original_tail_rates.1 (by norm_num) hplus hminus
  refine ⟨k,g,hd,hp,hex,hzero,hboxes,htail,?_⟩
  intro j hj
  rcases lt_or_gt_of_ne hj with hneg|hpos
  · have hi := r77_actual_inverse hH g hd hp U (fun y => (2*Real.pi*(k:ℝ))*y)
      hr hs (-j) (by omega) (2/5) (by norm_num) hY
    simpa using hi.2.1
  · exact (r77_actual_inverse hH g hd hp U (fun y => (2*Real.pi*(k:ℝ))*y)
      hr hs j hpos (2/5) (by norm_num) hY).1

end R79Profile21

namespace R79Profile32

/-- One and the same genuine target logarithm has the checked finite
coefficient boxes, the original all-mode central envelope, and real
nonzero coefficients. No separate unidentified logarithm is used. -/
theorem r85_actual_full_boxes :
    ∃ k : ℤ, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (goldberg_horizStrip r64_H31) ∧
      (∀ z∈goldberg_horizStrip r64_H31,g (z+1)=g z) ∧
      (∀ z∈goldberg_horizStrip r64_H31,
        Complex.exp (g z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*z)=modularLambdaH (r66_T32 z)) ∧
      ((DFT65_32.lowerQ false 0:ℝ)≤r79_A g false 0 ∧ r79_A g false 0≤(DFT65_32.upperQ false 0:ℝ)) ∧
      (∀ s n, 0<n → n≤16 →
        (DFT65_32.lowerQ s n:ℝ)≤r79_A g s n ∧ r79_A g s n≤(DFT65_32.upperQ s n:ℝ)) ∧
      (∀ j : ℤ,j≠0 → ‖r55_coeff (fun x => g (x:ℂ)) j‖≤640*(208/1000:ℝ)^j.natAbs) ∧
      (∀ j : ℤ,j≠0 → (r55_coeff (fun x => g (x:ℂ)) j).im=0) := by
  obtain ⟨hY,hplus,hminus⟩ := r84_outer_lines
  obtain ⟨k,g,hd,hp,hex,hzero,hboxes⟩ := r84_actual_boxes
  have hH : 0<r64_H31 := by linarith
  have hr (x y : ℝ) (hy0 : -r64_H31<y) (hy1 : y<r64_H31) :
      (g ((x:ℂ)+(y:ℂ)*Complex.I)).re=U x y+(2*Real.pi*(k:ℝ))*y := by
    exact r85_log_real_part g (fun z => modularLambdaH (r66_T32 z)) k hex x y hy0 hy1
  have hs (x y : ℝ) (hy0 : -r64_H31<y) (hy1 : y<r64_H31) : U (1-x) y=U x y :=
    r79_log_reflection_period g U (2*Real.pi*(k:ℝ)) hp hr reflected x y hy0 hy1
  have htail := r85_central_decay hH g hd hp U (fun y => (2*Real.pi*(k:ℝ))*y) hr
    (1/4) 300 640 (208/1000) (by norm_num) hY
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    r85_original_tail_rates.2 (by norm_num) hplus hminus
  refine ⟨k,g,hd,hp,hex,hzero,hboxes,htail,?_⟩
  intro j hj
  rcases lt_or_gt_of_ne hj with hneg|hpos
  · have hi := r77_actual_inverse hH g hd hp U (fun y => (2*Real.pi*(k:ℝ))*y)
      hr hs (-j) (by omega) (1/4) (by norm_num) hY
    simpa using hi.2.1
  · exact (r77_actual_inverse hH g hd hp U (fun y => (2*Real.pi*(k:ℝ))*y)
      hr hs j hpos (1/4) (by norm_num) hY).1

end R79Profile32

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r85_log_real_part
#print axioms NoWanderingDomains.r85_central_decay
#print axioms NoWanderingDomains.r85_original_tail_rates
#print axioms NoWanderingDomains.R79Profile21.r85_actual_full_boxes
#print axioms NoWanderingDomains.R79Profile32.r85_actual_full_boxes
