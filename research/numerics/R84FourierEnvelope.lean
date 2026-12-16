import ResidualFourier

namespace NoWanderingDomains
open Complex Set MeasureTheory
open scoped ComplexConjugate BigOperators
noncomputable section

/-- A real-valued integrand has conjugate Fourier coefficients.
No reflection or absolute convergence premise is needed. -/
theorem r84_real_coeff_neg (U : ℝ → ℝ) (n : ℤ) :
    conj (r55_coeff (fun x => (U x:ℂ)) (-n)) =
      r55_coeff (fun x => (U x:ℂ)) n := by
  unfold r55_coeff
  rw [← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro x hx
  change conj ((U x:ℂ)*r55_phase (-n) x)=(U x:ℂ)*r55_phase n x
  rw [map_mul,Complex.conj_ofReal,r55_phase_conj]

/-- Inner-line envelope directly from the actual two-height equations.
The outer-line bound is a bound on the actual continuous real log,
not a bound on supplied Fourier coefficients. -/
theorem r84_inner_positive {h : ℝ} (hh : 0<h) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hp : ∀ z∈goldberg_horizStrip h,g (z+1)=g z)
    (U : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (hrel : ∀ x y : ℝ, -h<y → y<h →
      (g ((x:ℂ)+(y:ℂ)*Complex.I)).re=U x y+c y)
    (Y y C M q0 qa : ℝ) (hy : 0<y) (hyY : y<Y) (hY : Y<h)
    (hC : 0≤C) (hM : 0≤M) (hq0 : 0≤q0) (hq01 : q0<1)
    (hqa : 0≤qa)
    (houter : Real.exp (-(2*Real.pi)*Y)≤q0)
    (hratio : Real.exp (-(2*Real.pi)*(Y-y))≤qa)
    (hbudget : 2*C≤M*(1-q0^2))
    (hplus : ∀ x∈Icc (0:ℝ) 1, |U x Y|≤C)
    (hminus : ∀ x∈Icc (0:ℝ) 1, |U x (-Y)|≤C)
    (n : ℕ) (hn : 0<n) :
    ‖r55_coeff (fun x => (U x y:ℂ)) (n:ℤ)‖≤M*qa^n ∧
    ‖r55_coeff (fun x => (U x (-y):ℂ)) (n:ℤ)‖≤M*qa^n := by
  let Q := Real.exp (-(2*Real.pi)*(n:ℝ)*Y)
  let q := Real.exp (-(2*Real.pi)*(n:ℝ)*y)
  let A := r55_coeff (fun x => g (x:ℂ)) (n:ℤ)
  let B := r55_coeff (fun x => g (x:ℂ)) (-(n:ℤ))
  let P := r55_coeff (fun x => (U x y:ℂ)) (n:ℤ)
  let N := r55_coeff (fun x => (U x (-y):ℂ)) (n:ℤ)
  have hnR : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hY0 : 0<Y := hy.trans hyY
  have hQpos : 0<Q := Real.exp_pos _
  have hqpos : 0<q := Real.exp_pos _
  have hq1 : q≤1 := by
    dsimp [q]
    apply Real.exp_le_one_iff.mpr
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hnR.le) hy.le)
  have hQ0 : Q≤q0 := by
    apply le_trans (Real.exp_le_exp.mpr ?_) houter
    dsimp [Q]
    have h := mul_nonneg (show 0≤2*Real.pi*Y by positivity) (sub_nonneg.mpr hn1)
    nlinarith only [h]
  have hQ1 : Q<1 := hQ0.trans_lt hq01
  have hQsq : Q^2≤q0^2 := pow_le_pow_left₀ hQpos.le hQ0 2
  have hden : 0<1-Q^2 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hQ1 hQpos.le (n := 2) (by decide))
  have hbig : 2*C*Q/(1-Q^2)≤M*Q := by
    apply (div_le_iff₀ hden).2
    have h0 := mul_le_mul_of_nonneg_left (sub_le_sub_left hQsq 1) hM
    have h1 := mul_le_mul_of_nonneg_right (hbudget.trans h0) hQpos.le
    nlinarith only [h1]
  have hdcy := r70_target_decay hh g hd hp U c hrel (n:ℤ)
    (by exact_mod_cast hn) Y C hY0 hY hC hplus hminus
  change ‖A‖≤2*C*Q/(1-Q^2) ∧ ‖B‖≤2*C*Q/(1-Q^2) at hdcy
  have hA := hdcy.1.trans hbig
  have hB := hdcy.2.trans hbig
  have he := r70_target_height hh g hd hp U c hrel (n:ℤ)
    (by exact_mod_cast hn) y hy (hyY.trans hY)
  change (q:ℂ)^2*A+conj B=2*(q:ℂ)*P ∧
    A+(q:ℂ)^2*conj B=2*(q:ℂ)*N at he
  have hqn : ‖(q:ℂ)‖=q := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hqpos]
  have htwo : ‖(2:ℂ)‖=2 := by norm_num
  have hqs : q^2≤1 := by
    simpa using pow_le_pow_left₀ hqpos.le hq1 2
  have hs : q^2*(M*Q)≤M*Q := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hqs
      (show 0≤M*Q by positivity)
  have hP : q*‖P‖≤M*Q := by
    have ht := norm_add_le ((q:ℂ)^2*A) (conj B)
    rw [he.1] at ht
    simp only [norm_mul,norm_pow,htwo,hqn,Complex.norm_conj] at ht
    have ha := mul_le_mul_of_nonneg_left hA (sq_nonneg q)
    linarith only [ht,ha,hB,hs]
  have hN : q*‖N‖≤M*Q := by
    have ht := norm_add_le A ((q:ℂ)^2*conj B)
    rw [he.2] at ht
    simp only [norm_mul,norm_pow,htwo,hqn,Complex.norm_conj] at ht
    have hb := mul_le_mul_of_nonneg_left hB (sq_nonneg q)
    linarith only [ht,hb,hA,hs]
  have hrat : Q/q≤qa^n := by
    calc
      Q/q = (Real.exp (-(2*Real.pi)*(Y-y)))^n := by
        dsimp [Q,q]
        rw [← Real.exp_sub,← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ qa^n := pow_le_pow_left₀ (Real.exp_pos _).le hratio n
  have hfinish (Z : ℂ) (hz : q*‖Z‖≤M*Q) : ‖Z‖≤M*qa^n := by
    calc
      ‖Z‖ ≤ (M*Q)/q := (le_div_iff₀ hqpos).2 (by simpa [mul_comm] using hz)
      _ = M*(Q/q) := by ring
      _ ≤ M*qa^n := mul_le_mul_of_nonneg_left hrat hM
  exact ⟨hfinish P hP,hfinish N hN⟩

/-- All signed nonzero integer modes of the actual sampling lines. -/
theorem r84_inner_envelope {h : ℝ} (hh : 0<h) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hp : ∀ z∈goldberg_horizStrip h,g (z+1)=g z)
    (U : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (hrel : ∀ x y : ℝ, -h<y → y<h →
      (g ((x:ℂ)+(y:ℂ)*Complex.I)).re=U x y+c y)
    (Y C M q0 qa : ℝ) (hyY : (1/20:ℝ)<Y) (hY : Y<h)
    (hC : 0≤C) (hM : 0≤M) (hq0 : 0≤q0) (hq01 : q0<1)
    (hqa : 0≤qa)
    (houter : Real.exp (-(2*Real.pi)*Y)≤q0)
    (hratio : Real.exp (-(2*Real.pi)*(Y-1/20))≤qa)
    (hbudget : 2*C≤M*(1-q0^2))
    (hplus : ∀ x∈Icc (0:ℝ) 1, |U x Y|≤C)
    (hminus : ∀ x∈Icc (0:ℝ) 1, |U x (-Y)|≤C) :
    ∀ s j, j≠0 →
      ‖r55_coeff (fun x => (U x (r79_y s):ℂ)) j‖≤M*qa^j.natAbs := by
  have hpos (n : ℕ) (hn : 0<n) :=
    r84_inner_positive hh g hd hp U c hrel Y (1/20) C M q0 qa
      (by norm_num) hyY hY hC hM hq0 hq01 hqa houter hratio hbudget
      hplus hminus n hn
  intro s j hj
  cases j with
  | ofNat n =>
    have hn : 0<n := by omega
    cases s
    · simpa [r79_y] using (hpos n hn).1
    · simpa [r79_y] using (hpos n hn).2
  | negSucc n =>
    have hn : 0<n+1 := by omega
    have he := r84_real_coeff_neg (fun x => U x (r79_y s)) ((n+1:ℕ):ℤ)
    have hnorm := congrArg (fun z : ℂ => ‖z‖) he
    rw [Complex.norm_conj] at hnorm
    have hj' : Int.negSucc n = -((n+1:ℕ):ℤ) := by omega
    rw [hj',hnorm]
    cases s
    · simpa [r79_y] using (hpos (n+1) hn).1
    · simpa [r79_y] using (hpos (n+1) hn).2

/-- Closed exponential upper bounds via a finite positive Taylor sum.
The comparison uses rational arithmetic and pi > 3.14. -/
theorem r84_exp_neg_bound (a q : ℝ) (ha : 0≤a) (hq : 0<q)
    (hs : 1≤q*(∑ i∈Finset.range 10,a^i/(Nat.factorial i:ℝ))) :
    Real.exp (-a)≤q := by
  have ht := Real.sum_le_exp_of_nonneg ha 9
  have ht' : (∑ i∈Finset.range 10,a^i/(Nat.factorial i:ℝ))≤Real.exp a := by
    simpa using ht
  have h := hs.trans (mul_le_mul_of_nonneg_left ht' hq.le)
  rw [Real.exp_neg,← one_div]
  exact (div_le_iff₀ (Real.exp_pos a)).2 (by simpa [mul_comm] using h)

theorem r84_scalar21 :
    Real.exp (-(2*Real.pi)*(2/5))≤(83/1000:ℝ) ∧
    Real.exp (-(2*Real.pi)*(2/5-1/20))≤(113/1000:ℝ) := by
  constructor
  · apply le_trans (Real.exp_le_exp.mpr (show -(2*Real.pi)*(2/5)≤ -(314/125:ℝ) by linarith [Real.pi_gt_d2]))
    exact r84_exp_neg_bound _ _ (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ,Nat.factorial])
  · apply le_trans (Real.exp_le_exp.mpr (show -(2*Real.pi)*(2/5-1/20)≤ -(1099/500:ℝ) by linarith [Real.pi_gt_d2]))
    exact r84_exp_neg_bound _ _ (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ,Nat.factorial])

theorem r84_scalar32 :
    Real.exp (-(2*Real.pi)*(1/4))≤(21/100:ℝ) ∧
    Real.exp (-(2*Real.pi)*(1/4-1/20))≤(29/100:ℝ) := by
  constructor
  · apply le_trans (Real.exp_le_exp.mpr (show -(2*Real.pi)*(1/4)≤ -(157/100:ℝ) by linarith [Real.pi_gt_d2]))
    exact r84_exp_neg_bound _ _ (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ,Nat.factorial])
  · apply le_trans (Real.exp_le_exp.mpr (show -(2*Real.pi)*(1/4-1/20)≤ -(157/125:ℝ) by linarith [Real.pi_gt_d2]))
    exact r84_exp_neg_bound _ _ (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ,Nat.factorial])

namespace R79Profile21

/-- Actual coefficient boxes from continuous outer-line bounds only.
This removes the Fourier-envelope hypothesis of R79, but still requires
the actual geometric outer-line and strip-height inequalities. -/
theorem r84_boxes_from_lines (hY : (2/5:ℝ)<r66_H21)
    (hplus : ∀ x∈Icc (0:ℝ) 1, |U x (2/5)|≤700)
    (hminus : ∀ x∈Icc (0:ℝ) 1, |U x (-(2/5))|≤700) :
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
      (g ((x:ℂ)+(y:ℂ)*Complex.I)).re=U x y+(2*Real.pi*(k:ℝ))*y := by
    have hh := hreal (r79_line x y) (r79_line_mem x y hy0 hy1)
    simpa only [U,r79_line,r79_line_im,Complex.add_im,Complex.mul_im,
      Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,add_zero,zero_add,mul_one] using hh
  have hEnv := r84_inner_envelope hH g hd hp U (fun y => (2*Real.pi*(k:ℝ))*y) hr
    (2/5) 700 1500 (83/1000) (113/1000) (by norm_num) hY
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    r84_scalar21.1 r84_scalar21.2 (by norm_num) hplus hminus
  exact actual_boxes (by linarith) hEnv

end R79Profile21

namespace R79Profile32

/-- Actual coefficient boxes from continuous outer-line bounds only.
This removes the Fourier-envelope hypothesis of R79, but still requires
the actual geometric outer-line and strip-height inequalities. -/
theorem r84_boxes_from_lines (hY : (1/4:ℝ)<r64_H31)
    (hplus : ∀ x∈Icc (0:ℝ) 1, |U x (1/4)|≤300)
    (hminus : ∀ x∈Icc (0:ℝ) 1, |U x (-(1/4))|≤300) :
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
      (g ((x:ℂ)+(y:ℂ)*Complex.I)).re=U x y+(2*Real.pi*(k:ℝ))*y := by
    have hh := hreal (r79_line x y) (r79_line_mem x y hy0 hy1)
    simpa only [U,r79_line,r79_line_im,Complex.add_im,Complex.mul_im,
      Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,add_zero,zero_add,mul_one] using hh
  have hEnv := r84_inner_envelope hH g hd hp U (fun y => (2*Real.pi*(k:ℝ))*y) hr
    (1/4) 300 640 (21/100) (29/100) (by norm_num) hY
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    r84_scalar32.1 r84_scalar32.2 (by norm_num) hplus hminus
  exact actual_boxes (by linarith) hEnv

end R79Profile32

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r84_real_coeff_neg
#print axioms NoWanderingDomains.r84_inner_positive
#print axioms NoWanderingDomains.r84_inner_envelope
#print axioms NoWanderingDomains.r84_exp_neg_bound
#print axioms NoWanderingDomains.r84_scalar21
#print axioms NoWanderingDomains.r84_scalar32
#print axioms NoWanderingDomains.R79Profile21.r84_boxes_from_lines
#print axioms NoWanderingDomains.R79Profile32.r84_boxes_from_lines
