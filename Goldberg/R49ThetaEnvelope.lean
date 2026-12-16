import Goldberg.R35ThetaTail

namespace Goldberg
noncomputable section

/-- Two-sided norm bound for an explicit perturbation of one. -/
theorem r49_norm_one_add (z : ℂ) (e : ℝ) (hz : ‖z‖ ≤ e) :
    1-e ≤ ‖1+z‖ ∧ ‖1+z‖ ≤ 1+e := by
  have h1 := norm_add_le (1:ℂ) z
  have h2 := norm_sub_le (1+z) z
  rw [add_sub_cancel_right,norm_one] at h2
  rw [norm_one] at h1
  constructor <;> linarith

def r49S2 (q : ℂ) : ℂ :=
  1+∑' n : ℕ, q^((n+1)*(n+2))

def r49S3 (q : ℂ) : ℂ :=
  1+∑' n : ℕ, (2:ℂ)*q^((n+1)^2)

/-- The fundamental-domain theta bounds follow from the previously
checked infinite geometric tail, not from numerical evaluation. -/
theorem r49_theta_small_q (q : ℂ) (hq : ‖q‖≤1/14) :
    (194/195:ℝ)≤‖r49S2 q‖ ∧ ‖r49S2 q‖≤196/195 ∧
    (11/13:ℝ)≤‖r49S3 q‖ ∧ ‖r49S3 q‖≤15/13 := by
  have h2 := (geometric_power_tail q (1/14) 1 2 2
    (fun n => (n+1)*(n+2)) (by norm_num) (by norm_num) hq
    (by norm_num) (by decide)
    (by intro n; nlinarith [Nat.zero_le n])).2
  have h3 := (geometric_power_tail q (1/14) 2 1 1
    (fun n => (n+1)^2) (by norm_num) (by norm_num) hq
    (by norm_num) (by decide)
    (by intro n; nlinarith [Nat.zero_le n])).2
  have h2' : ‖∑' n : ℕ, q^((n+1)*(n+2))‖ ≤ (1/195:ℝ) := by
    norm_num at h2
    simpa using h2
  have h3' : ‖∑' n : ℕ, (2:ℂ)*q^((n+1)^2)‖ ≤ (2/13:ℝ) := by
    norm_num at h3
    simpa using h3
  obtain ⟨hl2,hu2⟩ := r49_norm_one_add _ _ h2'
  obtain ⟨hl3,hu3⟩ := r49_norm_one_add _ _ h3'
  unfold r49S2 r49S3
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem r49_ratio_fourth (x y l u a b : ℝ)
    (hx : l≤x ∧ x≤u) (hy : a≤y ∧ y≤b)
    (hl : 0≤l) (ha : 0<a) :
    l^4/b^4≤x^4/y^4 ∧ x^4/y^4≤u^4/a^4 := by
  have hy0 : 0<y := ha.trans_le hy.1
  have hb : 0<b := hy0.trans_le hy.2
  have hxl := pow_le_pow_left₀ hl hx.1 4
  have hxu := pow_le_pow_left₀ (hl.trans hx.1) hx.2 4
  have hyl := pow_le_pow_left₀ ha.le hy.1 4
  have hyu := pow_le_pow_left₀ hy0.le hy.2 4
  constructor
  · exact (div_le_div_of_nonneg_left (pow_nonneg hl _) (pow_pos hy0 _) hyu).trans
      (div_le_div_of_nonneg_right hxl (pow_nonneg hy0.le _))
  · exact (div_le_div_of_nonneg_right hxu (pow_nonneg hy0.le _)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos ha _) hyl)

/-- Norm boxes for the lambda theta quotient and the complementary
theta quotient. Their identification with lambda and 1-lambda is
a separate upstream modular identity. -/
theorem r49_theta_quotient_boxes (q : ℂ) (hq : ‖q‖≤1/14) :
    let L := 16*q*(r49S2 q)^4/(r49S3 q)^4
    let C := (r49S3 (-q))^4/(r49S3 q)^4
    8*‖q‖≤‖L‖ ∧ ‖L‖≤32*‖q‖ ∧ (1/4:ℝ)≤‖C‖ ∧ ‖C‖≤4 := by
  dsimp only
  obtain ⟨h2l,h2u,h3l,h3u⟩ := r49_theta_small_q q hq
  have hn : ‖-q‖≤1/14 := by simpa using hq
  obtain ⟨_,_,h4l,h4u⟩ := r49_theta_small_q (-q) hn
  obtain ⟨hl,hu⟩ := r49_ratio_fourth ‖r49S2 q‖ ‖r49S3 q‖
    (194/195) (196/195) (11/13) (15/13)
    ⟨h2l,h2u⟩ ⟨h3l,h3u⟩ (by norm_num) (by norm_num)
  obtain ⟨hcl,hcu⟩ := r49_ratio_fourth ‖r49S3 (-q)‖ ‖r49S3 q‖
    (11/13) (15/13) (11/13) (15/13)
    ⟨h4l,h4u⟩ ⟨h3l,h3u⟩ (by norm_num) (by norm_num)
  have hlo : (1/2:ℝ)≤‖r49S2 q‖^4/‖r49S3 q‖^4 :=
    (by norm_num : (1/2:ℝ)≤(194/195)^4/(15/13)^4).trans hl
  have hhi : ‖r49S2 q‖^4/‖r49S3 q‖^4≤2 :=
    hu.trans (by norm_num)
  have hL : ‖16*q*(r49S2 q)^4/(r49S3 q)^4‖ =
      (16*‖q‖)*(‖r49S2 q‖^4/‖r49S3 q‖^4) := by
    rw [norm_div,norm_mul,norm_mul,norm_pow,norm_pow]
    norm_num <;> ring
  rw [hL,norm_div,norm_pow,norm_pow]
  constructor
  · have h := mul_le_mul_of_nonneg_left hlo (show 0≤16*‖q‖ by positivity)
    linarith only [h]
  constructor
  · have h := mul_le_mul_of_nonneg_left hhi (show 0≤16*‖q‖ by positivity)
    linarith only [h]
  exact ⟨(by norm_num : (1/4:ℝ)≤(11/13)^4/(15/13)^4).trans hcl,
    hcu.trans (by norm_num)⟩

/-- A symmetric interval for a positive value and its reciprocal.
The width is chosen to cover all six modular lambda transforms. -/
theorem r49_symmetric_box (Q x : ℝ)
    (hQ : 0<Q) (hQ1 : Q≤1)
    (hx : Q/128≤x) (hxU : x≤128) :
    (Q/128≤x ∧ x≤128/Q) ∧ (Q/128≤x⁻¹ ∧ x⁻¹≤128/Q) := by
  have hx0 : 0<x := lt_of_lt_of_le (by positivity) hx
  have hxu : x≤128/Q := by
    apply (le_div_iff₀ hQ).2
    calc
      x*Q≤x*1 := mul_le_mul_of_nonneg_left hQ1 hx0.le
      _≤128 := by simpa using hxU
  have hiL : Q/128≤x⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hx0).2
    have h := mul_le_mul_of_nonneg_left hxU (show 0≤Q/128 by positivity)
    linarith only [h,hQ1]
  have hiU : x⁻¹≤128/Q := by
    rw [← one_div]
    apply (div_le_div_iff₀ hx0 hQ).2
    linarith only [hx]
  exact ⟨⟨hx,hxu⟩,hiL,hiU⟩

/-- All six absolute values in the modular orbit have the same box.
u=|lambda|, v=|1-lambda|. The modular orbit classification itself is
not an assumption-free theorem of this module. -/
theorem r49_cross_ratio_boxes (Q u v : ℝ)
    (hQ : 0<Q) (hQ1 : Q≤1)
    (hu : 8*Q≤u ∧ u≤32*Q) (hv : (1/4:ℝ)≤v ∧ v≤4) :
    ∀ x ∈ ({u,v,u/v,u⁻¹,v⁻¹,(u/v)⁻¹}:Finset ℝ),
      Q/128≤x ∧ x≤128/Q := by
  classical
  have hv0 : 0<v := by linarith only [hv.1]
  have hu0 : 0≤u := by linarith only [hu.1,hQ]
  have h1 := r49_symmetric_box Q u hQ hQ1
    (by linarith only [hu.1,hQ]) (by linarith only [hu.2,hQ1])
  have h2 := r49_symmetric_box Q v hQ hQ1
    (by linarith only [hv.1,hQ1]) (by linarith only [hv.2])
  have h3l : Q/128≤u/v := by
    apply (le_div_iff₀ hv0).2
    have h := mul_le_mul_of_nonneg_left hv.2 (show 0≤Q/128 by positivity)
    linarith only [h,hu.1,hQ]
  have h3u : u/v≤128 := by
    apply (div_le_iff₀ hv0).2
    linarith only [hu.2,hv.1,hQ1]
  have h3 := r49_symmetric_box Q (u/v) hQ hQ1 h3l h3u
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h1.1
  · exact h2.1
  · exact h3.1
  · exact h1.2
  · exact h2.2
  · exact h3.2

/-- Convert the positive symmetric enclosure to the logarithm bound
used by the Fourier coefficient envelope. -/
theorem r49_log_box (Q x : ℝ) (hQ : 0<Q)
    (hx : Q/128≤x ∧ x≤128/Q) :
    |Real.log x|≤Real.log (128/Q) := by
  have hx0 : 0<x := lt_of_lt_of_le (by positivity) hx.1
  have hL := Real.log_le_log (show 0<Q/128 by positivity) hx.1
  have hU := Real.log_le_log hx0 hx.2
  have he : Q/128=(128/Q)⁻¹ := by field_simp [ne_of_gt hQ] <;> ring
  rw [he,Real.log_inv] at hL
  exact abs_le.mpr ⟨hL,hU⟩

/-- Exact two-height recovery of the two opposite Fourier modes.
This is the algebra after the analytic height and real-part formulas. -/
theorem r49_two_height_solve (A B p m E : ℝ) (hE : 1<E)
    (hp : A/E+B*E=2*p) (hm : A*E+B/E=2*m) :
    A=2*(E*m-p/E)/(E^2-E⁻¹^2) ∧
    B=2*(E*p-m/E)/(E^2-E⁻¹^2) := by
  have hE0 : 0<E := by linarith
  have hE1 : E⁻¹<1 := by
    rw [← one_div]
    exact (div_lt_iff₀ hE0).2 (by simpa using hE)
  have hE2 : 0<E⁻¹ := inv_pos.mpr hE0
  have hEsq := pow_lt_pow_left₀ hE (by norm_num : (0:ℝ)≤1) (n := 2) (by decide)
  have hIsq := pow_lt_pow_left₀ hE1 hE2.le (n := 2) (by decide)
  have hden : 0<E^2-E⁻¹^2 := by nlinarith only [hEsq,hIsq]
  constructor <;> apply (eq_div_iff (ne_of_gt hden)).2
  · calc
      A*(E^2-E⁻¹^2) = E*(A*E+B/E)-(A/E+B*E)/E := by
        field_simp [ne_of_gt hE0] <;> ring
      _ = 2*(E*m-p/E) := by rw [hm,hp]; ring
  · calc
      B*(E^2-E⁻¹^2) = E*(A/E+B*E)-(A*E+B/E)/E := by
        field_simp [ne_of_gt hE0] <;> ring
      _ = 2*(E*p-m/E) := by rw [hm,hp]; ring

/-- Scalar bound on the height of every real Mobius transform with
integer lower row and determinant one. The disjunction isolates the
only arithmetic property of that row needed by the proof. -/
theorem r49_mobius_height (x y c d : ℝ) (hy : 0<y)
    (hrow : (c=0 ∧ d^2=1) ∨ 1≤c^2) :
    y/((c*x+d)^2+(c*y)^2)≤max y (1/y) := by
  rcases hrow with ⟨hc,hd⟩|hc
  · rw [hc,zero_mul,zero_mul,zero_add,hd,zero_pow (by decide : (2:ℕ)≠0),
      add_zero,div_one]
    exact le_max_left _ _
  · have hyy : 0<y^2 := by positivity
    have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg y)
    have hden : y^2≤(c*x+d)^2+(c*y)^2 := by
      nlinarith only [hh,sq_nonneg (c*x+d)]
    calc
      _ ≤ y/y^2 := div_le_div_of_nonneg_left hy.le hyy hden
      _ = 1/y := by field_simp [ne_of_gt hy]
      _ ≤ _ := le_max_right _ _

/-- End of the pointwise envelope derivation, for any of the six
modular orbit values. The actual modular reduction supplies hheight
and the orbit norm supplies hbox. -/
theorem r49_global_log_from_box (y Y x : ℝ) (hy : 0<y)
    (hheight : Y≤max y (1/y))
    (hbox : Real.exp (-Real.pi*Y)/128≤x ∧
      x≤128/Real.exp (-Real.pi*Y)) :
    |Real.log x|≤Real.pi*max y (1/y)+Real.log 128 := by
  have hq := Real.exp_pos (-Real.pi*Y)
  have hh := r49_log_box (Real.exp (-Real.pi*Y)) x hq hbox
  rw [Real.log_div (by norm_num : (128:ℝ)≠0) (ne_of_gt hq),Real.log_exp] at hh
  have hp := mul_le_mul_of_nonneg_left hheight Real.pi_pos.le
  linarith only [hh,hp]

end
end Goldberg

#print axioms Goldberg.r49_norm_one_add
#print axioms Goldberg.r49_theta_small_q
#print axioms Goldberg.r49_theta_quotient_boxes
#print axioms Goldberg.r49_symmetric_box
#print axioms Goldberg.r49_cross_ratio_boxes
#print axioms Goldberg.r49_log_box
#print axioms Goldberg.r49_two_height_solve

#print axioms Goldberg.r49_mobius_height
#print axioms Goldberg.r49_global_log_from_box
