import Mathlib

/- G10/G11 quantitative scalar core. The uniformization, root counts, normal
families and harmonic representation used in the paper are separate obligations.
The theorems below do not purport to certify those analytic inputs. -/
namespace Goldberg1bSharp
open scoped BigOperators

set_option maxHeartbeats 2000000 in
theorem odd_basel :
    HasSum (fun n : ℕ => (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)^2) (Real.pi^2 / 8) := by
  have he : HasSum (fun n : ℕ => (1 : ℝ) / ((2 * n : ℕ) : ℝ)^2) (Real.pi^2 / 24) := by
    convert (hasSum_zeta_two.div_const 4) using 1
    · ext n
      push_cast
      by_cases hn : (n : ℝ) = 0
      · simp [hn]
      · field_simp [hn]
        <;> ring
    · ring
  have ho : Summable (fun n : ℕ => (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)^2) :=
    hasSum_zeta_two.summable.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by
      intro a b h
      change 2*a+1 = 2*b+1 at h
      omega)
  have ht := (he.even_add_odd ho.hasSum).unique hasSum_zeta_two
  have hsum : (∑' n : ℕ, (1 : ℝ) / ((2*n+1 : ℕ) : ℝ)^2) = Real.pi^2/8 := by
    linarith
  rw [← hsum]
  exact ho.hasSum

theorem sinh_term_bound (h k : ℝ) (hh : 0 < h) (hk : 0 < k) :
    8 / (k * Real.sinh (k*h)) ≤ (8/h) * (1/k^2) := by
  have hkh : 0 < k*h := mul_pos hk hh
  have hs : k*h ≤ Real.sinh (k*h) := Real.self_le_sinh_iff.mpr hkh.le
  calc
    8 / (k * Real.sinh (k*h)) ≤ 8 / (k * (k*h)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hk hkh)
        (mul_le_mul_of_nonneg_left hs hk.le)
    _ = (8/h) * (1/k^2) := by field_simp; ring

noncomputable def radialMajorant (h : ℝ) : ℝ :=
  ∑' n : ℕ, 8 / (((2 * n + 1 : ℕ) : ℝ) * Real.sinh (((2*n+1 : ℕ) : ℝ)*h))

theorem radial_majorant_bound (h : ℝ) (hh : 0 < h) :
    radialMajorant h ≤ Real.pi^2/h := by
  let k : ℕ → ℝ := fun n => ((2*n+1 : ℕ) : ℝ)
  let a : ℕ → ℝ := fun n => 8 / (k n * Real.sinh (k n * h))
  let b : ℕ → ℝ := fun n => (8/h) * (1/(k n)^2)
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
  have hb : HasSum b ((8/h)*(Real.pi^2/8)) := odd_basel.mul_left (8/h)
  have hab (n : ℕ) : a n ≤ b n := sinh_term_bound h (k n) hh (hk n)
  have ha0 (n : ℕ) : 0 ≤ a n :=
    div_nonneg (by norm_num) (mul_nonneg (hk n).le (Real.sinh_nonneg_iff.mpr (mul_nonneg (hk n).le hh.le)))
  have ha : Summable a := Summable.of_nonneg_of_le ha0 hab hb.summable
  change (∑' n, a n) ≤ _
  calc
    (∑' n, a n) ≤ ∑' n, b n := ha.tsum_le_tsum hab hb.summable
    _ = (8/h)*(Real.pi^2/8) := hb.tsum_eq
    _ = Real.pi^2/h := by ring

/-- Exact diameter disk coordinate factor used in the upper bound. -/
theorem diameter_factor (s c x : ℝ) (hcx : c < x) (hxs : x < s) (hs : s < 1) :
    let W := (s-c)*(1-x)/((1-s)*(x-c))
    (1-s)/(1-(W-1)/(W+1)) = ((s-c)*(1-x)/(x-c)+(1-s))/2 := by
  let W := (s-c)*(1-x)/((1-s)*(x-c))
  change (1-s)/(1-(W-1)/(W+1)) = _
  have hxc : 0 < x-c := sub_pos.mpr hcx
  have hδ : 0 < 1-s := sub_pos.mpr hs
  have hsx : 0 < s-c := by linarith
  have hx : 0 < 1-x := by linarith
  have hw : 0 < W := by dsimp [W]; positivity
  have hwp : W+1 ≠ 0 := by linarith
  have ht : 1-(W-1)/(W+1) = 2/(W+1) := by
    field_simp [hwp]
    <;> ring
  rw [ht]
  calc
    (1-s)/(2/(W+1)) = (1-s)*(W+1)/2 := by field_simp [hwp] <;> ring
    _ = _ := by dsimp [W]; field_simp [hxc.ne',hδ.ne'] <;> ring

noncomputable def upperFactor (c x : ℝ) : ℝ :=
  (1-c)*(1+x)/(2*(x-c))

theorem upper_factor_attains (c e : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (he : 0 < e) :
    ∃ x : ℝ, c < x ∧ x < 1 ∧ upperFactor c x = 1+e := by
  let d := 1+c+2*e
  let x := (1+c+2*e*c)/d
  have hd : 0 < d := by dsimp [d]; linarith
  have hcx : c < x := by
    change c < (1+c+2*e*c)/d
    apply (lt_div_iff₀ hd).mpr
    dsimp [d]
    nlinarith [mul_pos (show 0 < 1+c by linarith) (sub_pos.mpr hc1)]
  have hx : x < 1 := by
    change (1+c+2*e*c)/d < 1
    apply (div_lt_iff₀ hd).mpr
    dsimp [d]
    nlinarith [mul_pos he (sub_pos.mpr hc1)]
  have hxeq : x*d = 1+c+2*e*c := by dsimp only [x]; field_simp [hd.ne']
  refine ⟨x, hcx, hx, ?_⟩
  unfold upperFactor
  apply (div_eq_iff (show 2*(x-c) ≠ 0 from mul_ne_zero (by norm_num) (sub_ne_zero.mpr hcx.ne'))).mpr
  dsimp [d] at hxeq
  linear_combination -hxeq

/-- Removing the auxiliary diameter parameter loses no constant. -/
theorem upper_endpoint (K L c : ℝ) (hK : 0 < K) (hc : 0 ≤ c) (hc1 : c < 1)
    (h : ∀ x : ℝ, c < x → x < 1 → L ≤ K * upperFactor c x) : L ≤ K := by
  by_contra! hn
  let e := (L-K)/(2*K)
  have he : 0 < e := div_pos (sub_pos.mpr hn) (by positivity)
  obtain ⟨x, hcx, hx, hfactor⟩ := upper_factor_attains c e hc hc1 he
  have hbound := h x hcx hx
  rw [hfactor] at hbound
  have heq : e*(2*K) = L-K := by dsimp [e]; field_simp [hK.ne']
  nlinarith

theorem lower_endpoint (K L : ℝ) (hK : 0 < K)
    (h : ∀ η v : ℝ, 0 < η → η < 1 → 0 < v → v < 1 → K*(1-η)*v ≤ L) :
    K ≤ L := by
  by_contra! hn
  let η := min (1/2 : ℝ) ((K-L)/(4*K))
  have hη : 0 < η := by dsimp [η]; exact lt_min (by norm_num) (div_pos (sub_pos.mpr hn) (by positivity))
  have hη2 : η ≤ 1/2 := min_le_left _ _
  have hη1 : η < 1 := by linarith
  have he : η ≤ (K-L)/(4*K) := min_le_right _ _
  have he' := (le_div_iff₀ (show 0 < 4*K by positivity)).mp he
  have hbound := h η (1-η) hη hη1 (by linarith) (by linarith)
  nlinarith [mul_nonneg hK.le (sq_nonneg η)]

/-- Scalar endpoint reduction for the proposed sharp asymptotic. The
    inequalities are explicit hypotheses, not certified modular facts. -/
theorem sharp_endpoint_reduction (L : ℝ)
    (hu : ∀ x : ℝ, (1/2 : ℝ) < x → x < 1 →
      L ≤ Real.pi^2 * upperFactor (1/2) x)
    (hl : ∀ η v : ℝ, 0 < η → η < 1 → 0 < v → v < 1 →
      Real.pi^2*(1-η)*v ≤ L) :
    L = Real.pi^2 := by
  have hp : 0 < Real.pi^2 := by positivity
  exact le_antisymm (upper_endpoint _ _ _ hp (by norm_num) (by norm_num) hu)
    (lower_endpoint _ _ hp hl)

/-- Pointwise Poisson-kernel endpoint rigidity on the circle, written
    in terms of the real coordinate y=Re(zeta). -/
theorem poisson_endpoint (y : ℝ) (hy : -1 ≤ y) (hy1 : y < 1) :
    (1/2 : ℝ) ≤ 2/(2-2*y) ∧ (2/(2-2*y) = 1/2 ↔ y = -1) := by
  have hd : 0 < 2-2*y := by linarith
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith
  · constructor
    · intro h
      have hh := (div_eq_iff hd.ne').mp h
      linarith
    · intro h
      rw [h]
      norm_num

/-- The quantitative Schwarz rigidity identity at a radial test point. -/
theorem schwarz_deficit (p t : ℝ) (hp : 0 ≤ p) (ht : 0 ≤ t) (ht1 : t < 1) :
    (1-t*((p+t)/(1+p*t)))/(1-t) = (1+t)/(1+p*t) := by
  have h1 : 0 < 1+p*t := by positivity
  have h2 : 0 < 1-t := by linarith
  field_simp [h1.ne', h2.ne']
  <;> ring

theorem rigidity_endpoint (p c : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (h : ∀ x : ℝ, c < x → x < 1 → 2/(1+p) ≤ upperFactor c x) :
    p = 1 := by
  have hbound : 2/(1+p) ≤ 1 := by
    apply upper_endpoint 1 _ c (by norm_num) hc hc1
    intro x hcx hx
    simpa using h x hcx hx
  have hden : 0 < 1+p := by linarith
  have hh := (div_le_iff₀ hden).mp hbound
  linarith

section SeriesLimit
open Filter
open scoped Topology

/-- The actual radial majorant has the sharp leading coefficient.
    This does not assume the identification with the modular function. -/
theorem radial_majorant_limit :
    Tendsto (fun h : ℝ => h * radialMajorant h) (𝓝[>] 0) (𝓝 (Real.pi^2)) := by
  let k : ℕ → ℝ := fun n => ((2*n+1 : ℕ) : ℝ)
  let a : ℝ → ℕ → ℝ := fun h n => h * (8 / (k n * Real.sinh (k n * h)))
  let b : ℕ → ℝ := fun n => 8 * (1/(k n)^2)
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
  have hb : HasSum b (8*(Real.pi^2/8)) := odd_basel.mul_left 8
  have hbval : HasSum b (Real.pi^2) := by
    convert hb using 1 <;> ring
  have hlim (n : ℕ) : Tendsto (fun h : ℝ => a h n) (𝓝[>] 0) (𝓝 (b n)) := by
    have hder : HasDerivAt (fun h : ℝ => Real.sinh (k n * h)) (k n) 0 := by
      convert (Real.hasDerivAt_sinh (k n * 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_mul (k n)) using 1 <;> simp [Function.comp_def, id]
    have hs : Tendsto (fun h : ℝ => h⁻¹ * Real.sinh (k n*h)) (𝓝[>] 0) (𝓝 (k n)) := by
      simpa only [zero_add, mul_zero, Real.sinh_zero, sub_zero, smul_eq_mul] using
        hder.tendsto_slope_zero_right
    have hden := hs.const_mul (k n)
    have hden0 : k n * k n ≠ 0 := mul_ne_zero (hk n).ne' (hk n).ne'
    have hquot := tendsto_const_nhds.div hden hden0
    have hquot' : Tendsto (fun h : ℝ => 8/(k n*(h⁻¹*Real.sinh (k n*h)))) (𝓝[>] 0)
        (𝓝 (8/(k n*k n))) := hquot
    have heq : ∀ᶠ h : ℝ in 𝓝[>] 0,
        8/(k n*(h⁻¹*Real.sinh (k n*h))) = a h n := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : 0 < h := hh
      have hsh : 0 < Real.sinh (k n*h) :=
        Real.sinh_pos_iff.mpr (mul_pos (hk n) hh')
      dsimp [a]
      field_simp [hh'.ne', (hk n).ne', hsh.ne']
    have hv : 8/(k n*k n) = b n := by dsimp [b]; ring
    rw [← hv]
    exact hquot'.congr' heq
  have hbound : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, ‖a h n‖ ≤ b n := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    intro n
    have hsh : 0 < Real.sinh (k n*h) := Real.sinh_pos_iff.mpr (mul_pos (hk n) hh')
    have ha : 0 ≤ a h n := by dsimp [a]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg ha]
    have ht := mul_le_mul_of_nonneg_left (sinh_term_bound h (k n) hh' (hk n)) hh'.le
    change a h n ≤ _
    calc
      a h n ≤ h * ((8/h)*(1/(k n)^2)) := ht
      _ = b n := by dsimp [b]; field_simp [hh'.ne'] <;> ring
  have ht := tendsto_tsum_of_dominated_convergence hbval.summable hlim hbound
  rw [hbval.tsum_eq] at ht
  convert ht using 1
  funext h
  change h * (∑' n : ℕ, 8/(k n*Real.sinh (k n*h))) = ∑' n : ℕ, a h n
  exact tsum_mul_left.symm

/-- Scalar conversion from the logarithmic radial variable to the disk radius. -/
theorem neg_log_ge_gap (t : ℝ) (ht : 0 < t) : 1-t ≤ -Real.log t := by
  linarith [Real.log_le_sub_one_of_pos ht]

theorem radial_disk_bound (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    radialMajorant (-Real.log t) ≤ Real.pi^2/(1-t) := by
  have hg : 0 < 1-t := sub_pos.mpr ht1
  have hl := neg_log_ge_gap t ht
  have hlog : 0 < -Real.log t := lt_of_lt_of_le hg hl
  exact (radial_majorant_bound _ hlog).trans (div_le_div_of_nonneg_left (sq_nonneg _) hg hl)

end SeriesLimit

end Goldberg1bSharp

#print axioms Goldberg1bSharp.odd_basel
#print axioms Goldberg1bSharp.radial_majorant_bound
#print axioms Goldberg1bSharp.diameter_factor
#print axioms Goldberg1bSharp.sharp_endpoint_reduction
#print axioms Goldberg1bSharp.poisson_endpoint
#print axioms Goldberg1bSharp.schwarz_deficit
#print axioms Goldberg1bSharp.rigidity_endpoint

#print axioms Goldberg1bSharp.radial_majorant_limit
#print axioms Goldberg1bSharp.radial_disk_bound
