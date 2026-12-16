import Goldberg.Problem1b

/- Exact local analytic and quadratic-subclass facts. This file is independent
   of all asymptotic and modular inputs. -/
namespace Goldberg1bCritical
open Goldberg1b
open Filter Set
open scoped Topology BigOperators

noncomputable def factor (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then deriv f 0 else f z / z

theorem disk_open : IsOpen Goldberg1b.disk := by
  have h : Goldberg1b.disk = Metric.ball (0 : ℂ) 1 := by
    ext z
    simp [Goldberg1b.disk, Metric.mem_ball, dist_zero_right]
  rw [h]
  exact Metric.isOpen_ball

/-- Removal of the unique simple zero, with the correct derivative at zero.
    The local factorization uses Mathlib's actual analytic vanishing order. -/
theorem simple_zero_factorization (f : ℂ → ℂ) (hf : CountedAdmissible f) :
    DifferentiableOn ℂ (factor f) Goldberg1b.disk ∧
    (∀ z ∈ Goldberg1b.disk, factor f z ≠ 0) ∧
    (∀ z ∈ Goldberg1b.disk, f z = z * factor f z) ∧
    factor f 0 = deriv f 0 := by
  rcases hf with ⟨hd,h0,hd0,⟨hA,hord⟩,hz,_⟩
  obtain ⟨g,hg,hg0,hlocal⟩ := hA.order_eq_nat_iff.mp hord
  have hfac : f =ᶠ[𝓝 (0 : ℂ)] fun z => z*g z := by
    filter_upwards [hlocal] with z h
    simpa only [sub_zero, pow_one, smul_eq_mul] using h
  have hder : deriv f 0 = g 0 := by
    have hh : HasDerivAt (fun z : ℂ => z*g z) (g 0) 0 := by
      simpa [id] using ((hasDerivAt_id (0 : ℂ)).mul hg.differentiableAt.hasDerivAt)
    exact (hh.congr_of_eventuallyEq hfac).deriv
  have heq : factor f =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [hfac] with z h
    change f z = z*g z at h
    by_cases hz0 : z=0
    · subst z
      simp [factor,hder]
    · simp only [factor,if_neg hz0,h]
      field_simp [hz0]
  refine ⟨?_,?_,?_,by simp [factor]⟩
  · intro z hzmem
    by_cases h : z=0
    · subst z
      exact (hg.differentiableAt.congr_of_eventuallyEq heq).differentiableWithinAt
    · have hnear : ∀ᶠ w : ℂ in 𝓝 z, w ≠ 0 :=
        isOpen_ne.mem_nhds h
      have hEq : factor f =ᶠ[𝓝 z] fun w => f w / w := by
        filter_upwards [hnear] with w hw
        simp [factor,hw]
      have hdiff : DifferentiableAt ℂ (fun w : ℂ => f w / w) z :=
        (hd.differentiableAt (disk_open.mem_nhds hzmem)).div differentiableAt_id h
      exact (hdiff.congr_of_eventuallyEq hEq).differentiableWithinAt
  · intro z hzmem
    by_cases h : z=0
    · subst z
      simpa [factor] using hd0
    · simp only [factor,if_neg h]
      exact div_ne_zero (fun hh => h (hz z hzmem hh)) h
  · intro z _
    by_cases h : z=0
    · subst z
      simp [h0]
    · simp only [factor,if_neg h]
      field_simp [h]

/-- Critical equation for an exponential factor, in the actual complex derivative. -/
theorem exp_factor_derivative (H : ℂ → ℂ) (z : ℂ)
    (hH : DifferentiableAt ℂ H z) :
    HasDerivAt (fun w : ℂ => w * Complex.exp (H w))
      (Complex.exp (H z) * (1 + z * deriv H z)) z := by
  have hh := (hasDerivAt_id z).mul ((Complex.hasDerivAt_exp (H z)).comp z hH.hasDerivAt)
  convert hh using 1 <;> simp [id] <;> ring

theorem exp_factor_critical_iff (H : ℂ → ℂ) (z : ℂ)
    (hH : DifferentiableAt ℂ H z) :
    deriv (fun w : ℂ => w * Complex.exp (H w)) z = 0 ↔
      1 + z * deriv H z = 0 := by
  rw [(exp_factor_derivative H z hH).deriv, mul_eq_zero]
  simp [Complex.exp_ne_zero]

/-- Exact order two at the coincident 1-point of the quadratic family. -/
theorem p_order_one_double (a : ℂ) (ha : a ≠ 0) :
    HasMultiplicity (p a a) 1 a 2 := by
  let hf : AnalyticAt ℂ (fun w => p a a w - 1) a := by
    unfold p
    simp only [div_eq_mul_inv]
    fun_prop
  refine ⟨hf,(hf.order_eq_nat_iff (n := 2)).2 ?_⟩
  refine ⟨fun _ => -1/(a*a), analyticAt_const, ?_, ?_⟩
  · exact div_ne_zero (by norm_num) (mul_ne_zero ha ha)
  · apply Filter.Eventually.of_forall
    intro w
    simp only [p,smul_eq_mul]
    field_simp [ha] <;> ring

/-- Sharp scalar quadratic bound with all equality cases for the two radii. -/
theorem reciprocal_radius_bound (r x y : ℝ)
    (hr : 1/2 ≤ r) (hr1 : r < 1)
    (hx : 0 < x) (hy : 0 < y)
    (hxr : x ≤ r) (hyr : y ≤ r) (hs : 1 ≤ x+y) :
    1/x+1/y ≤ 1/(r*(1-r)) := by
  have hx1 : 0 < 1-x := by linarith
  have hr0 : 0 < r := by linarith
  have hδ : 0 < 1-r := by linarith
  have hxm : 1-r ≤ x := by linarith
  have hxy : 1-x ≤ y := by linarith
  have hprod : r*(1-r) ≤ x*(1-x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxm) (sub_nonneg.mpr hxr)]
  have heq : 1/x+1/(1-x)=1/(x*(1-x)) := by
    field_simp [hx.ne',hx1.ne'] <;> ring
  calc
    1/x+1/y ≤ 1/x+1/(1-x) :=
      add_le_add_left (div_le_div_of_nonneg_left (by norm_num) hx1 hxy) _
    _ = _ := heq
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (mul_pos hr0 hδ) hprod

theorem reciprocal_radius_equality (r x y : ℝ)
    (hr : 1/2 ≤ r) (hr1 : r < 1)
    (hx : 0 < x) (hy : 0 < y)
    (hxr : x ≤ r) (hyr : y ≤ r) (hs : 1 ≤ x+y)
    (he : 1/x+1/y = 1/(r*(1-r))) :
    x+y=1 ∧ (x=r ∨ x=1-r) := by
  have hx1 : 0 < 1-x := by linarith
  have hr0 : 0 < r := by linarith
  have hδ : 0 < 1-r := by linarith
  have hxm : 1-r ≤ x := by linarith
  have hxy : 1-x ≤ y := by linarith
  have hprod : r*(1-r) ≤ x*(1-x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxm) (sub_nonneg.mpr hxr)]
  have heq : 1/x+1/(1-x)=1/(x*(1-x)) := by
    field_simp [hx.ne',hx1.ne'] <;> ring
  have hmid : 1/x+1/(1-x) ≤ 1/(r*(1-r)) := by
    rw [heq]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hr0 hδ) hprod
  have hyEq : y=1-x := by
    by_contra hne
    have hlt : 1-x < y := lt_of_le_of_ne hxy (Ne.symm hne)
    have hrec : 1/y < 1/(1-x) :=
      div_lt_div_of_pos_left (by norm_num) hx1 hlt
    linarith
  have hpEq : x*(1-x)=r*(1-r) := by
    by_contra hne
    have hlt : r*(1-r) < x*(1-x) := lt_of_le_of_ne hprod (Ne.symm hne)
    have hrec : 1/(x*(1-x)) < 1/(r*(1-r)) :=
      div_lt_div_of_pos_left (by norm_num) (mul_pos hr0 hδ) hlt
    rw [hyEq,heq] at he
    linarith
  refine ⟨by linarith,?_⟩
  have hf : (x-r)*(x-(1-r))=0 := by nlinarith
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- Every quadratic witness with the stipulated zero/1-point geometry obeys
    the exact sharp finite-radius bound. -/
theorem quadratic_derivative_bound (a b : ℂ) (r : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr1 : r < 1)
    (har : ‖a‖ ≤ r) (hbr : ‖b‖ ≤ r) (hs : 1 ≤ ‖a+b‖) :
    1/2 ≤ r ∧ ‖deriv (p a b) 0‖ ≤ 1/(r*(1-r)) := by
  have hsum : 1 ≤ ‖a‖+‖b‖ := hs.trans (norm_add_le a b)
  have hr : 1/2 ≤ r := by linarith
  have hx : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hy : 0 < ‖b‖ := norm_pos_iff.mpr hb
  refine ⟨hr,?_⟩
  rw [(p_deriv a b 0).deriv]
  simp only [mul_zero,sub_zero,norm_div,norm_mul]
  calc
    ‖a+b‖/(‖a‖*‖b‖) ≤ (‖a‖+‖b‖)/(‖a‖*‖b‖) :=
      div_le_div_of_nonneg_right (norm_add_le a b) (mul_nonneg hx.le hy.le)
    _ = 1/‖a‖+1/‖b‖ := by field_simp [hx.ne',hy.ne'] <;> ring
    _ ≤ _ := reciprocal_radius_bound r _ _ hr hr1 hx hy har hbr hsum

/-- Equality in the sharp quadratic bound forces the two radial endpoints
    and equality in the complex triangle inequality. -/
theorem quadratic_equality_geometry (a b : ℂ) (r : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr1 : r < 1)
    (har : ‖a‖ ≤ r) (hbr : ‖b‖ ≤ r) (hs : 1 ≤ ‖a+b‖)
    (he : ‖deriv (p a b) 0‖ = 1/(r*(1-r))) :
    ‖a+b‖=1 ∧ ‖a‖+‖b‖=1 ∧ (‖a‖=r ∨ ‖a‖=1-r) := by
  have hsum : 1 ≤ ‖a‖+‖b‖ := hs.trans (norm_add_le a b)
  have hr : 1/2 ≤ r := by linarith
  have hx : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hy : 0 < ‖b‖ := norm_pos_iff.mpr hb
  rw [(p_deriv a b 0).deriv] at he
  simp only [mul_zero,sub_zero,norm_div,norm_mul] at he
  have hrec : (‖a‖+‖b‖)/(‖a‖*‖b‖)=1/‖a‖+1/‖b‖ := by
    field_simp [hx.ne',hy.ne'] <;> ring
  have hle : ‖a+b‖/(‖a‖*‖b‖) ≤ 1/‖a‖+1/‖b‖ := by
    rw [← hrec]
    exact div_le_div_of_nonneg_right (norm_add_le a b) (mul_nonneg hx.le hy.le)
  have hu := reciprocal_radius_bound r _ _ hr hr1 hx hy har hbr hsum
  have heq : 1/‖a‖+1/‖b‖ = 1/(r*(1-r)) := by linarith
  obtain ⟨h1,h2⟩ := reciprocal_radius_equality r _ _ hr hr1 hx hy har hbr hsum heq
  exact ⟨le_antisymm (by linarith [norm_add_le a b]) hs,h1,h2⟩

end Goldberg1bCritical

#print axioms Goldberg1bCritical.simple_zero_factorization
#print axioms Goldberg1bCritical.exp_factor_derivative
#print axioms Goldberg1bCritical.exp_factor_critical_iff
#print axioms Goldberg1bCritical.p_order_one_double
#print axioms Goldberg1bCritical.reciprocal_radius_bound
#print axioms Goldberg1bCritical.reciprocal_radius_equality
#print axioms Goldberg1bCritical.quadratic_derivative_bound
#print axioms Goldberg1bCritical.quadratic_equality_geometry
