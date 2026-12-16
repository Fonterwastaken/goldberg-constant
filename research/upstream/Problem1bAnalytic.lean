import Mathlib

/- Analytic bridge shared by degeneration and the lower construction.
   The statement is independent of the modular covering and normal-family inputs. -/
namespace Goldberg1bAnalytic

open Set Metric

theorem unique_fixed_point_disk (g : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ g z)
    (hm : ∀ z ∈ closedBall (0 : ℂ) r, ‖g z‖ < r)
    (hb : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv g z‖ ≤ 1/2) :
    ∃ z : ℂ, ‖z‖ < r ∧ g z = z ∧ deriv g z ≠ 1 ∧
      ∀ w ∈ closedBall (0 : ℂ) r, g w = w → w = z := by
  let S := closedBall (0 : ℂ) r
  have hmap : MapsTo g S S := by
    intro z hz
    change z ∈ closedBall (0 : ℂ) r at hz
    change g z ∈ closedBall (0 : ℂ) r
    rw [mem_closedBall, dist_zero_right]
    exact (hm z hz).le
  have hLip : LipschitzOnWith (1/2 : NNReal) g S := by
    apply (convex_closedBall (0 : ℂ) r).lipschitzOnWith_of_nnnorm_deriv_le hd
    intro z hz
    exact_mod_cast hb z hz
  have hcon : ContractingWith (1/2 : NNReal) (hmap.restrict g S S) :=
    ⟨by exact_mod_cast (show (1 / 2 : ℝ) < 1 by norm_num), (hmap.lipschitzOnWith_iff_restrict).mp hLip⟩
  have hcomplete : IsComplete S := isClosed_closedBall.isComplete
  have hz0 : (0 : ℂ) ∈ S := mem_closedBall_self hr.le
  obtain ⟨z,hzs,hfix,_,_⟩ := hcon.exists_fixedPoint' hcomplete hmap hz0 (edist_ne_top _ _)
  have heq : g z = z := hfix
  have hz : ‖z‖ < r := by rw [← heq]; exact hm z hzs
  refine ⟨z,hz,heq,?_,?_⟩
  · intro h
    have hh := hb z hzs
    rw [h, norm_one] at hh
    norm_num at hh
  · intro w hw hwfix
    have hh := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
      hd hb hzs hw
    rw [hwfix,heq] at hh
    have hn : ‖w-z‖=0 := by linarith [norm_nonneg (w-z)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- Exact unique simple 1-point of z/g(z) on a disk under a contraction bound. -/
theorem unique_simple_one_point_disk (g : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ g z)
    (hm : ∀ z ∈ closedBall (0 : ℂ) r, ‖g z‖ < r)
    (hb : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv g z‖ ≤ 1/2)
    (hn : ∀ z ∈ closedBall (0 : ℂ) r, g z ≠ 0) :
    ∃ a : ℂ, ‖a‖ < r ∧ a/g a = 1 ∧
      deriv (fun z => z/g z) a ≠ 0 ∧
      ∀ z ∈ closedBall (0 : ℂ) r, z/g z = 1 ↔ z = a := by
  obtain ⟨a,ha,heq,hder,hu⟩ := unique_fixed_point_disk g r hr hd hm hb
  have has : a ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall,dist_zero_right]; exact ha.le
  have hga := hn a has
  have ha0 : a ≠ 0 := by rwa [heq] at hga
  have ha1 : a/g a=1 := by rw [heq]; exact div_self ha0
  refine ⟨a,ha,ha1,?_,?_⟩
  · have h := (hasDerivAt_id a).div (hd a has).hasDerivAt hga
    have h' : HasDerivAt (fun z => z/g z)
        ((1*g a-a*deriv g a)/(g a)^2) a := by simpa [id, Pi.div_def] using h
    rw [h'.deriv,heq,one_mul]
    apply div_ne_zero _ (pow_ne_zero 2 ha0)
    have hfactor : a-a*deriv g a = a*(1-deriv g a) := by ring
    rw [hfactor]
    exact mul_ne_zero ha0 (sub_ne_zero.mpr hder.symm)
  · intro z hz
    constructor
    · intro h
      have hh := (div_eq_iff (hn z hz)).mp h
      rw [one_mul] at hh
      exact hu z hz hh.symm
    · intro h
      rw [h]
      exact ha1

noncomputable def perturb (β ε : ℝ) (w : ℂ) : ℂ :=
  w + (β : ℂ) + (ε : ℂ) * Complex.log (1+w)

theorem perturb_re (β ε : ℝ) (w : ℂ) :
    (perturb β ε w).re = w.re+β+ε*Real.log ‖1+w‖ := by
  simp [perturb,Complex.add_re,Complex.mul_re,Complex.log_re]

theorem perturb_im (β ε : ℝ) (w : ℂ) :
    (perturb β ε w).im = w.im+ε*(1+w).arg := by
  simp [perturb,Complex.add_im,Complex.mul_im,Complex.log_im]

theorem perturb_halfplane (β ε : ℝ) (hβ : 0 < β) (hε : 0 ≤ ε)
    (w : ℂ) (hw : 0 ≤ w.re) : β ≤ (perturb β ε w).re := by
  have h1 : 1 ≤ ‖1+w‖ := by
    have h := Complex.abs_re_le_norm (1+w)
    have hpos : 0 ≤ (1+w).re := by simp [Complex.add_re]; linarith
    rw [abs_of_nonneg hpos,Complex.add_re,Complex.one_re] at h
    linarith
  rw [perturb_re]
  linarith [mul_nonneg hε (Real.log_nonneg h1)]

theorem perturb_real_preimage (β ε : ℝ) (hε : 0 ≤ ε)
    (w : ℂ) (h : (perturb β ε w).im = 0) : w.im = 0 := by
  rw [perturb_im] at h
  rcases lt_trichotomy w.im 0 with hn | hz | hp
  · have ha : (1+w).arg < 0 := Complex.arg_neg_iff.mpr (by simpa using hn)
    linarith [mul_nonpos_of_nonneg_of_nonpos hε ha.le]
  · exact hz
  · have ha : 0 ≤ (1+w).arg := Complex.arg_nonneg_iff.mpr (by simpa using hp.le)
    linarith [mul_nonneg hε ha]

theorem perturb_norm_growth (w : ℂ) (hw : 0 ≤ w.re) :
    1+‖w‖^2 ≤ ‖1+w‖^2 := by
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,
    Complex.one_im,zero_add]
  nlinarith

end Goldberg1bAnalytic

#print axioms Goldberg1bAnalytic.unique_fixed_point_disk
#print axioms Goldberg1bAnalytic.unique_simple_one_point_disk
#print axioms Goldberg1bAnalytic.perturb_halfplane
#print axioms Goldberg1bAnalytic.perturb_real_preimage
#print axioms Goldberg1bAnalytic.perturb_norm_growth
