import Goldberg.R17

namespace Goldberg
noncomputable section

/-- The stationary quadratic in the real collinear coordinate. -/
def stationaryC (r A : ℝ) : ℝ :=
  (1+r^2+r^4+r^2*A)/(1+r^2)

def stationaryP (r A k : ℝ) : ℝ :=
  -r^2*A*k^2 + stationaryC r A*k - 1

/-- Positivity and the exact value at k=1. -/
theorem stationaryC_ge_one (r A : ℝ) (hA : 0 ≤ A) :
    1 ≤ stationaryC r A := by
  unfold stationaryC
  apply (le_div_iff₀ (by positivity : 0 < 1+r^2)).2
  have h := mul_nonneg (sq_nonneg r) hA
  nlinarith [sq_nonneg (r^2)]

theorem stationaryP_one (r A : ℝ) :
    stationaryP r A 1 = r^4*(1-A)/(1+r^2) := by
  unfold stationaryP stationaryC
  have h : (1+r^2 : ℝ) ≠ 0 := by positivity
  field_simp [h]
  <;> ring

/-- Derive the small shift from the stationary equation. A is |a|² and
k is the real coordinate t/a. The bounds on A*k are consequences of
|a|<1 and |t|<1 once collinearity is proved. -/
theorem stationary_root_shift (r A k : ℝ)
    (hr : 0 < r) (hr' : r ≤ (51/2000 : ℝ))
    (hA : 0 ≤ A) (hA' : A < 1)
    (hkA : A*k ≤ 1) (hroot : stationaryP r A k = 0) :
    0 < k ∧ k < 1 ∧
    0 ≤ 1-k ∧ 1-k ≤ (1/1000000 : ℝ)*(1-A) := by
  have hC := stationaryC_ge_one r A hA
  have hr2 : r^2 ≤ (51/2000 : ℝ)^2 :=
    pow_le_pow_left₀ hr.le hr' 2
  have hr4 : r^4 ≤ (51/2000 : ℝ)^4 :=
    pow_le_pow_left₀ hr.le hr' 4
  have hsmall : 0 < 1-2*r^2 := by linarith
  have hP1 : 0 < stationaryP r A 1 := by
    rw [stationaryP_one]
    exact div_pos (mul_pos (pow_pos hr _) (sub_pos.mpr hA')) (by positivity)
  have hk0 : 0 < k := by
    by_contra! h
    have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ stationaryC r A by linarith) h
    have h2 : 0 ≤ r^2*A*k^2 := by positivity
    unfold stationaryP at hroot
    linarith
  let den : ℝ := stationaryC r A-r^2*A*(k+1)
  have hden : 1-2*r^2 ≤ den := by
    have h1 := mul_le_mul_of_nonneg_left (show A*k+A ≤ 2 by linarith) (sq_nonneg r)
    dsimp [den]
    nlinarith only [h1,hC]
  have hid : stationaryP r A 1 - stationaryP r A k = (1-k)*den := by
    unfold stationaryP
    dsimp [den]
    ring
  rw [hroot, sub_zero] at hid
  have hk1 : k < 1 := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg (show 1-k ≤ 0 by linarith)
      (show 0 ≤ den by linarith)
    linarith
  have he : 0 ≤ 1-k := by linarith
  have hleft := mul_le_mul_of_nonneg_left hden he
  have hright : stationaryP r A 1 ≤ r^4*(1-A) := by
    rw [stationaryP_one]
    have hn : 0 ≤ r^4*(1-A) :=
      mul_nonneg (pow_nonneg hr.le 4) (sub_nonneg.mpr hA'.le)
    exact (div_le_iff₀ (by positivity : 0 < 1+r^2)).2
      (by nlinarith only [mul_nonneg hn (sq_nonneg r)])
  have hratio : r^4 ≤ (1/1000000 : ℝ)*(1-2*r^2) := by
    linarith only [hr2,hr4]
  have hratio' := mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr hA'.le)
  have hf : (1-k)*(1-2*r^2) ≤ ((1/1000000 : ℝ)*(1-A))*(1-2*r^2) := by
    calc
      _ ≤ (1-k)*den := hleft
      _ = stationaryP r A 1 := hid.symm
      _ ≤ r^4*(1-A) := hright
      _ ≤ _ := by nlinarith only [hratio']
  exact ⟨hk0,hk1,he,le_of_mul_le_mul_right hf hsmall⟩

/-- Imaginary component of the stationary equation after multiplying by
the conjugate of t. This gives collinearity without dividing by a
potentially tiny a. The coordinate equation itself follows by elementary
complex multiplication, and is stated explicitly here. -/
theorem stationary_collinear (r x y u v : ℝ)
    (hr : 0 ≤ r) (hr' : r < 1)
    (ht : x^2+y^2 < 1)
    (h : (1-r^2*(x^2+y^2))*(x*v-y*u) = 0) :
    x*v-y*u = 0 := by
  have h0 : 0 ≤ x^2+y^2 := by positivity
  have hr2 : r^2 < 1 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left ht.le (sq_nonneg r)
  have hp : 0 < 1-r^2*(x^2+y^2) := by nlinarith only [h1,hr2]
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hp)

end
end Goldberg
#print axioms Goldberg.stationaryC_ge_one
#print axioms Goldberg.stationaryP_one
#print axioms Goldberg.stationary_root_shift
#print axioms Goldberg.stationary_collinear
