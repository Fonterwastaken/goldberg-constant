import Goldberg.Arithmetic
import Goldberg.Witness
namespace Goldberg
noncomputable section

/-- R8 arithmetic bridge. The geometry and the exponential enclosure
are still explicit hypotheses, not certified by this lemma. -/
theorem r8_numeric (r e : ℝ) (hr : 0 ≤ r) (hR : r ≤ (1/100 : ℝ))
    (he : 0 < e) (hE : e ≤ (16115/100 : ℝ))
    (hslit : (1+Real.sqrt (1-r^(6:ℕ)))^2 ≤ (r*e)^3) :
    (197/20000 : ℝ) < r := by
  have hd := radical_lower 3 r (1/100) (999999/1000000) hr hR
    (by norm_num) (by norm_num)
  have hsum : (1999999/1000000 : ℝ) ≤ 1+Real.sqrt (1-r^(6:ℕ)) := by
    change (999999/1000000 : ℝ) ≤ Real.sqrt (1-r^(6:ℕ)) at hd
    linarith
  have hp : (1999999/1000000 : ℝ)^2 ≤ (1+Real.sqrt (1-r^(6:ℕ)))^2 :=
    pow_le_pow_left₀ (by norm_num) hsum _
  have hf : (158739/100000 : ℝ)^3 ≤ (1999999/1000000 : ℝ)^2 := by norm_num
  exact power_certificate 3 r e (16115/100) (197/20000) (158739/100000)
    (by decide) hr he hE (by norm_num) (by norm_num) (hf.trans (hp.trans hslit))

/-- The nonemptiness obligation is replaced by the explicit polynomial witness.
Remaining fields are analytic premises. -/
theorem conditional_r8_global
    (hlarge : ∀ c : Configuration, ∀ r : ℝ, c.Encloses r →
      4 ≤ c.m+c.n → (197/20000 : ℝ) ≤ r)
    (h2 : ∀ c : Configuration, ∀ r : ℝ, c.Encloses r →
      c.m+c.n = 3 → c.q = 2 → (197/20000 : ℝ) ≤ r)
    (h3 : ∀ c : Configuration, G1 c → ∀ r : ℝ, c.Encloses r →
      (197/20000 : ℝ) ≤ r) : (197/20000 : ℝ) ≤ A₂ := by
  have hne : Radii.Nonempty := by
    obtain ⟨r, c, _, hc⟩ := twoPoint_nonempty
    exact ⟨r, c, hc⟩
  apply le_csInf hne
  rintro r ⟨c, hc⟩
  by_cases hN : 4 ≤ c.m+c.n
  · exact hlarge c r hc hN
  · have hn := c.normalized
    have hq := c.q_ge_two
    have hqN := c.q_le_mass
    by_cases hq2 : c.q = 2
    · exact h2 c r hc (by omega) hq2
    · apply h3 c _ r hc
      unfold G1
      omega

/-- Algebraic core of hyperbolic circumcenter normalization.
For a marked point on radius r, a nonzero center shift of squared norm s
and nonpositive real inner product x strictly increases its relative radius. -/
theorem active_point_forces_growth (r s x : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hs : 0 < s) (hx : x ≤ 0) :
    r^2*(1-2*x+r^2*s) < r^2-2*x+s := by
  have h1 : 0 < 1-r^2 := by nlinarith
  have h2 : 0 < (1+r^2)*s := mul_pos (by positivity) hs
  have h3 : 0 < (1+r^2)*s-2*x := by linarith
  have h4 := mul_pos h1 h3
  calc
    r^2*(1-2*x+r^2*s) < r^2*(1-2*x+r^2*s) + (1-r^2)*((1+r^2)*s-2*x) := by linarith
    _ = r^2-2*x+s := by ring

end
end Goldberg
#print axioms Goldberg.r8_numeric
#print axioms Goldberg.conditional_r8_global
#print axioms Goldberg.active_point_forces_growth
