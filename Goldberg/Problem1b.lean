import Mathlib

/- Historical Goldberg problem 1b (2015). This module is independent of A₂. -/
namespace Goldberg1b

noncomputable def p (a b z : ℂ) : ℂ := z * (a + b - z) / (a * b)

theorem p_deriv (a b z : ℂ) :
    HasDerivAt (p a b) ((a + b - 2 * z) / (a * b)) z := by
  have h := (hasDerivAt_id z).mul ((hasDerivAt_const z (a + b)).sub (hasDerivAt_id z))
  convert h.div_const (a * b) using 1 <;> simp [p, id] <;> ring

theorem p_zero_iff (a b z : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    p a b z = 0 ↔ z = 0 ∨ z = a + b := by
  constructor
  · intro h
    change z * (a + b - z) / (a * b) = 0 at h
    have hz := (div_eq_iff (mul_ne_zero ha hb)).mp h
    rw [zero_mul, mul_eq_zero] at hz
    rcases hz with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination -h)
  · rintro (rfl | rfl) <;> simp [p]

theorem p_one_iff (a b z : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    p a b z = 1 ↔ z = a ∨ z = b := by
  constructor
  · intro h
    change z * (a + b - z) / (a * b) = 1 at h
    have hz := (div_eq_iff (mul_ne_zero ha hb)).mp h
    rw [one_mul] at hz
    have hprod : (z - a) * (z - b) = 0 := by linear_combination -hz
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (rfl | rfl) <;> unfold p <;>
      apply (div_eq_iff (mul_ne_zero ha hb)).mpr <;> ring

def disk : Set ℂ := {z | ‖z‖ < 1}

/-- Strong witness: entire, no extra zero on closed disk, exactly two simple
    distinct preimages of 1 in the entire plane, both in the disk. -/
def Witness (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 ∧
  (∀ z : ℂ, ‖z‖ ≤ 1 → f z = 0 → z = 0) ∧
  ∃ a b : ℂ, ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ a ≠ b ∧
    (∀ z : ℂ, f z = 1 ↔ z = a ∨ z = b) ∧
    deriv f a ≠ 0 ∧ deriv f b ≠ 0

/-- Subclass of historical 1b sufficient to refute every finite upper bound.
    The two distinct simple 1-points count as exactly two with multiplicity. -/
def AdmissibleSimple (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f disk ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 ∧
  (∀ z ∈ disk, f z = 0 → z = 0) ∧
  ∃ a b : ℂ, a ∈ disk ∧ b ∈ disk ∧ a ≠ b ∧
    (∀ z ∈ disk, f z = 1 ↔ z = a ∨ z = b) ∧
    deriv f a ≠ 0 ∧ deriv f b ≠ 0

theorem witness_admissible {f : ℂ → ℂ} (h : Witness f) :
    AdmissibleSimple f := by
  rcases h with ⟨hd, h0, hd0, hz, a, b, ha, hb, hab, h1, hda, hdb⟩
  refine ⟨hd.differentiableOn, h0, hd0, ?_, a, b, ha, hb, hab, ?_, hda, hdb⟩
  · intro z hzmem hzero
    change ‖z‖ < 1 at hzmem
    exact hz z (le_of_lt hzmem) hzero
  · intro z _
    exact h1 z

theorem unbounded : ∀ M : ℝ, ∃ f : ℂ → ℂ, Witness f ∧ M < ‖deriv f 0‖ := by
  intro M
  let A : ℝ := |M| + 3
  let a : ℝ := 1 / A
  let b : ℝ := 1 - a / 2
  have hA : 0 < A := by dsimp [A]; positivity
  have ha : 0 < a := one_div_pos.mpr hA
  have ha2 : a < 1 / 2 := by
    change 1 / A < 1 / 2
    apply (div_lt_div_iff₀ hA (by norm_num : (0 : ℝ) < 2)).mpr
    dsimp [A]
    linarith [abs_nonneg M]
  have hb : 0 < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have ha1 : a < 1 := by linarith
  have hab : a < b := by dsimp [b]; linarith
  have hs : 1 < a + b := by dsimp [b]; linarith
  have hMa : M * a < 1 := by
    change M * (1 / A) < 1
    calc
      M * (1 / A) = M / A := by ring
      _ < 1 := by
        apply (div_lt_iff₀ hA).mpr
        dsimp [A]
        linarith [le_abs_self M]
  have hbound : M < (a + b) / (a * b) := by
    apply (lt_div_iff₀ (mul_pos ha hb)).mpr
    calc
      M * (a * b) = (M * a) * b := by ring
      _ < 1 * b := mul_lt_mul_of_pos_right hMa hb
      _ < a + b := by linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have habC : (a : ℂ) ≠ (b : ℂ) := by exact_mod_cast (ne_of_lt hab)
  have hnorma : ‖(a : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] using ha1
  have hnormb : ‖(b : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] using hb1
  have hnormsum : 1 < ‖(a : ℂ) + (b : ℂ)‖ := by
    rw [← Complex.ofReal_add, Complex.norm_real]
    simpa [Real.norm_eq_abs, abs_of_pos (add_pos ha hb)] using hs
  have hval : deriv (p (a : ℂ) (b : ℂ)) 0 = (((a + b) / (a * b) : ℝ) : ℂ) := by
    simpa only [mul_zero, sub_zero, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add]
      using (p_deriv (a : ℂ) (b : ℂ) 0).deriv
  have hpos : 0 < (a + b) / (a * b) := div_pos (add_pos ha hb) (mul_pos ha hb)
  refine ⟨p (a : ℂ) (b : ℂ), ?_, ?_⟩
  · refine ⟨fun z => (p_deriv _ _ z).differentiableAt, by simp [p], ?_, ?_, ?_⟩
    · rw [hval]
      exact_mod_cast hpos.ne'
    · intro z hz hzero
      rcases (p_zero_iff _ _ _ haC hbC).mp hzero with h | h
      · exact h
      · rw [h] at hz
        exact False.elim ((not_lt_of_ge hz) hnormsum)
    · refine ⟨(a : ℂ), (b : ℂ), hnorma, hnormb, habC, fun z => p_one_iff _ _ z haC hbC, ?_, ?_⟩
      · rw [(p_deriv (a : ℂ) (b : ℂ) (a : ℂ)).deriv]
        apply div_ne_zero _ (mul_ne_zero haC hbC)
        intro h
        apply habC
        linear_combination -h
      · rw [(p_deriv (a : ℂ) (b : ℂ) (b : ℂ)).deriv]
        apply div_ne_zero _ (mul_ne_zero haC hbC)
        intro h
        apply habC
        linear_combination h
  · rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact hbound

theorem historical_1b_unbounded :
    ∀ M : ℝ, ∃ f : ℂ → ℂ, AdmissibleSimple f ∧ M < ‖deriv f 0‖ := by
  intro M
  obtain ⟨f, hf, hM⟩ := unbounded M
  exact ⟨f, witness_admissible hf, hM⟩

theorem no_finite_upper_bound :
    ¬ ∃ B : ℝ, ∀ f : ℂ → ℂ, AdmissibleSimple f → ‖deriv f 0‖ ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨f, hf, hlt⟩ := historical_1b_unbounded B
  exact (not_lt_of_ge (hB f hf)) hlt

/-- The remaining multiplicity pattern: one 1-point of order exactly two.
    Holomorphicity makes the vanishing first and nonvanishing second
    derivative equivalent to multiplicity two at this interior point. -/
def AdmissibleDouble (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f disk ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 ∧
  (∀ z ∈ disk, f z = 0 → z = 0) ∧
  ∃ a : ℂ, a ∈ disk ∧
    (∀ z ∈ disk, f z = 1 ↔ z = a) ∧
    deriv f a = 0 ∧ deriv (deriv f) a ≠ 0

/-- Full historical problem 1b: the two multiplicity patterns exhaust
    a total multiplicity of two. -/
def Admissible (f : ℂ → ℂ) : Prop :=
  AdmissibleSimple f ∨ AdmissibleDouble f

theorem full_class_unbounded :
    ∀ M : ℝ, ∃ f : ℂ → ℂ, Admissible f ∧ M < ‖deriv f 0‖ := by
  intro M
  obtain ⟨f, hf, hM⟩ := historical_1b_unbounded M
  exact ⟨f, Or.inl hf, hM⟩

theorem full_class_no_finite_upper_bound :
    ¬ ∃ B : ℝ, ∀ f : ℂ → ℂ, Admissible f → ‖deriv f 0‖ ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨f, hf, hlt⟩ := full_class_unbounded B
  exact (not_lt_of_ge (hB f hf)) hlt

theorem full_class_no_maximizer :
    ¬ ∃ f : ℂ → ℂ, Admissible f ∧
      ∀ g : ℂ → ℂ, Admissible g → ‖deriv g 0‖ ≤ ‖deriv f 0‖ := by
  rintro ⟨f, _, hf⟩
  obtain ⟨g, hg, hlt⟩ := full_class_unbounded ‖deriv f 0‖
  exact (not_lt_of_ge (hf g hg)) hlt

end Goldberg1b

#print axioms Goldberg1b.historical_1b_unbounded
#print axioms Goldberg1b.no_finite_upper_bound

#print axioms Goldberg1b.full_class_unbounded
#print axioms Goldberg1b.full_class_no_finite_upper_bound
#print axioms Goldberg1b.full_class_no_maximizer
