import Problem1bSharpFinal

namespace Goldberg1bOrderRelease
open Filter Set
open scoped Topology BigOperators

/- The exact historic counted class, in the current Mathlib order API.
   This provides a direct end-to-end conclusion in terms of actual
   analytic vanishing order, not an informal identification of models. -/
def HasMultiplicity (f : ℂ → ℂ) (v a : ℂ) (n : ℕ) : Prop :=
  AnalyticAt ℂ (fun z => f z-v) a ∧
  analyticOrderAt (fun z => f z-v) a = (n:ENat)

def CountedAdmissible (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Goldberg1bPortable.disk ∧ f 0=0 ∧ deriv f 0≠0 ∧
  HasMultiplicity f 0 0 1 ∧
  (∀ z∈Goldberg1bPortable.disk, f z=0 → z=0) ∧
  ∃ (s : Finset ℂ) (m : ℂ → ℕ),
    (∀ z : ℂ, z∈s ↔ z∈Goldberg1bPortable.disk ∧ f z=1) ∧
    (∀ z∈s, 0 < m z ∧ HasMultiplicity f 1 z (m z)) ∧
    (∑ z∈s,m z)=2

def RadiusClass (r : ℝ) (f : ℂ → ℂ) : Prop :=
  CountedAdmissible f ∧ ∀ z∈Goldberg1bPortable.disk, f z=1 → ‖z‖≤r

def Values (r : ℝ) : Set ℝ :=
  {d | ∃ f : ℂ → ℂ, RadiusClass r f ∧ d=‖deriv f 0‖}

noncomputable def M (r : ℝ) : ℝ := sSup (Values r)

def SharpLimit : Prop :=
  ∀ e : ℝ, 0<e → ∃ R : ℝ, R<1 ∧ ∀ r : ℝ, R<r → r<1 →
    |(1-r)*Real.log (M r)-Real.pi^2|<e

theorem multiplicity_iff (f : ℂ → ℂ) (v a : ℂ) (n : ℕ) :
    Goldberg1bOrderRelease.HasMultiplicity f v a n ↔ Goldberg1bPortable.HasMultiplicity f v a n := by
  constructor
  · rintro ⟨hA,horder⟩
    obtain ⟨g,hg,hg0,he⟩ := hA.analyticOrderAt_eq_natCast.mp horder
    refine ⟨g,hg,hg0,?_⟩
    simpa only [smul_eq_mul] using he
  · rintro ⟨g,hg,hg0,he⟩
    have hprod : AnalyticAt ℂ (fun z : ℂ => (z-a)^n*g z) a :=
      ((analyticAt_id.sub analyticAt_const).pow n).mul hg
    have he' : (fun z : ℂ => (z-a)^n*g z) =ᶠ[𝓝 a] (fun z => f z-v) := by
      filter_upwards [he] with z hz
      exact hz.symm
    have hA : AnalyticAt ℂ (fun z => f z-v) a := hprod.congr he'
    refine ⟨hA,hA.analyticOrderAt_eq_natCast.mpr ⟨g,hg,hg0,?_⟩⟩
    simpa only [smul_eq_mul] using he

theorem admissible_iff (f : ℂ → ℂ) :
    Goldberg1bOrderRelease.CountedAdmissible f ↔ Goldberg1bPortable.Admissible f := by
  constructor
  · rintro ⟨hd,h0,hd0,hm,hz,s,m,hs,hm1,ht⟩
    refine ⟨hd,h0,hd0,(multiplicity_iff f 0 0 1).mp hm,hz,s,m,hs,?_,ht⟩
    intro z hmem
    exact ⟨(hm1 z hmem).1,(multiplicity_iff f 1 z (m z)).mp (hm1 z hmem).2⟩
  · rintro ⟨hd,h0,hd0,hm,hz,s,m,hs,hm1,ht⟩
    refine ⟨hd,h0,hd0,(multiplicity_iff f 0 0 1).mpr hm,hz,s,m,hs,?_,ht⟩
    intro z hmem
    exact ⟨(hm1 z hmem).1,(multiplicity_iff f 1 z (m z)).mpr (hm1 z hmem).2⟩

theorem radius_iff (r : ℝ) (f : ℂ → ℂ) :
    Goldberg1bOrderRelease.RadiusClass r f ↔ Goldberg1bPortable.RadiusClass r f := by
  exact and_congr (admissible_iff f) Iff.rfl

theorem values_eq (r : ℝ) : Goldberg1bOrderRelease.Values r = Goldberg1bPortable.Values r := by
  ext d
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨f,(radius_iff r f).mp hf,he⟩
  · rintro ⟨f,hf,he⟩
    exact ⟨f,(radius_iff r f).mpr hf,he⟩

theorem supremum_eq (r : ℝ) : Goldberg1bOrderRelease.M r = Goldberg1bPortable.M r := by
  unfold Goldberg1bOrderRelease.M Goldberg1bPortable.M
  rw [values_eq]

/-- Unconditional leading-constant conclusion in the analytic-order class. -/
theorem sharp_final : SharpLimit := by
  intro e he
  obtain ⟨R,hR,h⟩ := Goldberg1bPortable.sharp_final e he
  refine ⟨R,hR,?_⟩
  intro r hr hr1
  rw [supremum_eq]
  exact h r hr hr1


/-- The literal unrestricted Question 1(b): derivative values are unbounded
    on the exact counted holomorphic class. This is a consequence of the
    already established constructive lower estimate. -/
theorem problem1b_unbounded (B : ℝ) :
    ∃ f : ℂ → ℂ, CountedAdmissible f ∧ B < ‖deriv f 0‖ := by
  let K := Real.pi^2 / 2
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨R,hR,hl⟩ := Goldberg1bPortable.lower_actual K hK
  let C := max B 1
  have hC : 1 ≤ C := le_max_right _ _
  let L := Real.log C + 1
  have hL : 0 < L := by
    dsimp [L]
    linarith [Real.log_nonneg hC]
  let T := max R (1-K/L)
  have hT : T < 1 := max_lt hR (by linarith [div_pos hK hL])
  let r := (T+1)/2
  have hTr : T < r := by dsimp [r]; linarith
  have hr : r < 1 := by dsimp [r]; linarith
  have hRr : R < r := (le_max_left _ _).trans_lt hTr
  have hsmall : (1-r)*L < K := by
    have hh : 1-K/L < r := (le_max_right _ _).trans_lt hTr
    exact (lt_div_iff₀ hL).mp (by linarith)
  obtain ⟨f,hf,hbound⟩ := hl r hRr hr
  refine ⟨f,(admissible_iff f).mpr hf.1,?_⟩
  have hpositive : 0 < ‖deriv f 0‖ := norm_pos_iff.mpr hf.1.2.2.1
  by_contra! hbad
  have hlog := Real.log_le_log hpositive (hbad.trans (le_max_left B 1))
  have hlogL : Real.log ‖deriv f 0‖ < L := by dsimp [L]; linarith
  have hmul := mul_lt_mul_of_pos_left hlogL (sub_pos.mpr hr)
  dsimp [K] at hbound hsmall
  linarith only [hbound,hsmall,hmul]

end Goldberg1bOrderRelease

#print axioms Goldberg1bOrderRelease.multiplicity_iff
#print axioms Goldberg1bOrderRelease.admissible_iff
#print axioms Goldberg1bOrderRelease.radius_iff
#print axioms Goldberg1bOrderRelease.values_eq
#print axioms Goldberg1bOrderRelease.supremum_eq

#print axioms Goldberg1bOrderRelease.sharp_final

#print axioms Goldberg1bOrderRelease.problem1b_unbounded
