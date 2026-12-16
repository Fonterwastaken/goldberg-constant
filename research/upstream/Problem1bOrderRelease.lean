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

end Goldberg1bOrderRelease

#print axioms Goldberg1bOrderRelease.multiplicity_iff
#print axioms Goldberg1bOrderRelease.admissible_iff
#print axioms Goldberg1bOrderRelease.radius_iff
#print axioms Goldberg1bOrderRelease.values_eq
#print axioms Goldberg1bOrderRelease.supremum_eq

#print axioms Goldberg1bOrderRelease.sharp_final
