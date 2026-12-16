import Goldberg.Problem1bRadius
import Goldberg.Problem1bPortable

/- Exact equivalence between the portable local-factorization model and the
   original v4.19 Mathlib analytic-order model. -/
namespace Goldberg1bModelEquiv
open Filter Set
open scoped Topology BigOperators

theorem multiplicity_iff (f : ℂ → ℂ) (v a : ℂ) (n : ℕ) :
    Goldberg1b.HasMultiplicity f v a n ↔ Goldberg1bPortable.HasMultiplicity f v a n := by
  constructor
  · rintro ⟨hA,horder⟩
    obtain ⟨g,hg,hg0,he⟩ := hA.order_eq_nat_iff.mp horder
    refine ⟨g,hg,hg0,?_⟩
    simpa only [smul_eq_mul] using he
  · rintro ⟨g,hg,hg0,he⟩
    have hprod : AnalyticAt ℂ (fun z : ℂ => (z-a)^n*g z) a :=
      ((analyticAt_id.sub analyticAt_const).pow n).mul hg
    have he' : (fun z : ℂ => (z-a)^n*g z) =ᶠ[𝓝 a] (fun z => f z-v) := by
      filter_upwards [he] with z hz
      exact hz.symm
    have hA : AnalyticAt ℂ (fun z => f z-v) a := hprod.congr he'
    refine ⟨hA,hA.order_eq_nat_iff.mpr ⟨g,hg,hg0,?_⟩⟩
    simpa only [smul_eq_mul] using he

theorem admissible_iff (f : ℂ → ℂ) :
    Goldberg1b.CountedAdmissible f ↔ Goldberg1bPortable.Admissible f := by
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
    Goldberg1bRadius.RadiusClass r f ↔ Goldberg1bPortable.RadiusClass r f := by
  exact and_congr (admissible_iff f) Iff.rfl

theorem values_eq (r : ℝ) : Goldberg1bRadius.Values r = Goldberg1bPortable.Values r := by
  ext d
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨f,(radius_iff r f).mp hf,he⟩
  · rintro ⟨f,hf,he⟩
    exact ⟨f,(radius_iff r f).mpr hf,he⟩

theorem supremum_eq (r : ℝ) : Goldberg1bRadius.M r = Goldberg1bPortable.M r := by
  unfold Goldberg1bRadius.M Goldberg1bPortable.M
  rw [values_eq]

end Goldberg1bModelEquiv

#print axioms Goldberg1bModelEquiv.multiplicity_iff
#print axioms Goldberg1bModelEquiv.admissible_iff
#print axioms Goldberg1bModelEquiv.radius_iff
#print axioms Goldberg1bModelEquiv.values_eq
#print axioms Goldberg1bModelEquiv.supremum_eq
