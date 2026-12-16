import Goldberg.Problem1b

/- Exact multiplicity dichotomy used by the normal-family and cyclic-cover
   arguments. No compactness or uniformization is assumed here. -/
namespace Goldberg1bCount
open Goldberg1b Filter Set
open scoped BigOperators Topology

theorem order_one_deriv_ne {f : ℂ → ℂ} {a v : ℂ}
    (h : HasMultiplicity f v a 1) : deriv f a ≠ 0 := by
  rcases h with ⟨hA,hord⟩
  obtain ⟨g,hg,hg0,hlocal⟩ := hA.order_eq_nat_iff.mp hord
  have heq : f =ᶠ[𝓝 a] fun z => v+(z-a)*g z := by
    filter_upwards [hlocal] with z hz
    simp only [pow_one, smul_eq_mul] at hz
    linear_combination hz
  have hD : HasDerivAt (fun z : ℂ => v+(z-a)*g z) (g a) a := by
    have hh := ((hasDerivAt_id a).sub_const a).mul hg.differentiableAt.hasDerivAt
    simpa [id] using hh.const_add v
  rwa [(hD.congr_of_eventuallyEq heq).deriv]

theorem order_two_deriv_zero {f : ℂ → ℂ} {a v : ℂ}
    (h : HasMultiplicity f v a 2) : deriv f a = 0 := by
  rcases h with ⟨hA,hord⟩
  obtain ⟨g,hg,_,hlocal⟩ := hA.order_eq_nat_iff.mp hord
  have heq : f =ᶠ[𝓝 a] fun z => v+(z-a)^2*g z := by
    filter_upwards [hlocal] with z hz
    simp only [smul_eq_mul] at hz
    linear_combination hz
  have hD : HasDerivAt (fun z : ℂ => v+(z-a)^2*g z) 0 a := by
    have hh := (((hasDerivAt_id a).sub_const a).pow 2).mul hg.differentiableAt.hasDerivAt
    simpa [id] using hh.const_add v
  exact (hD.congr_of_eventuallyEq heq).deriv

/-- All 1-points are covered, and the total analytic order is partitioned
    either as 1+1 or as 2. Equal marked points are not silently discarded. -/
theorem ordered_one_points {f : ℂ → ℂ} (hf : CountedAdmissible f) :
    ∃ a b : ℂ, a ∈ disk ∧ b ∈ disk ∧ f a = 1 ∧ f b = 1 ∧
      ‖a‖ ≤ ‖b‖ ∧
      (∀ z ∈ disk, f z = 1 ↔ z = a ∨ z = b) ∧
      ((a = b ∧ HasMultiplicity f 1 a 2) ∨
       (a ≠ b ∧ HasMultiplicity f 1 a 1 ∧ HasMultiplicity f 1 b 1)) := by
  classical
  rcases hf with ⟨_,_,_,_,_,s,m,hs,hm,ht⟩
  have hcard : s.card ≤ 2 := by
    calc
      s.card = ∑ z ∈ s, (1 : ℕ) := by simp
      _ ≤ ∑ z ∈ s, m z := Finset.sum_le_sum (fun z hz => (hm z hz).1)
      _ = 2 := ht
  have hn : s.Nonempty := by
    by_contra h
    have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at ht
  have hp := Finset.card_pos.mpr hn
  have hc : s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with hc | hc
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hc
    have ha : a ∈ ({a} : Finset ℂ) := by simp
    have ha' := (hs a).mp ha
    have hma := (hm a ha).2
    have h2 : m a = 2 := by simpa using ht
    rw [h2] at hma
    refine ⟨a,a,ha'.1,ha'.1,ha'.2,ha'.2,le_rfl,?_,Or.inl ⟨rfl,hma⟩⟩
    intro z hz
    constructor
    · intro h
      have hh := (hs z).mpr ⟨hz,h⟩
      exact Or.inl (Finset.mem_singleton.mp hh)
    · rintro (rfl | rfl) <;> exact ha'.2
  · obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hc
    have hu : u ∈ ({u,v} : Finset ℂ) := by simp
    have hv : v ∈ ({u,v} : Finset ℂ) := by simp
    have hu' := (hs u).mp hu
    have hv' := (hs v).mp hv
    have hsum : m u + m v = 2 := by simpa [huv] using ht
    have hmup := (hm u hu).1
    have hmvp := (hm v hv).1
    have hu1 : m u = 1 := by omega
    have hv1 : m v = 1 := by omega
    have hmu := (hm u hu).2
    have hmv := (hm v hv).2
    rw [hu1] at hmu
    rw [hv1] at hmv
    have he : ∀ z ∈ disk, f z = 1 ↔ z = u ∨ z = v := by
      intro z hz
      constructor
      · intro h
        have hh := (hs z).mpr ⟨hz,h⟩
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hh
      · rintro (rfl | rfl)
        · exact hu'.2
        · exact hv'.2
    rcases le_total ‖u‖ ‖v‖ with h | h
    · exact ⟨u,v,hu'.1,hv'.1,hu'.2,hv'.2,h,he,Or.inr ⟨huv,hmu,hmv⟩⟩
    · refine ⟨v,u,hv'.1,hu'.1,hv'.2,hu'.2,h,?_,Or.inr ⟨huv.symm,hmv,hmu⟩⟩
      intro z hz
      exact (he z hz).trans or_comm

/-- If a smaller closed disk contains exactly one simple 1-point, the
    second marked point must lie outside it. This is the exact combinatorial
    step in the degeneration proof after the contraction argument. -/
theorem outer_one_point_escapes {f : ℂ → ℂ} (hf : CountedAdmissible f)
    (r : ℝ) (hr : r < 1)
    (a : ℂ) (ha : ‖a‖ ≤ r) (ha1 : f a = 1) (had : deriv f a ≠ 0)
    (hu : ∀ z : ℂ, ‖z‖ ≤ r → f z = 1 → z = a) :
    ∃ b : ℂ, b ∈ disk ∧ r < ‖b‖ ∧ f b = 1 ∧
      HasMultiplicity f 1 b 1 ∧
      (∀ z ∈ disk, f z = 1 ↔ z = a ∨ z = b) := by
  obtain ⟨u,v,hum,hvm,hu1,hv1,ho,hex,hcases⟩ := ordered_one_points hf
  have ham : a ∈ disk := lt_of_le_of_lt ha hr
  rcases (hex a ham).mp ha1 with hau | hav
  · subst u
    rcases hcases with ⟨_,ht⟩ | ⟨hne,_,hb⟩
    · exact False.elim (had (order_two_deriv_zero ht))
    · have hvr : r < ‖v‖ := by
        by_contra! h
        exact hne (hu v h hv1).symm
      exact ⟨v,hvm,hvr,hv1,hb,hex⟩
  · subst v
    have hur : ‖u‖ ≤ r := ho.trans ha
    have hua := hu u hur hu1
    subst u
    rcases hcases with ⟨_,ht⟩ | ⟨hne,_,_⟩
    · exact False.elim (had (order_two_deriv_zero ht))
    · exact False.elim (hne rfl)

/-- A nonzero derivative at a zero of f-v gives analytic order one,
    rather than an informal identification of the multiplicity. -/
theorem derivative_nonzero_order_one {f : ℂ → ℂ} {a v : ℂ}
    (hA : AnalyticAt ℂ f a) (hfv : f a = v) (hd : deriv f a ≠ 0) :
    HasMultiplicity f v a 1 := by
  classical
  let hG : AnalyticAt ℂ (fun z => f z-v) a := hA.sub analyticAt_const
  have hn : hG.order ≠ ⊤ := by
    intro ht
    have he := hG.order_eq_top_iff.mp ht
    have heq : f =ᶠ[𝓝 a] fun _ : ℂ => v := by
      filter_upwards [he] with z hz
      exact sub_eq_zero.mp hz
    exact hd (((hasDerivAt_const a v).congr_of_eventuallyEq heq).deriv)
  obtain ⟨g,hg,hg0,hgEq⟩ := hG.order_ne_top_iff.mp hn
  let n := hG.order.toNat
  have hEq : f =ᶠ[𝓝 a] fun z => v+(z-a)^n*g z := by
    filter_upwards [hgEq] with z hz
    simp only [smul_eq_mul] at hz
    change f z = v+(z-a)^n*g z
    linear_combination hz
  have hnp : n ≠ 0 := by
    intro hz
    have he := hEq.self_of_nhds
    change f a = v+(a-a)^n*g a at he
    rw [hfv,hz,pow_zero,one_mul] at he
    exact hg0 (by linear_combination -he)
  have hn1 : n = 1 := by
    by_contra hne
    have hn2 : 2 ≤ n := by omega
    have hnm : n-1 ≠ 0 := by omega
    have hh := ((((hasDerivAt_id a).sub_const a).pow n).mul hg.differentiableAt.hasDerivAt).const_add v
    have hd0 : HasDerivAt (fun z : ℂ => v+(z-a)^n*g z) 0 a := by
      simpa [id,zero_pow hnp,zero_pow hnm] using hh
    exact hd ((hd0.congr_of_eventuallyEq hEq).deriv)
  refine ⟨hG,?_⟩
  have hc := ENat.coe_toNat hn
  change (n : ENat) = hG.order at hc
  rw [← hc,hn1]

/-- Every function in the simple-root version of the problem belongs to
    the exact counted version. In particular the analytic lower-family
    construction only needs to establish simple derivative roots. -/
theorem simple_admissible_counted {f : ℂ → ℂ} (hf : AdmissibleSimple f) :
    CountedAdmissible f := by
  classical
  rcases hf with ⟨hd,h0,hd0,hz,a,b,ha,hb,hab,he,hda,hdb⟩
  have hOpen : IsOpen disk := by
    have h : disk = Metric.ball (0 : ℂ) 1 := by
      ext z
      simp [disk,Metric.mem_ball,dist_zero_right]
    rw [h]
    exact Metric.isOpen_ball
  have hAnalytic (z : ℂ) (hzmem : z ∈ disk) : AnalyticAt ℂ f z :=
    hd.analyticAt (hOpen.mem_nhds hzmem)
  have h0mem : (0 : ℂ) ∈ disk := by simp [disk]
  have hma : HasMultiplicity f 1 a 1 :=
    derivative_nonzero_order_one (hAnalytic a ha) ((he a ha).mpr (Or.inl rfl)) hda
  have hmb : HasMultiplicity f 1 b 1 :=
    derivative_nonzero_order_one (hAnalytic b hb) ((he b hb).mpr (Or.inr rfl)) hdb
  refine ⟨hd,h0,hd0,derivative_nonzero_order_one (hAnalytic 0 h0mem) h0 hd0,hz,
    {a,b},fun _ => 1,?_,?_,?_⟩
  · intro z
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · subst z
        exact ⟨ha,(he _ ha).mpr (Or.inl rfl)⟩
      · subst z
        exact ⟨hb,(he _ hb).mpr (Or.inr rfl)⟩
    · rintro ⟨hm,h1⟩
      exact (he z hm).mp h1
  · intro z hzmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hzmem
    rcases hzmem with rfl | rfl
    · exact ⟨Nat.zero_lt_one,hma⟩
    · exact ⟨Nat.zero_lt_one,hmb⟩
  · simp [hab]

end Goldberg1bCount

#print axioms Goldberg1bCount.order_one_deriv_ne
#print axioms Goldberg1bCount.order_two_deriv_zero
#print axioms Goldberg1bCount.ordered_one_points
#print axioms Goldberg1bCount.outer_one_point_escapes

#print axioms Goldberg1bCount.derivative_nonzero_order_one
#print axioms Goldberg1bCount.simple_admissible_counted
