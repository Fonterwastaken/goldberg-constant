import Problem1bPortable
import Problem1bAnalytic
import Problem1bGlobalDegeneration

/- Same exact factorization model as the verified v4.19 equivalence;
   port of the previously verified local lemmas to the modular toolchain. -/
namespace Goldberg1bPortable
open Filter Set Metric Goldberg1bAnalytic NoWanderingDomains
open scoped Topology BigOperators

def AdmissibleSimple (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f disk ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 ∧
  (∀ z ∈ disk, f z = 0 → z = 0) ∧
  ∃ a b : ℂ, a ∈ disk ∧ b ∈ disk ∧ a ≠ b ∧
    (∀ z ∈ disk, f z = 1 ↔ z = a ∨ z = b) ∧
    deriv f a ≠ 0 ∧ deriv f b ≠ 0


theorem order_one_deriv_ne {f : ℂ → ℂ} {a v : ℂ}
    (h : HasMultiplicity f v a 1) : deriv f a ≠ 0 := by
  obtain ⟨g,hg,hg0,hlocal⟩ := h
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
  obtain ⟨g,hg,_,hlocal⟩ := h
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
theorem ordered_one_points {f : ℂ → ℂ} (hf : Admissible f) :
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
theorem outer_one_point_escapes {f : ℂ → ℂ} (hf : Admissible f)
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


theorem derivative_nonzero_order_one {f : ℂ → ℂ} {a v : ℂ}
    (hA : AnalyticAt ℂ f a) (hfv : f a = v) (hd : deriv f a ≠ 0) :
    HasMultiplicity f v a 1 := by
  have hG : AnalyticAt ℂ (fun z => f z-v) a := hA.sub analyticAt_const
  have ho : analyticOrderAt (fun z => f z-v) a = (1:ℕ) := by
    simpa [hfv] using hA.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
  obtain ⟨g,hg,hg0,hEq⟩ := hG.analyticOrderAt_eq_natCast.mp ho
  exact ⟨g,hg,hg0,by simpa only [smul_eq_mul] using hEq⟩

/-- Every function in the simple-root version of the problem belongs to
    the exact counted version. In particular the analytic lower-family
    construction only needs to establish simple derivative roots. -/
theorem simple_admissible_counted {f : ℂ → ℂ} (hf : AdmissibleSimple f) :
    Admissible f := by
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


noncomputable def factor (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then deriv f 0 else f z / z

theorem disk_open : IsOpen disk := by
  have h : disk = Metric.ball (0 : ℂ) 1 := by
    ext z
    simp [disk, Metric.mem_ball, dist_zero_right]
  rw [h]
  exact Metric.isOpen_ball

/-- Removal of the unique simple zero, with the correct derivative at zero.
    The local factorization uses Mathlib's actual analytic vanishing order. -/
theorem simple_zero_factorization (f : ℂ → ℂ) (hf : Admissible f) :
    DifferentiableOn ℂ (factor f) disk ∧
    (∀ z ∈ disk, factor f z ≠ 0) ∧
    (∀ z ∈ disk, f z = z * factor f z) ∧
    factor f 0 = deriv f 0 := by
  rcases hf with ⟨hd,h0,hd0,⟨g,hg,hg0,hlocal⟩,hz,_⟩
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


noncomputable def reciprocalFactor (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (factor f z)⁻¹

theorem reciprocal_factor_properties (f : ℂ → ℂ) (hf : Admissible f) :
    DifferentiableOn ℂ (reciprocalFactor f) disk ∧
    (∀ z ∈ disk, reciprocalFactor f z ≠ 0) ∧
    (∀ z ∈ disk, f z = z / reciprocalFactor f z) ∧
    reciprocalFactor f 0 = (deriv f 0)⁻¹ := by
  obtain ⟨hd,hn,hEq,h0⟩ := simple_zero_factorization f hf
  refine ⟨hd.inv hn,?_,?_,?_⟩
  · intro z hz
    exact inv_ne_zero (hn z hz)
  · intro z hz
    rw [reciprocalFactor,div_inv_eq_mul]
    exact hEq z hz
  · rw [reciprocalFactor,h0]

theorem exact_local_escape (f : ℂ → ℂ) (hf : Admissible f)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ∀ z ∈ closedBall (0 : ℂ) r, ‖reciprocalFactor f z‖ < r)
    (hder : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv (reciprocalFactor f) z‖ ≤ 1/2) :
    ∃ a b : ℂ, ‖a‖ < r ∧ r < ‖b‖ ∧ b ∈ disk ∧
      f a = 1 ∧ f b = 1 ∧
      HasMultiplicity f 1 a 1 ∧ HasMultiplicity f 1 b 1 ∧
      (∀ z ∈ disk, f z = 1 ↔ z = a ∨ z = b) := by
  obtain ⟨hd,hn,hEq,_⟩ := reciprocal_factor_properties f hf
  have hsub : closedBall (0 : ℂ) r ⊆ disk := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact hz.trans_lt hr1
  obtain ⟨a,ha,ha1,had,hu⟩ := unique_simple_one_point_disk (reciprocalFactor f) r hr
    (fun z hz => hd.differentiableAt (disk_open.mem_nhds (hsub hz)))
    hsmall hder (fun z hz => hn z (hsub hz))
  have ham : a ∈ disk := ha.trans hr1
  have hfa : f a = 1 := (hEq a ham).trans ha1
  have hD : deriv f a ≠ 0 := by
    have he : f =ᶠ[𝓝 a] fun z => z / reciprocalFactor f z := by
      filter_upwards [disk_open.mem_nhds ham] with z hz
      exact hEq z hz
    have hdiff : DifferentiableAt ℂ (fun z : ℂ => z / reciprocalFactor f z) a :=
      differentiableAt_id.div (hd.differentiableAt (disk_open.mem_nhds ham)) (hn a ham)
    rw [(hdiff.hasDerivAt.congr_of_eventuallyEq he).deriv]
    exact had
  have hUnique : ∀ z : ℂ, ‖z‖ ≤ r → f z = 1 → z = a := by
    intro z hz h1
    have hz' : z ∈ closedBall (0 : ℂ) r := by rwa [mem_closedBall,dist_zero_right]
    apply (hu z hz').mp
    rw [← hEq z (hsub hz')]
    exact h1
  obtain ⟨b,hb,hbr,hb1,hbm,hex⟩ := outer_one_point_escapes hf r hr1 a ha.le hfa hD hUnique
  have hAm : AnalyticAt ℂ f a := hf.1.analyticAt (disk_open.mem_nhds ham)
  exact ⟨a,b,ha,hbr,hb,hfa,hb1,derivative_nonzero_order_one hAm hfa hD,hbm,hex⟩

/-- Two distinct 1-points in the required radius are enough to construct the
    literal counted class, with no additional multiplicity assumption. -/
theorem radius_witness_of_simple (f : ℂ → ℂ) (hf : AdmissibleSimple f)
    (r : ℝ) (h : ∀ z ∈ disk, f z = 1 → ‖z‖ ≤ r) :
    Admissible f ∧ ∀ z ∈ disk, f z = 1 → ‖z‖ ≤ r :=
  ⟨simple_admissible_counted hf,h⟩

/-- Smallness of the reciprocal factor on a single circle suffices for
    the exact inner/outer 1-point split. The derivative control is proved
    by the maximum principle and Cauchy's estimate, not postulated. -/
theorem circle_smallness_escape (f : ℂ → ℂ) (hf : Admissible f)
    (r R e : ℝ) (hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (her : e < r) (heD : e ≤ (R-r)/2)
    (hs : ∀ z ∈ sphere (0 : ℂ) R, ‖reciprocalFactor f z‖ ≤ e) :
    ∃ a b : ℂ, ‖a‖ < r ∧ r < ‖b‖ ∧ b ∈ disk ∧
      f a = 1 ∧ f b = 1 ∧
      HasMultiplicity f 1 a 1 ∧ HasMultiplicity f 1 b 1 ∧
      (∀ z ∈ disk, f z = 1 ↔ z = a ∨ z = b) := by
  obtain ⟨hd,_,_,_⟩ := reciprocal_factor_properties f hf
  have hRp : 0 < R := hr.trans hrR
  have hsub : closedBall (0 : ℂ) R ⊆ disk := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact hz.trans_lt hR
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) :
      ‖reciprocalFactor f z‖ ≤ e := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hd.diffContOnCl_ball hsub)
      (fun w hw => hs w (frontier_ball_subset_sphere hw))
    rwa [closure_ball _ hRp.ne']
  have hsmall (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
      ‖reciprocalFactor f z‖ < r :=
    (hb z (closedBall_subset_closedBall hrR.le hz)).trans_lt her
  have hder (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
      ‖deriv (reciprocalFactor f) z‖ ≤ 1/2 := by
    have hsubz : closedBall z (R-r) ⊆ closedBall (0 : ℂ) R := by
      intro w hw
      rw [mem_closedBall] at hw hz ⊢
      exact (dist_triangle w z 0).trans (by linarith)
    have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (sub_pos.mpr hrR) (hd.diffContOnCl_ball (hsubz.trans hsub))
      (fun w hw => hb w (hsubz (sphere_subset_closedBall hw)))
    exact hbound.trans ((div_le_iff₀ (sub_pos.mpr hrR)).mpr (by linarith))
  exact exact_local_escape f hf r hr (hrR.trans hR) hsmall hder



/-- Uniform reciprocal smallness for the literal portable class. -/
theorem admissible_global_smallness (r e : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (he : 0 < e) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : ℂ → ℂ, Admissible f →
      D < ‖deriv f 0‖ → ∀ z ∈ closedBall (0 : ℂ) r, ‖reciprocalFactor f z‖ ≤ e := by
  obtain ⟨D,hD,h⟩ := goldberg_global_reciprocal_smallness r e hr hr1 he
  refine ⟨D,hD,?_⟩
  intro f hf hlarge
  obtain ⟨a,b,ha,hb,ha1,hb1,hab,hex,_⟩ := ordered_one_points hf
  obtain ⟨hg,hn,hEq,_⟩ := reciprocal_factor_properties f hf
  have hU : disk = ball (0 : ℂ) 1 := by ext z; simp [disk,mem_ball,dist_zero_right]
  apply h f (reciprocalFactor f) a b
  · rw [← hU]; exact hf.1
  · rw [← hU]; exact hg
  · rw [← hU]; exact hf.2.2.2.2.1
  · rw [← hU]; exact fun z hz hz1 => (hex z hz).mp hz1
  · rw [← hU]
    intro z hz
    rw [hEq z hz]
    field_simp [hn z hz]
  · exact hlarge

/-- Global degeneration with the exact two-point count. All assumptions
    are solely class membership and sufficiently large derivative. -/
theorem admissible_global_escape (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : ℂ → ℂ, Admissible f →
      D < ‖deriv f 0‖ →
      ∃ a b : ℂ, ‖a‖ < r ∧ r < ‖b‖ ∧ b ∈ disk ∧
        f a = 1 ∧ f b = 1 ∧ HasMultiplicity f 1 a 1 ∧ HasMultiplicity f 1 b 1 ∧
        (∀ z ∈ disk, f z = 1 ↔ z = a ∨ z = b) := by
  let R := (r+1)/2
  have hrR : r < R := by dsimp [R]; linarith
  have hR : R < 1 := by dsimp [R]; linarith
  let e := min (r/2) ((R-r)/2)
  have he : 0 < e := lt_min (half_pos hr) (half_pos (sub_pos.mpr hrR))
  obtain ⟨D,hD,h⟩ := admissible_global_smallness R e (hr.trans hrR) hR he
  refine ⟨D,hD,?_⟩
  intro f hf hlarge
  apply circle_smallness_escape f hf r R e hr hrR hR
  · exact (min_le_left _ _).trans_lt (by linarith)
  · exact min_le_right _ _
  · intro z hz
    exact h f hf hlarge z (sphere_subset_closedBall hz)

/-- Finite derivative supremum at every fixed radius below one, including
    possible empty radius classes. -/
theorem radius_values_bounded (r : ℝ) (hr1 : r < 1) : BddAbove (Values r) := by
  let s := (max r 0+1)/2
  have hs : 0 < s := by dsimp [s]; linarith [le_max_right r 0]
  have hrs : r < s := by
    have hh : max r 0 < 1 := max_lt hr1 zero_lt_one
    dsimp [s]
    linarith [le_max_left r 0]
  have hs1 : s < 1 := by dsimp [s]; linarith [max_lt hr1 zero_lt_one]
  obtain ⟨D,hD,h⟩ := admissible_global_escape s hs hs1
  refine ⟨D,?_⟩
  rintro d ⟨f,hf,rfl⟩
  by_contra! hlarge
  obtain ⟨a,b,ha,hb,hbU,ha1,hb1,_,_,_⟩ := h f hf.1 hlarge
  exact (not_lt_of_ge (hf.2 b hbU hb1)) (hrs.trans hb)

end Goldberg1bPortable

#print axioms Goldberg1bPortable.order_one_deriv_ne
#print axioms Goldberg1bPortable.order_two_deriv_zero
#print axioms Goldberg1bPortable.ordered_one_points
#print axioms Goldberg1bPortable.outer_one_point_escapes
#print axioms Goldberg1bPortable.derivative_nonzero_order_one
#print axioms Goldberg1bPortable.simple_admissible_counted
#print axioms Goldberg1bPortable.simple_zero_factorization
#print axioms Goldberg1bPortable.reciprocal_factor_properties
#print axioms Goldberg1bPortable.exact_local_escape
#print axioms Goldberg1bPortable.circle_smallness_escape
#print axioms Goldberg1bPortable.admissible_global_smallness
#print axioms Goldberg1bPortable.admissible_global_escape
#print axioms Goldberg1bPortable.radius_values_bounded
