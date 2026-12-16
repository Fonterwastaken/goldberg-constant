/-
Goldberg research bridge, using the pinned NoWanderingDomains
star-shaped primitive theorem. Compile under the upstream toolchain.
-/
import AnnulusLift
import NoWanderingDomains.Hyperbolic.WindingNumber.StarShapedPrimitive

namespace NoWanderingDomains
open Complex Set MeasureTheory

def goldberg_horizStrip (h : ℝ) : Set ℂ := {z | -h < z.im ∧ z.im < h}

theorem goldberg_horizStrip_open (h : ℝ) : IsOpen (goldberg_horizStrip h) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem goldberg_horizStrip_convex (h : ℝ) : Convex ℝ (goldberg_horizStrip h) := by
  intro x hx y hy a b ha hb hab
  change -h < x.im ∧ x.im < h at hx
  change -h < y.im ∧ y.im < h at hy
  change -h < (a • x+b • y).im ∧ (a • x+b • y).im < h
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
  have hbase : a*h+b*h=h := by rw [←add_mul,hab,one_mul]
  have hlo : 0 < a*(x.im+h)+b*(y.im+h) := by
    by_cases hpos : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos (by linarith [hx.1]))
        (mul_nonneg hb (by linarith [hy.1]))
    · have hpos' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (by linarith [hx.1]))
        (mul_pos hpos' (by linarith [hy.1]))
  have hhi : 0 < a*(h-x.im)+b*(h-y.im) := by
    by_cases hpos : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos (sub_pos.mpr hx.2))
        (mul_nonneg hb (sub_nonneg.mpr hy.2.le))
    · have hpos' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (sub_nonneg.mpr hx.2.le))
        (mul_pos hpos' (sub_pos.mpr hy.2))
  exact ⟨by linarith only [hbase,hlo],by linarith only [hbase,hhi]⟩

private theorem eq_of_deriv_zero_convex {U : Set ℂ} (hU : IsOpen U)
    (hc : Convex ℝ U) (P : ℂ → ℂ)
    (hP : ∀ z ∈ U, HasDerivAt P 0 z)
    {z w : ℂ} (hz : z∈U) (hw : w∈U) : P z=P w := by
  have hd : DifferentiableOn ℂ P U := fun q hq =>
    (hP q hq).differentiableAt.differentiableWithinAt
  have hfd : ∀ q ∈ U, fderivWithin ℂ P U q = 0 := by
    intro q hq
    have hh := (hP q hq).hasFDerivAt
    rw [ContinuousLinearMap.toSpanSingleton_zero] at hh
    exact hh.hasFDerivWithinAt.fderivWithin (hU.uniqueDiffWithinAt hq)
  exact hc.is_const_of_fderivWithin_eq_zero hd hfd hz hw

/-- The horizontal mean of a holomorphic 1-periodic function on a strip
is constant. This is the analytic mean theorem, not an assumed property
of the Fourier coefficients. -/
theorem goldberg_periodic_mean {h : ℝ} (hh : 0 < h) {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hper : ∀ z ∈ goldberg_horizStrip h, g (z+1)=g z) :
    ∃ c : ℂ, ∀ y : ℝ, -h<y → y<h →
      (∫ x in (0:ℝ)..1, g ((x:ℂ)+(y:ℂ)*Complex.I)) = c := by
  let U := goldberg_horizStrip h
  have hU : IsOpen U := goldberg_horizStrip_open h
  have hC : Convex ℝ U := goldberg_horizStrip_convex h
  have h0 : (0:ℂ)∈U := by change -h < (0:ℂ).im ∧ (0:ℂ).im < h; simp; linarith
  have hshift : ∀ z∈U, z+1∈U := by
    intro z hz
    change -h<z.im ∧ z.im<h at hz
    change -h<(z+1).im ∧ (z+1).im<h
    simpa using hz
  let P := Complex.starPrimitive 0 g
  have hP : ∀ z∈U, HasDerivAt P (g z) z :=
    fun z hz => Complex.hasDerivAt_starPrimitive hU (hC.starConvex h0) hd hz
  let D := fun z : ℂ => P (z+1)-P z
  have hD : ∀ z∈U, HasDerivAt D 0 z := by
    intro z hz
    have hd1 := (hP (z+1) (hshift z hz)).comp z ((hasDerivAt_id z).add_const 1)
    have hd2 := hd1.sub (hP z hz)
    change HasDerivAt D (g (z+1)*1-g z) z at hd2
    rw [hper z hz,mul_one,sub_self] at hd2
    exact hd2
  refine ⟨D 0,?_⟩
  intro y hylo hyhi
  let p : ℂ := (y:ℂ)*Complex.I
  have hp : p∈U := by
    change -h<p.im ∧ p.im<h
    simpa [p,Complex.mul_im] using And.intro hylo hyhi
  let Q := Complex.starPrimitive p g
  have hQ : ∀ z∈U, HasDerivAt Q (g z) z :=
    fun z hz => Complex.hasDerivAt_starPrimitive hU (hC.starConvex hp) hd hz
  have hPQ : ∀ z∈U, HasDerivAt (fun z => P z-Q z) 0 z := by
    intro z hz
    have hh := (hP z hz).sub (hQ z hz)
    change HasDerivAt (fun w : ℂ => P w-Q w) (g z-g z) z at hh
    rw [sub_self] at hh
    exact hh
  have he := eq_of_deriv_zero_convex hU hC (fun z => P z-Q z) hPQ
    (hshift p hp) hp
  have hQp : Q p=0 := by simp [Q,Complex.starPrimitive]
  have hQint : Q (p+1)=(∫ x in (0:ℝ)..1, g ((x:ℂ)+(y:ℂ)*Complex.I)) := by
    simpa [Q,p,add_comm] using Complex.starPrimitive_horizontal_eq_intervalIntegral g 0 1 y
  have hDp := eq_of_deriv_zero_convex hU hC D hD hp h0
  change P (p+1)-P p=D 0 at hDp
  rw [hQp,hQint] at he
  linear_combination -he+hDp

/-- Width cannot increase under a degree-one periodic holomorphic map of
strips. This is the width comparison used in R21B after deck conjugation. -/
theorem goldberg_strip_width {hs ht : ℝ} (hpos : 0 < hs) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (goldberg_horizStrip hs))
    (hmap : ∀ z ∈ goldberg_horizStrip hs, -ht<(F z).im ∧ (F z).im<ht)
    (hper : ∀ z ∈ goldberg_horizStrip hs, F (z+1)=F z+1) :
    hs≤ht := by
  let g := fun z : ℂ => F z-z
  have hg : DifferentiableOn ℂ g (goldberg_horizStrip hs) := hF.sub differentiableOn_id
  have hgp : ∀ z ∈ goldberg_horizStrip hs, g (z+1)=g z := by
    intro z hz
    simp only [g,hper z hz]
    ring
  obtain ⟨c,hc⟩ := goldberg_periodic_mean hpos hg hgp
  have hmean : ∀ y : ℝ, -hs<y → y<hs → -ht-y≤c.im ∧ c.im≤ht-y := by
    intro y hlo hhi
    let path := fun x : ℝ => (x:ℂ)+(y:ℂ)*Complex.I
    have hp : ∀ x : ℝ, path x∈goldberg_horizStrip hs := by
      intro x
      change -hs<(path x).im ∧ (path x).im<hs
      simpa [path,Complex.add_im,Complex.mul_im] using And.intro hlo hhi
    have hcont : ContinuousOn (fun x : ℝ => g (path x)) (Icc 0 1) :=
      hg.continuousOn.comp (by fun_prop) (fun x _ => hp x)
    have hint : IntervalIntegrable (fun x : ℝ => g (path x)) volume 0 1 :=
      hcont.intervalIntegrable_of_Icc (by norm_num)
    have him : (∫ x in (0:ℝ)..1, (g (path x)).im)=c.im := by
      have hh := Complex.imCLM.intervalIntegral_comp_comm hint
      simp only [Complex.imCLM_apply] at hh
      simpa [path,hc y hlo hhi] using hh
    have hintIm : IntervalIntegrable (fun x : ℝ => (g (path x)).im) volume 0 1 :=
      (Complex.continuous_im.comp_continuousOn hcont).intervalIntegrable_of_Icc (by norm_num)
    have hl : (∫ _x in (0:ℝ)..1, -ht-y) ≤ ∫ x in (0:ℝ)..1, (g (path x)).im := by
      apply intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _) hintIm
      intro x _
      have hx := (hmap (path x) (hp x)).1
      simp only [g,Complex.sub_im,path,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
        Complex.ofReal_re,Complex.I_im,Complex.I_re,zero_mul,mul_zero,mul_one,add_zero,zero_add]
      linarith
    have hu : (∫ x in (0:ℝ)..1, (g (path x)).im) ≤ ∫ _x in (0:ℝ)..1, ht-y := by
      apply intervalIntegral.integral_mono_on (by norm_num) hintIm (continuous_const.intervalIntegrable _ _)
      intro x _
      have hx := (hmap (path x) (hp x)).2
      simp only [g,Complex.sub_im,path,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
        Complex.ofReal_re,Complex.I_im,Complex.I_re,zero_mul,mul_zero,mul_one,add_zero,zero_add]
      linarith
    rw [him] at hl hu
    norm_num at hl hu
    exact ⟨by linarith only [hl],by linarith only [hu]⟩
  have ht0 : 0≤ht := by
    have hh := hmean 0 (by linarith) hpos
    linarith
  by_contra! hbad
  let y := (hs+ht)/2
  have hy : 0<y := by dsimp [y]; linarith
  have hy2 : y<hs := by dsimp [y]; linarith
  have h1 := (hmean y (by linarith) hy2).2
  have h2 := (hmean (-y) (by linarith) (by linarith)).1
  dsimp [y] at h1 h2
  linarith

end NoWanderingDomains
#print axioms NoWanderingDomains.goldberg_periodic_mean
#print axioms NoWanderingDomains.goldberg_strip_width
