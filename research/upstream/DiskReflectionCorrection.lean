import ActualSmoothStraighten
import NoWanderingDomains.QC.MRMT.Uniqueness
import Mathlib.Analysis.Complex.RemovableSingularity

namespace NoWanderingDomains
open Complex Metric Set Filter MeasureTheory
open scoped ComplexConjugate Topology ContDiff ENNReal NNReal
noncomputable section

def r81_J (z : ℂ) : ℂ := conj (z⁻¹)

theorem r81_J_involution : Function.Involutive r81_J := by
  intro z
  simp [r81_J,map_inv₀]

theorem r81_J_norm (z : ℂ) : ‖r81_J z‖=‖z‖⁻¹ := by
  simp [r81_J]

theorem r81_J_ne (z : ℂ) (hz : z≠0) : r81_J z≠0 := by
  simpa [r81_J] using hz

theorem r81_J_real_diff (z : ℂ) (hz : z≠0) :
    DifferentiableAt ℝ r81_J z := by
  have hd : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) z :=
    (hasDerivAt_inv hz).differentiableAt
  have hc : DifferentiableAt ℝ (fun w : ℂ => conj w) (z⁻¹) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt
  exact hc.comp z (differentiableAt_complex_iff_differentiableAt_real.mp hd).1

theorem r81_J_wirtinger (z : ℂ) (hz : z≠0) :
    dz r81_J z=0 ∧ dzbar r81_J z=-((conj z)^2)⁻¹ := by
  have hd : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) z :=
    (hasDerivAt_inv hz).differentiableAt
  unfold r81_J
  rw [dz_conj,dzbar_conj,dzbar_eq_zero_of_differentiableAt hd,
    dz_eq_deriv_of_differentiableAt hd,(hasDerivAt_inv hz).deriv]
  simp [map_inv₀]

/-- Reflection of a genuine smooth map across the unit circle.
The coefficient transformation is derived from Wirtinger calculus. -/
theorem r81_reflected_equation (F μ : ℂ → ℂ) (z : ℂ) (hz : z≠0)
    (hF : DifferentiableAt ℝ F (r81_J z)) (hF0 : F (r81_J z)≠0)
    (hμ : dzbar F (r81_J z)=μ (r81_J z)*dz F (r81_J z))
    (hs : μ z=(z/conj z)^2*conj (μ (r81_J z))) :
    dzbar (fun w => r81_J (F (r81_J w))) z =
      μ z*dz (fun w => r81_J (F (r81_J w))) z := by
  have hJ := r81_J_real_diff z hz
  have hL := r81_J_real_diff (F (r81_J z)) hF0
  have hD := hF.comp z hJ
  have hj := r81_J_wirtinger z hz
  have hl := r81_J_wirtinger (F (r81_J z)) hF0
  have hc : conj z≠0 := by simpa using hz
  have he : -((conj z)^2)⁻¹ =
      (z/conj z)^2*conj (-((conj z)^2)⁻¹) := by
    rw [map_neg,map_inv₀,map_pow,Complex.conj_conj]
    field_simp [hz,hc] <;> ring
  change dzbar (fun w => r81_J ((F ∘ r81_J) w)) z = μ z * dz (fun w => r81_J ((F ∘ r81_J) w)) z
  rw [dzbar_comp hD hL,dz_comp hD hL]
  simp only [Function.comp_apply]
  rw [hl.1,hl.2]
  have hdz := dz_comp hJ hF
  have hdb := dzbar_comp hJ hF
  change dz (F ∘ r81_J) z = _ at hdz
  change dzbar (F ∘ r81_J) z = _ at hdb
  rw [hdz,hdb,hj.1,hj.2]
  simp only [zero_mul,zero_add,map_mul,hμ]
  rw [hs]
  calc
    _ = -((conj (F (r81_J z)))^2)⁻¹ *
      (conj (μ (r81_J z))*conj (dz F (r81_J z))*(-((conj z)^2)⁻¹)) := by ring
    _ = _ := by
      conv_lhs => rw [he]
      ring

/-- A homeomorphism of the plane fixing 0 has a continuous
circle-reflected conjugate at 0. Compactness of inverse images
proves this directly; no differentiability at infinity is assumed. -/
theorem r81_reflected_continuous_zero (e : ℂ ≃ₜ ℂ) (h0 : e 0=0) :
    ContinuousAt (fun z => r81_J (e (r81_J z))) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hK : IsCompact (e.symm '' closedBall (0:ℂ) ε⁻¹) :=
    (isCompact_closedBall _ _).image e.symm.continuous
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  let M := max R 0+1
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨M⁻¹,inv_pos.mpr hM,?_⟩
  intro z hz
  have hbase : r81_J (e (r81_J 0))=0 := by simp [r81_J,h0]
  rw [hbase,dist_zero_right]
  by_cases hz0 : z=0
  · rw [hz0,hbase,norm_zero]; exact hε
  have hzN : 0<‖z‖ := norm_pos_iff.mpr hz0
  have hz' : ‖z‖<M⁻¹ := by simpa only [dist_zero_right] using hz
  have hfar : R<‖r81_J z‖ := by
    rw [r81_J_norm]
    have hh := (inv_lt_inv₀ (inv_pos.mpr hM) hzN).2 hz'
    rw [inv_inv] at hh
    have hRM : R<M := by
      dsimp [M]
      linarith [le_max_left R 0]
    exact hRM.trans hh
  have hfar' : ε⁻¹<‖e (r81_J z)‖ := by
    by_contra! hbad
    have hm : r81_J z∈e.symm '' closedBall (0:ℂ) ε⁻¹ := by
      refine ⟨e (r81_J z),?_,e.symm_apply_apply _⟩
      simpa only [mem_closedBall,dist_zero_right] using hbad
    have hh := hR hm
    rw [mem_closedBall,dist_zero_right] at hh
    exact (not_le_of_gt hfar) hh
  rw [r81_J_norm]
  have hi := inv_lt_inv₀ (lt_trans (inv_pos.mpr hε) hfar') (inv_pos.mpr hε)
  simpa only [inv_inv] using hi.mpr hfar'

/-- Reflection uniqueness for smooth normalized solutions on the
actual plane. The reflected transition is entire by removal at 0,
then affine and fixes both 0 and 1. -/
theorem r81_normalized_commutes (e : ℂ ≃ₜ ℂ) (μ : ℂ → ℂ)
    (h0 : e 0=0) (h1 : e 1=1)
    (he : ∀ z,DifferentiableAt ℝ e z)
    (hi : ∀ z,DifferentiableAt ℝ e.symm z)
    (hd : ∀ z,dz e z≠0)
    (hμ : ∀ z,‖μ z‖<1)
    (hb : ∀ z,dzbar e z=μ z*dz e z)
    (hs : ∀ z≠0,μ z=(z/conj z)^2*conj (μ (r81_J z))) :
    ∀ z,e (r81_J z)=r81_J (e z) := by
  let R : ℂ → ℂ := fun z => r81_J (e (r81_J z))
  let Q : ℂ → ℂ := fun w => R (e.symm w)
  have he0 : e.symm 0=0 := by
    apply e.injective
    rw [e.apply_symm_apply,h0]
  have he1 : e.symm 1=1 := by
    apply e.injective
    rw [e.apply_symm_apply,h1]
  have hR0 : R 0=0 := by simp [R,r81_J,h0]
  have hR1 : R 1=1 := by simp [R,r81_J,h1]
  have hQ0 : Q 0=0 := by simp [Q,he0,hR0]
  have hQ1 : Q 1=1 := by simp [Q,he1,hR1]
  have hQc : ContinuousAt Q 0 := by
    have hc := r81_reflected_continuous_zero e h0
    have hc' : ContinuousAt R (e.symm 0) := by simpa [R,he0] using hc
    exact hc'.comp e.symm.continuous.continuousAt
  have hQd (w : ℂ) (hw : w≠0) : DifferentiableAt ℂ Q w := by
    let z := e.symm w
    have hz : z≠0 := by
      intro h
      have hh := congrArg e h
      exact hw (by simpa [z,h0] using hh)
    have hE : e (r81_J z)≠0 := by
      intro h
      exact r81_J_ne z hz (e.injective (h.trans h0.symm))
    have hR : DifferentiableAt ℝ R z := by
      change DifferentiableAt ℝ (r81_J ∘ (e ∘ r81_J)) z
      exact (r81_J_real_diff (e (r81_J z)) hE).comp z ((he (r81_J z)).comp z (r81_J_real_diff z hz))
    have hcomp : (fun a => Q (e a))=R := by funext a; simp [Q]
    have hq : DifferentiableAt ℝ Q (e z) := by
      have hR' : DifferentiableAt ℝ R (e.symm (e z)) := by simpa using hR
      exact hR'.comp (e z) (hi _)
    have hb' : dzbar (fun a => Q (e a)) z=μ z*dz (fun a => Q (e a)) z := by
      rw [hcomp]
      exact r81_reflected_equation e μ z hz (he _) hE (hb _) (hs z hz)
    have h := r59_smooth_cancel e Q z (μ z) (he z) hq (hμ z) (hd z) (hb z) hb'
    simpa [z] using h
  have hQent : Differentiable ℂ Q := by
    have hpun : DifferentiableOn ℂ Q ((Set.univ : Set ℂ) \ {0}) := by
      intro w hw
      exact (hQd w (by simpa using hw.2)).differentiableWithinAt
    have h := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Filter.univ_mem : (Set.univ : Set ℂ)∈𝓝 (0:ℂ))).mp ⟨hpun,hQc⟩
    exact differentiableOn_univ.mp h
  have hQinj : Function.Injective Q :=
    r81_J_involution.injective.comp (e.injective.comp
      (r81_J_involution.injective.comp e.symm.injective))
  obtain ⟨a,b,ha,hQ⟩ := eq_affine_of_differentiable_of_injective hQent hQinj
  have hb0 : b=0 := by
    have hh := congrFun hQ 0
    simpa [hQ0] using hh.symm
  have ha1 : a=1 := by
    have hh := congrFun hQ 1
    simpa [hQ1,hb0] using hh.symm
  intro z
  have hh := congrFun hQ (e z)
  have heq : r81_J (e (r81_J z))=e z := by
    simpa [Q,R,ha1,hb0] using hh
  have hh' := congrArg r81_J heq
  rw [r81_J_involution (e (r81_J z))] at hh'
  exact hh'


theorem r81_J_fixed_circle (z : ℂ) (hz : z≠0) :
    r81_J z=z ↔ ‖z‖=1 := by
  constructor
  · intro h
    have hh := congrArg (fun w : ℂ => ‖w‖) h
    rw [r81_J_norm] at hh
    have hn : 0<‖z‖ := norm_pos_iff.mpr hz
    have hsq : ‖z‖^2=1 := by
      calc
        ‖z‖^2=‖z‖*‖z‖ := by ring
        _=‖z‖⁻¹*‖z‖ := by rw [hh]
        _=1 := inv_mul_cancel₀ hn.ne'
    have hprod : (‖z‖-1)*(‖z‖+1)=0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hprod with h|h <;> linarith only [h,hn]
  · intro hn
    have hc : conj z≠0 := by simpa using hz
    have he : z*conj z=1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
      norm_num
    unfold r81_J
    rw [map_inv₀]
    have hh : (1:ℂ)/conj z=z := by
      apply (div_eq_iff hc).2
      exact he.symm
    simpa only [one_div] using hh

/-- Circle commutation and a fixed origin force the entire disk
to be preserved, not just its boundary. -/
theorem r81_disk_of_commutes (e : ℂ ≃ₜ ℂ) (h0 : e 0=0)
    (hc : ∀ z,e (r81_J z)=r81_J (e z)) :
    ∀ z,‖e z‖<1 ↔ ‖z‖<1 := by
  have forward (E : ℂ ≃ₜ ℂ) (hE0 : E 0=0)
      (hEc : ∀ z,E (r81_J z)=r81_J (E z)) (z : ℂ)
      (hz : ‖z‖<1) : ‖E z‖<1 := by
    by_contra! hbad
    let F : ℝ → ℝ := fun s => ‖E ((s:ℂ)*z)‖
    have hF : Continuous F :=
      (E.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).norm
    have hF0 : F 0=0 := by simp [F,hE0]
    have hF1 : F 1=‖E z‖ := by simp [F]
    have hmem : (1:ℝ)∈Icc (F 0) (F 1) := by rw [hF0,hF1]; exact ⟨by norm_num,hbad⟩
    obtain ⟨s,hs,hs1⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hF.continuousOn hmem
    let w : ℂ := (s:ℂ)*z
    have hw : ‖w‖<1 := by
      dsimp [w]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans_lt hz
    have hEw : ‖E w‖=1 := hs1
    have hEw0 : E w≠0 := by
      intro h; rw [h,norm_zero] at hEw; norm_num at hEw
    have hw0 : w≠0 := by
      intro h; exact hEw0 (by rw [h,hE0])
    have hj := (r81_J_fixed_circle (E w) hEw0).2 hEw
    have hj' : r81_J w=w := E.injective ((hEc w).trans hj)
    exact (ne_of_lt hw) ((r81_J_fixed_circle w hw0).1 hj')
  have hi0 : e.symm 0=0 := by
    apply e.injective
    rw [e.apply_symm_apply,h0]
  have hic (z : ℂ) : e.symm (r81_J z)=r81_J (e.symm z) := by
    apply e.injective
    rw [e.apply_symm_apply,hc,e.apply_symm_apply]
  intro z
  constructor
  · intro hz
    simpa using forward e.symm hi0 hic (e z) hz
  · exact forward e h0 hc z


theorem r81_normalized_displacement (ψ : ℂ → ℂ) (ε : ℝ)
    (hε : 0≤ε) (hε' : ε≤1/4)
    (h0 : ‖ψ 0‖≤ε) (h1 : ‖ψ 1-1‖≤ε)
    (z : ℂ) (hz : ‖z‖≤1) (h : ‖ψ z-z‖≤ε) :
    ‖(ψ z-ψ 0)/(ψ 1-ψ 0)-z‖≤8*ε := by
  let d := ψ 1-ψ 0
  have hd : ‖d-1‖≤2*ε := by
    have he : d-1=(ψ 1-1)-ψ 0 := by dsimp [d]; ring
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith only [h0,h1])
  have hd' : 1/2≤‖d‖ := by
    have hh := norm_sub_le d (d-1)
    rw [sub_sub_cancel,norm_one] at hh
    linarith only [hh,hd,hε']
  have hdn : d≠0 := norm_pos_iff.mp (by linarith only [hd'])
  have he : (ψ z-ψ 0)/d-z=((ψ z-z)-ψ 0-z*(d-1))/d := by
    field_simp [hdn] <;> ring
  change ‖(ψ z-ψ 0)/d-z‖≤_
  rw [he,norm_div]
  have hnum : ‖(ψ z-z)-ψ 0-z*(d-1)‖≤4*ε := by
    have hprod : ‖z*(d-1)‖≤2*ε := by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul hz hd (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    calc
      _ ≤ ‖(ψ z-z)-ψ 0‖+‖z*(d-1)‖ := norm_sub_le _ _
      _ ≤ (‖ψ z-z‖+‖ψ 0‖)+‖z*(d-1)‖ :=
        add_le_add (norm_sub_le _ _) (le_refl _)
      _ ≤ 4*ε := by linarith only [h,h0,hprod]
  apply (div_le_iff₀ (by linarith only [hd'] : 0<‖d‖)).2
  have hb := mul_le_mul_of_nonneg_left hd' (by linarith only [hε] : 0≤8*ε)
  linarith only [hnum,hb]



/-- Actual normalized disk straightening for a smooth compact
reflection-symmetric Beltrami coefficient. The existence of the
disk-preserving map, its holomorphic straightening and its
quantitative displacement are conclusions. The construction of
the specific small surgery coefficient remains a separate input. -/
theorem r81_actual_disk_straightening {k R : ℝ} (hk0 : 0≤k) (hk : k<1) :
    ∃ L : ℝ, 0≤L ∧ ∀ (δ : ℝ), 0≤δ → δ≤k → L*δ≤1/4 →
      ∀ (b : BeltramiCoeff) (g : ℂ → ℂ),
      eLpNormEssSup b.μ volume≤ENNReal.ofReal δ →
      (∀ z : ℂ,R<‖z‖ → b.μ z=0) →
      ContDiff ℝ ∞ b.μ → HasCompactSupport b.μ →
      (∀ z,‖b.μ z‖<1) →
      (∀ z≠0,b.μ z=(z/conj z)^2*conj (b.μ (r81_J z))) →
      (∀ z∈ball (0:ℂ) 1,DifferentiableAt ℝ g z) →
      (∀ z∈ball (0:ℂ) 1,dzbar g z=b.μ z*dz g z) →
      ∃ e : ℂ ≃ₜ ℂ,
        e 0=0 ∧ e 1=1 ∧
        (∀ z,‖e z‖<1 ↔ ‖z‖<1) ∧
        (∀ z, DifferentiableAt ℝ e z) ∧
        (∀ z, DifferentiableAt ℝ e.symm z) ∧
        (∀ z,dz e z≠0) ∧
        (∀ z,dzbar e z=b.μ z*dz e z) ∧
        DifferentiableOn ℂ (fun w => g (e.symm w)) (ball (0:ℂ) 1) ∧
        (∀ z,‖z‖≤1 → ‖e z-z‖≤8*(L*δ)) := by
  obtain ⟨L,hL,hest⟩ := r81_principal_linear_displacement (R := R) hk0 hk
  refine ⟨L,hL,?_⟩
  intro δ hδ0 hδ hsmall b g hbound hsupp hsm hc hμ hsym hg hgb
  obtain ⟨f,hf,hf1,hdet,hdz⟩ := exists_contDiffOne_principalSolution b hsm hc
  have hh := isHomeomorph_of_contDiffOne_principalSolution hf hf1 hdet
  let e0 : ℂ ≃ₜ ℂ := hh.homeomorph f
  have he0 : (e0 : ℂ → ℂ)=f := by
    funext z
    exact IsHomeomorph.homeomorph_apply f hh z
  have hC1 : ContDiff ℝ 1 (e0 : ℂ → ℂ) := by rw [he0]; exact hf1
  have hdet0 : ∀ z,0<(fderiv ℝ (e0 : ℂ → ℂ) z).det := by rw [he0]; exact hdet
  have hInv := r81_smooth_inverse e0 hC1 hdet0
  let d : ℂ := f 1-f 0
  have hd : d≠0 := by
    intro h
    exact one_ne_zero (hh.injective (sub_eq_zero.mp h))
  let A : ℂ → ℂ := fun z => (z-f 0)/d
  let B : ℂ → ℂ := fun z => z*d+f 0
  have hAB : Function.LeftInverse B A := by
    intro z
    dsimp [A,B]
    rw [div_mul_cancel₀ _ hd,sub_add_cancel]
  have hBA : Function.RightInverse B A := by
    intro z
    dsimp [A,B]
    rw [add_sub_cancel_right,mul_div_cancel_right₀ _ hd]
  let a : ℂ ≃ₜ ℂ :=
    { toEquiv := ⟨A,B,hAB,hBA⟩
      continuous_toFun := (continuous_id.sub continuous_const).div_const d
      continuous_invFun := (continuous_id.mul continuous_const).add continuous_const }
  let e := e0.trans a
  have he : (e : ℂ → ℂ)=fun z => A (f z) := by
    funext z
    change A (e0 z)=_
    rw [he0]
  have hei : (e.symm : ℂ → ℂ)=fun z => e0.symm (B z) := rfl
  have hA (z : ℂ) : HasDerivAt A (1/d) z :=
    ((hasDerivAt_id z).sub_const (f 0)).div_const d
  have hB (z : ℂ) : DifferentiableAt ℂ B z := by
    dsimp [B]
    fun_prop
  have hfd (z : ℂ) : DifferentiableAt ℝ f z := hf1.differentiable one_ne_zero z
  have hed (z : ℂ) : DifferentiableAt ℝ e z := by
    rw [he]
    exact (differentiableAt_complex_iff_differentiableAt_real.mp
      (hA (f z)).differentiableAt).1.comp z (hfd z)
  have heid (z : ℂ) : DifferentiableAt ℝ e.symm z := by
    rw [hei]
    exact (hInv.differentiable one_ne_zero (B z)).comp z
      (differentiableAt_complex_iff_differentiableAt_real.mp (hB z)).1
  have h0 : e 0=0 := by
    change A (e0 0)=0
    rw [he0]
    simp [A]
  have h1 : e 1=1 := by
    change A (e0 1)=1
    rw [he0]
    exact div_self hd
  have hder (z : ℂ) : dz e z=(1/d)*dz f z ∧ dzbar e z=(1/d)*dzbar f z := by
    rw [he]
    have hAd := (hA (f z)).differentiableAt
    have hAr := (differentiableAt_complex_iff_differentiableAt_real.mp hAd).1
    have hzA := dz_eq_deriv_of_differentiableAt hAd
    rw [(hA (f z)).deriv] at hzA
    have hbarA := dzbar_eq_zero_of_differentiableAt hAd
    constructor
    · rw [dz_comp (hfd z) hAr,hzA,hbarA,zero_mul,add_zero]
    · rw [dzbar_comp (hfd z) hAr,hzA,hbarA,zero_mul,add_zero]
  have hdze (z : ℂ) : dz e z≠0 := by
    rw [(hder z).1]
    exact mul_ne_zero (div_ne_zero one_ne_zero hd) (hdz z)
  have hfbel := r81_pointwise_beltrami hf hsm hf1
  have hbel (z : ℂ) : dzbar e z=b.μ z*dz e z := by
    rw [(hder z).1,(hder z).2,hfbel z]
    ring
  have hcomm := r81_normalized_commutes e b.μ h0 h1 hed heid hdze hμ hbel hsym
  have hdisk := r81_disk_of_commutes e h0 hcomm
  have himage : e '' ball (0:ℂ) 1=ball (0:ℂ) 1 := by
    ext z
    obtain ⟨w,rfl⟩ := e.surjective z
    constructor
    · rintro ⟨a,ha,hae⟩
      have hw : a=w := e.injective hae
      subst a
      rw [mem_ball,dist_zero_right] at ha ⊢
      exact (hdisk w).2 ha
    · intro hw
      refine ⟨w,?_,rfl⟩
      rw [mem_ball,dist_zero_right] at hw ⊢
      exact (hdisk w).1 hw
  have hhol : DifferentiableOn ℂ (fun w => g (e.symm w)) (ball (0:ℂ) 1) := by
    rw [← himage]
    exact r59_surgery_straightening e g b.μ _ (fun z hz => hed z) hg
      (fun z hz => heid (e z)) (fun z hz => hμ z) (fun z hz => hdze z)
      (fun z hz => hbel z) hgb
  have hdisp := hest δ hδ0 hδ b f hbound hsupp hf
  refine ⟨e,h0,h1,hdisk,hed,heid,hdze,hbel,hhol,?_⟩
  intro z hz
  have h0' : ‖f 0‖≤L*δ := by simpa using hdisp 0
  have hh := r81_normalized_displacement f (L*δ) (mul_nonneg hL hδ0)
    hsmall h0' (hdisp 1) z hz (hdisp z)
  rw [he]
  exact hh

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r81_J_involution
#print axioms NoWanderingDomains.r81_J_norm
#print axioms NoWanderingDomains.r81_J_ne
#print axioms NoWanderingDomains.r81_J_real_diff
#print axioms NoWanderingDomains.r81_J_wirtinger
#print axioms NoWanderingDomains.r81_reflected_equation
#print axioms NoWanderingDomains.r81_reflected_continuous_zero
#print axioms NoWanderingDomains.r81_normalized_commutes

#print axioms NoWanderingDomains.r81_J_fixed_circle
#print axioms NoWanderingDomains.r81_disk_of_commutes

#print axioms NoWanderingDomains.r81_normalized_displacement
#print axioms NoWanderingDomains.r81_actual_disk_straightening
