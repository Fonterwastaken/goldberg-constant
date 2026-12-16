import R82ReflectedCoefficient
import Goldberg.R87CompactSurgery

namespace Goldberg
open Complex Metric Set Filter NoWanderingDomains
open scoped Topology ContDiff
noncomputable section

/-- Where a smooth actual correcting coordinate has zero Beltrami
coefficient, the inverse is complex differentiable and its derivative
does not vanish. This supplies rather than assumes local conformality. -/
theorem r88_conformal_inverse (e : ℂ ≃ₜ ℂ) (z : ℂ)
    (he : DifferentiableAt ℝ e z)
    (hi : DifferentiableAt ℝ e.symm (e z))
    (h0 : dz e z≠0) (hb : dzbar e z=0) :
    DifferentiableAt ℂ e.symm (e z) ∧ deriv e.symm (e z)≠0 := by
  have hc : DifferentiableAt ℂ e z :=
    (differentiableAt_iff_dzbar_eq_zero he).2 hb
  have hcomp : (fun w => e.symm (e w))=(fun w : ℂ => w) := by
    funext w
    exact e.symm_apply_apply w
  have hcb : dzbar (fun w => e.symm (e w)) z=
      (0:ℂ)*dz (fun w => e.symm (e w)) z := by
    rw [hcomp,zero_mul]
    exact dzbar_eq_zero_of_differentiableAt differentiableAt_id
  have hd : DifferentiableAt ℂ e.symm (e z) :=
    r59_smooth_cancel e e.symm z 0 he hi (by simp) h0 (by simpa using hb) hcb
  have h := hd.hasDerivAt.comp z hc.hasDerivAt
  have hid : HasDerivAt (fun w : ℂ => w) (deriv e.symm (e z)*deriv e z) z := by
    simpa only [Function.comp_apply,e.symm_apply_apply] using h
  have hh := hid.unique (hasDerivAt_id z)
  refine ⟨hd,?_⟩
  intro hn
  rw [hn,zero_mul] at hh
  exact zero_ne_one hh

/-- The order-two correcting map really produces an admissible
configuration in the ORIGINAL disk. It preserves actual local orders,
not merely a list of point locations. Only construction of the
preliminary coordinate and its residual coefficient remains as input. -/
theorem r88_corrected_configuration (c : Configuration) (a b : ℝ)
    (ha : 0<a) (hb : b<1) :
    ∃ L : ℝ,0≤L ∧ ∀ δ : ℝ,0≤δ → δ≤1/2 → L*δ≤1/4 →
      ∀ (θ : ℂ ≃ₜ ℂ) (g μ : ℂ → ℂ),
      (∀ z,θ z∈disk ↔ z∈disk) →
      (∀ z∈disk,g z=0 ↔ c.f z=0) →
      (∀ z∈disk,g z=1 ↔ c.f z=1) →
      (∀ p∈c.zeros ∪ c.ones,g =ᶠ[𝓝 p] c.f) →
      (∀ p∈c.zeros ∪ c.ones,∃ ρ : ℝ,0<ρ ∧
        DifferentiableOn ℂ θ.symm (ball (θ p) ρ)) →
      (∀ p∈c.zeros ∪ c.ones,deriv θ.symm (θ p)≠0) →
      (∀ p∈c.zeros ∪ c.ones,∀ᶠ z in 𝓝 (θ p),μ z=0) →
      ContDiff ℝ ∞ μ →
      (∀ z,‖z‖<a ∨ b<‖z‖ → μ z=0) →
      (∀ z,‖μ z‖≤δ) →
      (∀ z∈disk,DifferentiableAt ℝ (fun w => g (θ.symm w)) z) →
      (∀ z∈disk,dzbar (fun w => g (θ.symm w)) z=
        μ z*dz (fun w => g (θ.symm w)) z) →
      ∃ (d : Configuration) (E : ℂ ≃ₜ ℂ),
        d.zeros=c.zeros.map E.toEquiv.toEmbedding ∧
        d.ones=c.ones.map E.toEquiv.toEmbedding ∧
        ∀ p∈c.zeros ∪ c.ones,‖E p-θ p‖≤8*(L*δ) := by
  obtain ⟨L,hL,hstraight⟩ :=
    r82_straighten_interior (k := (1/2:ℝ)) (by norm_num) (by norm_num) ha hb
  refine ⟨L,hL,?_⟩
  intro δ hδ0 hδ hsmall θ g μ hθdisk hz ho hloc hθi hθder hμloc hμ hsupport hbound hg hgb
  obtain ⟨e,he0,he1,hedisk,he,hei,hedz,heb,hF,hdis⟩ :=
    hstraight δ hδ0 hδ hsmall μ (fun w => g (θ.symm w)) hμ hsupport hbound hg hgb
  let E : ℂ ≃ₜ ℂ := θ.trans e
  let F : ℂ → ℂ := fun w => g (θ.symm (e.symm w))
  have hE (z : ℂ) : E z=e (θ z) := rfl
  have hEi (z : ℂ) : E.symm z=θ.symm (e.symm z) := rfl
  have hEdisk (z : ℂ) : E z∈disk ↔ z∈disk := by
    rw [hE]
    change ‖e (θ z)‖<1 ↔ z∈disk
    rw [hedisk]
    exact hθdisk z
  have hmark (p : ℂ) (hp : p∈c.zeros ∪ c.ones) : p∈disk := by
    rcases Finset.mem_union.mp hp with h|h
    · exact ((c.zeros_spec p).1 h).1
    · exact ((c.ones_spec p).1 h).1
  have hcomp (z : ℂ) : F (E z)=g z := by
    simp [F,hE]
  have hF' : DifferentiableOn ℂ F disk := hF
  have hz' (z : ℂ) (hz0 : z∈disk) : F (E z)=0 ↔ c.f z=0 := by
    rw [hcomp]
    exact hz z hz0
  have ho' (z : ℂ) (hz0 : z∈disk) : F (E z)=1 ↔ c.f z=1 := by
    rw [hcomp]
    exact ho z hz0
  have hloc' (p : ℂ) (hp : p∈c.zeros ∪ c.ones) :
      F =ᶠ[𝓝 (E p)] fun w => c.f (E.symm w) := by
    have hh : Tendsto E.symm (𝓝 (E p)) (𝓝 p) := by
      simpa using E.symm.continuous.continuousAt.tendsto (x := E p)
    filter_upwards [hh.eventually (hloc p hp)] with w hw
    exact hw
  have hinvAt (z : ℂ) (hz0 : z∈disk) (hzero : μ z=0) :
      DifferentiableAt ℂ e.symm (e z) ∧ deriv e.symm (e z)≠0 := by
    apply r88_conformal_inverse e z (he z) (hei (e z)) (hedz z)
    rw [heb z hz0,hzero,zero_mul]
  have hInv (p : ℂ) (hp : p∈c.zeros ∪ c.ones) :
      ∃ ρ : ℝ,0<ρ ∧ DifferentiableOn ℂ E.symm (ball (E p) ρ) := by
    obtain ⟨ρ,hρ,hθρ⟩ := hθi p hp
    have hpd : θ p∈disk := (hθdisk p).2 (hmark p hp)
    have hpre : ∀ᶠ z in 𝓝 (θ p),z∈disk ∧ z∈ball (θ p) ρ ∧ μ z=0 := by
      filter_upwards [isOpen_ball.mem_nhds hpd,
        isOpen_ball.mem_nhds (mem_ball_self hρ : θ p∈ball (θ p) ρ),
        hμloc p hp] with z h1 h2 h3
      exact ⟨h1,h2,h3⟩
    have ht : Tendsto e.symm (𝓝 (E p)) (𝓝 (θ p)) := by
      rw [hE]
      simpa using e.symm.continuous.continuousAt.tendsto (x := e (θ p))
    obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (ht.eventually hpre)
    refine ⟨s,hs,?_⟩
    intro w hw
    have h := hsub hw
    have hd := (hinvAt (e.symm w) h.1 h.2.2).1
    have hd' : DifferentiableAt ℂ e.symm w := by simpa using hd
    exact ((hθρ.differentiableAt (isOpen_ball.mem_nhds h.2.1)).comp w hd').differentiableWithinAt
  have hDer (p : ℂ) (hp : p∈c.zeros ∪ c.ones) : deriv E.symm (E p)≠0 := by
    obtain ⟨ρ,hρ,hθρ⟩ := hθi p hp
    have hpd := (hθdisk p).2 (hmark p hp)
    have hzero := (hμloc p hp).self_of_nhds
    obtain ⟨hed,hen⟩ := hinvAt (θ p) hpd hzero
    have hθd : DifferentiableAt ℂ θ.symm (θ p) :=
      hθρ.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
    have hθd' : DifferentiableAt ℂ θ.symm (e.symm (e (θ p))) := by simpa using hθd
    have hh := (hθd'.hasDerivAt.comp (e (θ p)) hed.hasDerivAt).deriv
    change deriv E.symm (E p) =
      deriv θ.symm (e.symm (e (θ p)))*deriv e.symm (e (θ p)) at hh
    rw [hh,e.symm_apply_apply]
    exact mul_ne_zero (hθder p hp) hen
  let d := r71_transport_configuration c E F hF' hEdisk hz' ho' hloc' hInv hDer
  refine ⟨d,E,rfl,rfl,?_⟩
  intro p hp
  rw [hE]
  exact hdis (θ p) (le_of_lt (by
    have hh := (hθdisk p).2 (hmark p hp)
    exact mem_ball_zero_iff.mp hh))

end
end Goldberg

#print axioms Goldberg.r88_conformal_inverse
#print axioms Goldberg.r88_corrected_configuration
