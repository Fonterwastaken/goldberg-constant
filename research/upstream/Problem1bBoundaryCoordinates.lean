import Problem1bDiameterBound
import Problem1bLowerGeometry

/- Reusable diameter-disk subordination with explicit coordinates, for
   boundary convergence rather than only pointwise logarithmic bounds. -/
namespace NoWanderingDomains
open Complex Metric Set
set_option maxHeartbeats 1500000

noncomputable def diameterA (c s : ℝ) (q : ℂ) : ℂ :=
  ((1+c)/2:ℝ)+( (1-c)/2:ℝ)*realDiskAut ((s-(1+c)/2)/((1-c)/2)) q

noncomputable def diameterQ (c s : ℝ) (z : ℂ) : ℂ :=
  (((1-s:ℝ):ℂ)*(z-(c:ℂ))-((s-c:ℝ):ℂ)*(1-z))/
  (((1-s:ℝ):ℂ)*(z-(c:ℂ))+((s-c:ℝ):ℂ)*(1-z))

theorem diameterA_geometry (c s : ℝ) (hc : 0 < c) (hcs : c < s) (hs : s < 1) :
    DifferentiableOn ℂ (diameterA c s) (ball (0:ℂ) 1) ∧
    diameterA c s 0=(s:ℂ) ∧
    (∀ q∈ball (0:ℂ) 1, diameterA c s q∈ball (0:ℂ) 1 ∧ c < ‖diameterA c s q‖) ∧
    ∀ q∈ball (0:ℂ) 1, diameterA c s q=(s:ℂ) → q=0 := by
  let m := (1+c)/2
  let k := (1-c)/2
  have hk : 0 < k := by dsimp [k]; linarith
  have hm : 0 < m := by dsimp [m]; linarith
  have hmk1 : m+k=1 := by dsimp [m,k]; ring
  have hmkc : m-k=c := by dsimp [m,k]; ring
  let t := (s-m)/k
  have htlo : -1 < t := (lt_div_iff₀ hk).mpr (by linarith)
  have htup : t < 1 := (div_lt_one hk).mpr (by linarith)
  have ht : |t| < 1 := abs_lt.mpr ⟨htlo,htup⟩
  have hkt : k*t=s-m := by dsimp [t]; field_simp [hk.ne']
  change DifferentiableOn ℂ (fun q => (m:ℂ)+(k:ℂ)*realDiskAut t q) _ ∧ _
  refine ⟨((realDiskAut_holomorphic t ht).const_mul (k:ℂ)).const_add (m:ℂ),?_,?_,?_⟩
  · change (m:ℂ)+(k:ℂ)*realDiskAut t 0=(s:ℂ)
    rw [realDiskAut_center,← Complex.ofReal_mul,← Complex.ofReal_add]
    rw [show m+k*t=s by linarith]
  · intro q hq
    have hq' := mem_ball_zero_iff.mp (realDiskAut_maps t ht hq)
    have hupper := norm_add_le (m:ℂ) ((k:ℂ)*realDiskAut t q)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk] at hupper
    have hlower := norm_sub_norm_le (m:ℂ) (-((k:ℂ)*realDiskAut t q))
    simp only [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,
      abs_of_pos hm,sub_neg_eq_add] at hlower
    change (m:ℂ)+(k:ℂ)*realDiskAut t q∈ball (0:ℂ) 1 ∧
      c < ‖(m:ℂ)+(k:ℂ)*realDiskAut t q‖
    rw [mem_ball_zero_iff]
    constructor <;> nlinarith [mul_pos hk (sub_pos.mpr hq')]
  · intro q hq he
    apply realDiskAut_preimage_center t ht hq
    change (m:ℂ)+(k:ℂ)*realDiskAut t q=(s:ℂ) at he
    have hkC : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
    have hktC : (k:ℂ)*(t:ℂ)=(s:ℂ)-(m:ℂ) := by exact_mod_cast hkt
    apply mul_left_cancel₀ hkC
    linear_combination he-hktC

theorem goldberg_diameter_lift (c s : ℝ) (hc : 0 < c) (hcs : c < s) (hs : s < 1)
    (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (ball (0:ℂ) 1))
    (hn : ∀ z∈ball (0:ℂ) 1, f z=0 → z=0)
    (h1 : f (s:ℂ)=1)
    (hex : ∀ z∈ball (0:ℂ) 1, c < ‖z‖ → f z=1 → z=(s:ℂ)) :
    ∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω (ball (0:ℂ) 1) ∧
      MapsTo ω (ball (0:ℂ) 1) (ball (0:ℂ) 1) ∧ ω 0=0 ∧
      ∀ q∈ball (0:ℂ) 1, f (diameterA c s q)=goldbergCyclicB (ω q) := by
  obtain ⟨hA,hA0,hmap,hpre⟩ := diameterA_geometry c s hc hcs hs
  let F : ℂ → ℂ := f ∘ diameterA c s
  have hFd : DifferentiableOn ℂ F (ball (0:ℂ) 1) := hd.comp hA (fun q hq => (hmap q hq).1)
  have hF0 : F 0=1 := by dsimp [F]; rw [hA0,h1]
  have hFn (q : ℂ) (hq : q∈ball (0:ℂ) 1) : F q≠0 := by
    intro he
    have hh := hn _ (hmap q hq).1 he
    have hb := (hmap q hq).2
    rw [hh,norm_zero] at hb
    linarith
  have hF1 (q : ℂ) (hq : q∈ball (0:ℂ) 1) (he : F q=1) : q=0 :=
    hpre q hq (hex _ (hmap q hq).1 (hmap q hq).2 he)
  obtain ⟨ω,hω,hm,h0,he⟩ := goldberg_centered_subordination F hFd hF0 hFn hF1
  exact ⟨ω,hω,hm,h0,fun q hq => (he q hq).symm⟩

theorem diameterQ_inverse (c s : ℝ) (hc : 0 < c) (hcs : c < s) (hs : s < 1)
    (z : ℂ) (hd : ((1-s:ℝ):ℂ)*(z-(c:ℂ))+((s-c:ℝ):ℂ)*(1-z)≠0)
    (hq : diameterQ c s z∈ball (0:ℂ) 1) :
    diameterA c s (diameterQ c s z)=z := by
  let m := (1+c)/2
  let k := (1-c)/2
  let t := (s-m)/k
  have hk : 0 < k := by dsimp [k]; linarith
  have hkC : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
  have ht : |t| < 1 := abs_lt.mpr ⟨(lt_div_iff₀ hk).mpr (by dsimp [m,k]; linarith),
    (div_lt_one hk).mpr (by dsimp [m,k]; linarith)⟩
  let q := diameterQ c s z
  have hden := realDiskAut_den t ht hq
  have he : (m:ℂ)+(k:ℂ)*realDiskAut t q=z := by
    have hkt : (k:ℂ)*(t:ℂ)=(s:ℂ)-(m:ℂ) := by
      have hh : k*t=s-m := by dsimp [t]; field_simp [hk.ne']
      exact_mod_cast hh
    have hqEq : q*(((1-s:ℝ):ℂ)*(z-(c:ℂ))+((s-c:ℝ):ℂ)*(1-z))=
        ((1-s:ℝ):ℂ)*(z-(c:ℂ))-((s-c:ℝ):ℂ)*(1-z) :=
      div_mul_cancel₀ _ hd
    have hsum : (m:ℂ)+(k:ℂ)=1 := by dsimp [m,k]; push_cast; ring
    have hdiff : (m:ℂ)-(k:ℂ)=(c:ℂ) := by dsimp [m,k]; push_cast; ring
    have hsEq : (s:ℂ)=(m:ℂ)+(k:ℂ)*(t:ℂ) := by linear_combination -hkt
    have hD : ((1-s:ℝ):ℂ)*(z-(c:ℂ))+((s-c:ℝ):ℂ)*(1-z)=
        2*(k:ℂ)*((k:ℂ)+(m:ℂ)*(t:ℂ)-(t:ℂ)*z) := by
      push_cast
      rw [← hsum,← hdiff,hsEq]
      ring
    have hN : ((1-s:ℝ):ℂ)*(z-(c:ℂ))-((s-c:ℝ):ℂ)*(1-z)=
        2*(k:ℂ)*(z-(s:ℂ)) := by
      push_cast
      rw [← hsum,← hdiff]
      ring
    rw [hD,hN] at hqEq
    have hcross : q*((k:ℂ)+(m:ℂ)*(t:ℂ)-(t:ℂ)*z)=z-(s:ℂ) := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ)≠0) hkC)
      linear_combination hqEq
    change 1+(t:ℂ)*q≠0 at hden
    have hh : (k:ℂ)*(q+(t:ℂ))/(1+(t:ℂ)*q)=z-(m:ℂ) := by
      apply (div_eq_iff hden).mpr
      linear_combination hcross+hkt
    unfold realDiskAut
    rw [← mul_div_assoc,hh]
    ring
  exact he

/-- At the shrinking physical scale, the inverse coordinate simplifies
    to a single rational function, with no small denominator δ. -/
theorem diameterQ_boundary_identity (c s : ℝ) (hc : c < 1) (hs : s < 1)
    (w : ℂ) (hd : 1+((1-2*(1-s)/(1-c):ℝ):ℂ)*w≠0) :
    diameterQ c s (1-((1-s:ℝ):ℂ)*w)=
      (1-w)/(1+((1-2*(1-s)/(1-c):ℝ):ℂ)*w) := by
  have hcC : ((1-c:ℝ):ℂ)≠0 := by exact_mod_cast (sub_ne_zero.mpr hc.ne')
  have hsC : ((1-s:ℝ):ℂ)≠0 := by exact_mod_cast (sub_ne_zero.mpr hs.ne')
  unfold diameterQ
  have he : ((1-s:ℝ):ℂ)*((1-((1-s:ℝ):ℂ)*w)-(c:ℂ))+
      ((s-c:ℝ):ℂ)*(1-(1-((1-s:ℝ):ℂ)*w)) =
      ((1-s:ℝ):ℂ)*((1-c:ℝ):ℂ)*(1+((1-2*(1-s)/(1-c):ℝ):ℂ)*w) := by
    push_cast
    field_simp [show (1:ℂ)-(c:ℂ)≠0 by exact_mod_cast sub_ne_zero.mpr hc.ne'] <;> ring
  rw [he]
  have hn : ((1-s:ℝ):ℂ)*((1-((1-s:ℝ):ℂ)*w)-(c:ℂ))-
      ((s-c:ℝ):ℂ)*(1-(1-((1-s:ℝ):ℂ)*w)) =
      ((1-s:ℝ):ℂ)*((1-c:ℝ):ℂ)*(1-w) := by push_cast; ring
  rw [hn]
  exact mul_div_mul_left _ _ (mul_ne_zero hsC hcC)

end NoWanderingDomains

#print axioms NoWanderingDomains.diameterA_geometry
#print axioms NoWanderingDomains.goldberg_diameter_lift
#print axioms NoWanderingDomains.diameterQ_inverse
#print axioms NoWanderingDomains.diameterQ_boundary_identity
