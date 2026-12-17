import R86DeckWinding
import R90CauchyProjection

namespace Goldberg
open Complex Metric Set Filter NoWanderingDomains
open scoped Topology
noncomputable section

/-- Two actual zero factors produce the negative Laurent part
holomorphic in the inverse coordinate. The chosen logarithms are
allowed arbitrary branches: their difference is a constant. -/
theorem r92_actual_log_split (f H J : ℂ → ℂ) (a b : ℂ) (R h : ℝ)
    (hR : 0<R) (hR1 : R<1) (hh : 0<h)
    (ha : ‖a‖<R) (hb : ‖b‖<R)
    (hH : DifferentiableOn ℂ H disk) (hH0 : ∀ z∈disk,H z≠0)
    (hfac : ∀ z∈disk,f z=(z-a)*(z-b)*H z)
    (hJ : DifferentiableOn ℂ J (goldberg_horizStrip h))
    (hmap : ∀ w∈goldberg_horizStrip h,
      (R:ℂ)*Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w)∈disk ∧
      (a/(R:ℂ))/Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w)∈disk ∧
      (b/(R:ℂ))/Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w)∈disk)
    (hex : ∀ w∈goldberg_horizStrip h,
      Complex.exp (J w)=
        f ((R:ℂ)*Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w))/
          (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w))^2) :
    ∃ L N : ℂ → ℂ,
      DifferentiableOn ℂ L (closedBall (0:ℂ) 1) ∧
      DifferentiableOn ℂ N (closedBall (0:ℂ) 1) ∧
      (∀ w∈goldberg_horizStrip h,J w=
        L (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w))+
        N (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w))⁻¹) ∧
      (∀ z∈ball (0:ℂ) 1,
        deriv L z=(R:ℂ)*(deriv H ((R:ℂ)*z)/H ((R:ℂ)*z))) := by
  obtain ⟨G,hG,hGe⟩ := exists_log_of_ball_of_ne_zero hH hH0
  have hunit (z : ℂ) (hz : z∈disk) : (1:ℂ)-z≠0 := by
    intro he
    have hz' : z=1 := (sub_eq_zero.mp he).symm
    rw [hz'] at hz
    simpa [disk,mem_ball,dist_zero_right] using hz
  obtain ⟨B,hB,hBe⟩ := exists_log_of_ball_of_ne_zero
    ((differentiableOn_const (1:ℂ)).sub differentiableOn_id :
      DifferentiableOn ℂ (fun z : ℂ => 1-z) disk) hunit
  let Z : ℂ → ℂ := fun w => Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w)
  let L : ℂ → ℂ := fun z => G ((R:ℂ)*z)
  let N₀ : ℂ → ℂ := fun z =>
    B ((a/(R:ℂ))*z)+B ((b/(R:ℂ))*z)+((2*Real.log R:ℝ):ℂ)
  let Q : ℂ → ℂ := fun w => L (Z w)+N₀ (Z w)⁻¹
  have hRn : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hZ : Differentiable ℂ Z := by unfold Z; fun_prop
  have hZ0 (w : ℂ) : Z w≠0 := Complex.exp_ne_zero _
  have hQ : DifferentiableOn ℂ Q (goldberg_horizStrip h) := by
    have hd₁ : DifferentiableOn ℂ (fun w => G ((R:ℂ)*Z w)) (goldberg_horizStrip h) :=
      hG.comp (((differentiable_const (R:ℂ)).mul hZ).differentiableOn)
        (fun w hw => (hmap w hw).1)
    have hd₂ (v : ℂ) (hm : ∀ w∈goldberg_horizStrip h,(v/(R:ℂ))/Z w∈disk) :
        DifferentiableOn ℂ (fun w => B ((v/(R:ℂ))*(Z w)⁻¹)) (goldberg_horizStrip h) := by
      apply hB.comp
      · exact (differentiableOn_const _).mul
          (hZ.differentiableOn.inv (fun w _ => hZ0 w))
      · intro w hw
        change (v/(R:ℂ))*(Z w)⁻¹∈disk
        exact (div_eq_mul_inv (v/(R:ℂ)) (Z w)) ▸ hm w hw
    exact hd₁.add (((hd₂ a (fun w hw => (hmap w hw).2.1)).add
      (hd₂ b (fun w hw => (hmap w hw).2.2))).add_const _)
  have he (w : ℂ) (hw : w∈goldberg_horizStrip h) :
      Complex.exp (J w)=Complex.exp (Q w) := by
    rw [hex w hw]
    change f ((R:ℂ)*Z w)/(Z w)^2 = Complex.exp (Q w)
    have hm := hmap w hw
    have hma : (a/(R:ℂ))*(Z w)⁻¹∈disk := by simpa [div_eq_mul_inv] using hm.2.1
    have hmb : (b/(R:ℂ))*(Z w)⁻¹∈disk := by simpa [div_eq_mul_inv] using hm.2.2
    have hRexp : Complex.exp (((2*Real.log R:ℝ):ℂ))=(R:ℂ)^2 := by
      rw [← Complex.ofReal_exp]
      have he : Real.exp (2*Real.log R)=R^2 := by
        rw [show (2*Real.log R:ℝ)=((2:ℕ):ℝ)*Real.log R by norm_num,Real.exp_nat_mul,Real.exp_log hR]
      rw [he,Complex.ofReal_pow]
    change f ((R:ℂ)*Z w)/(Z w)^2 = Complex.exp (G ((R:ℂ)*Z w)+(B ((a/(R:ℂ))*(Z w)⁻¹)+B ((b/(R:ℂ))*(Z w)⁻¹)+((2*Real.log R:ℝ):ℂ)))
    rw [Complex.exp_add,Complex.exp_add,Complex.exp_add,hGe _ hm.1,
      hBe _ hma,hBe _ hmb,hRexp,hfac _ hm.1]
    simp only [Pi.sub_apply]
    change ((R:ℂ)*Z w-a)*((R:ℂ)*Z w-b)*H ((R:ℂ)*Z w)/(Z w)^2 = _
    field_simp [hRn,hZ0 w] <;> ring
  have h0 : (0:ℂ)∈goldberg_horizStrip h := by
    change -h<(0:ℂ).im ∧ (0:ℂ).im<h
    simp only [Complex.zero_im]
    exact ⟨by linarith,hh⟩
  let C := J 0-Q 0
  let N : ℂ → ℂ := fun z => N₀ z+C
  have hscale (z : ℂ) (hz : z∈closedBall (0:ℂ) 1) : (R:ℂ)*z∈disk := by
    have hn : ‖z‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hz
    change (R:ℂ)*z∈ball (0:ℂ) 1
    rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left hn hR.le).trans_lt (by simpa using hR1)
  have hLd : DifferentiableOn ℂ L (closedBall (0:ℂ) 1) :=
    hG.comp ((differentiable_const (R:ℂ)).mul differentiable_id).differentiableOn hscale
  have hNd (v : ℂ) (hv : ‖v‖<R) :
      DifferentiableOn ℂ (fun z => B ((v/(R:ℂ))*z)) (closedBall (0:ℂ) 1) := by
    apply hB.comp ((differentiable_const _).mul differentiable_id).differentiableOn
    intro z hz
    have hn : ‖z‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hz
    change (v/(R:ℂ))*z∈ball (0:ℂ) 1
    rw [mem_ball,dist_zero_right,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans_lt
      (by simpa using (div_lt_one hR).2 hv)
  refine ⟨L,N,hLd,((hNd a ha).add (hNd b hb)).add_const _ |>.add_const _,?_,?_⟩
  · intro w hw
    have hd := r86_log_difference_constant (goldberg_horizStrip_open h)
      (goldberg_horizStrip_convex h) J Q hJ hQ he w 0 hw h0
    change J w=L (Z w)+N (Z w)⁻¹
    dsimp [N,C,Q] at *
    linear_combination hd
  · intro z hz
    have hzD := hscale z (ball_subset_closedBall hz)
    have hGd := hG.differentiableAt (isOpen_ball.mem_nhds hzD)
    have hHd := hH.differentiableAt (isOpen_ball.mem_nhds hzD)
    have hlocal : (fun x => Complex.exp (G x))=ᶠ[𝓝 ((R:ℂ)*z)] H := by
      filter_upwards [isOpen_ball.mem_nhds hzD] with x hx
      exact hGe x hx
    have hchain := (hGd.hasDerivAt.cexp.congr_of_eventuallyEq hlocal.symm).unique hHd.hasDerivAt
    rw [hGe _ hzD] at hchain
    have hder : deriv G ((R:ℂ)*z)=deriv H ((R:ℂ)*z)/H ((R:ℂ)*z) := by
      apply (eq_div_iff (hH0 _ hzD)).2
      linear_combination hchain
    have hLder := (hGd.hasDerivAt.comp z ((hasDerivAt_id z).const_mul (R:ℂ))).deriv
    change deriv L z = deriv G ((R:ℂ)*z)*((R:ℂ)*1) at hLder
    rw [hLder,hder,mul_one]
    ring

/-- Actual source radius and phase, with no supplied annulus
mapping assumption in the conclusion. -/
theorem r92_source_scale (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    let R := Real.exp (Real.log r/2)
    0<R ∧ R<1 ∧ R^2=r ∧
      ∀ w : ℂ,Complex.exp (r73_sourceZ r w)=
        (R:ℂ)*Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w) := by
  dsimp only
  refine ⟨Real.exp_pos _,?_,?_,?_⟩
  · rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith [Real.log_neg hr hr1])
  · rw [← Real.exp_nat_mul]
    convert Real.exp_log hr using 2 <;> ring
  · intro w
    rw [r73_sourceZ,Complex.exp_add,Complex.ofReal_exp]

/-- The actual period-one logarithm delivered by R85SourceBridge
now yields its interior derivative projector for the two-zero
factorization. There is no independent split or winding premise
beyond the actual source exponential identity. -/
theorem r92_actual_g1_projection (c : Configuration) (H J : ℂ → ℂ)
    (a b : ℂ) (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (hc : c.Encloses r) (ha : a∈c.zeros) (hb : b∈c.zeros)
    (hH : DifferentiableOn ℂ H disk) (hH0 : ∀ z∈disk,H z≠0)
    (hfac : ∀ z∈disk,c.f z=(z-a)*(z-b)*H z)
    (hJ : DifferentiableOn ℂ J (goldberg_horizStrip (r73_sourceH r)))
    (hex : ∀ w∈goldberg_horizStrip (r73_sourceH r),
      Complex.exp (J w+2*(2*(Real.pi:ℂ)*Complex.I)*w)=
        c.f (Complex.exp (r73_sourceZ r w))) :
    let R := Real.exp (Real.log r/2)
    ∃ g : ℂ → ℂ,ContinuousOn g (sphere (0:ℂ) 1) ∧
      (∀ w∈goldberg_horizStrip (r73_sourceH r),J w=
        g (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w))) ∧
      (∀ w∈ball (0:ℂ) 1,
        Real.circleAverage (fun z => r90_kernel R w z*g z) 0 1=
          (r:ℂ)*(deriv H ((R:ℂ)*w)/H ((R:ℂ)*w))) := by
  dsimp only
  let R := Real.exp (Real.log r/2)
  obtain ⟨hR,hR1,hR2,hZ⟩ := r92_source_scale r hr hr1
  have hRr : r<R := by
    have hp := mul_pos hR (sub_pos.mpr hR1)
    nlinarith only [hp,hR2]
  have hRn : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hmap (w : ℂ) (hw : w∈goldberg_horizStrip (r73_sourceH r)) :
      (R:ℂ)*Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w)∈disk ∧
      (a/(R:ℂ))/Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w)∈disk ∧
      (b/(R:ℂ))/Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w)∈disk := by
    have hn := goldberg_exp_in_annulus hr (r73_sourceZ_maps r w hw)
    have hd : Complex.exp (r73_sourceZ r w)∈disk := by
      simpa [disk,mem_ball,dist_zero_right] using hn.2
    have hratio (v : ℂ) (hv : v∈c.zeros) : v/Complex.exp (r73_sourceZ r w)∈disk := by
      have hh : ‖v/Complex.exp (r73_sourceZ r w)‖<1 := by
        rw [norm_div]
        exact (div_lt_one (norm_pos_iff.mpr (Complex.exp_ne_zero _))).2 ((hc.1 v hv).trans_lt hn.1)
      simpa [disk,mem_ball,dist_zero_right] using hh
    rw [hZ w] at hd
    refine ⟨hd,?_,?_⟩
    · have h := hratio a ha
      rw [hZ w,← div_div] at h
      exact h
    · have h := hratio b hb
      rw [hZ w,← div_div] at h
      exact h
  have he (w : ℂ) (hw : w∈goldberg_horizStrip (r73_sourceH r)) :
      Complex.exp (J w)=c.f ((R:ℂ)*Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w))/
        (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w))^2 := by
    have h := hex w hw
    rw [Complex.exp_add,show 2*(2*(Real.pi:ℂ)*Complex.I)*w=
      (2:ℕ)*( (2*(Real.pi:ℂ)*Complex.I)*w) by push_cast; ring,
      Complex.exp_nat_mul,hZ w] at h
    exact (eq_div_iff (pow_ne_zero _ (Complex.exp_ne_zero _))).2 h
  obtain ⟨L,N,hL,hN,hdec,hder⟩ := r92_actual_log_split c.f H J a b R
    (r73_sourceH r) hR hR1 (r73_sourceH_pos r hr hr1)
    ((hc.1 a ha).trans_lt hRr) ((hc.1 b hb).trans_lt hRr)
    hH hH0 hfac hJ hmap he
  let g : ℂ → ℂ := fun z => L z+N z⁻¹
  have hn : ContinuousOn (fun z : ℂ => N z⁻¹) (sphere (0:ℂ) 1) := by
    apply hN.continuousOn.comp
    · apply continuousOn_id.inv₀
      intro z hz
      have h : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
      change z≠0
      exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
    · intro z hz
      have h : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
      rw [mem_closedBall,dist_zero_right,norm_inv,h,inv_one]
  have hg : ContinuousOn g (sphere (0:ℂ) 1) :=
    (hL.continuousOn.mono sphere_subset_closedBall).add hn
  refine ⟨g,hg,hdec,?_⟩
  intro w hw
  rw [r90_log_derivative_projection g L N hL hN hg (fun z hz => rfl) R w hw,
    hder w hw,← mul_assoc,← pow_two,← Complex.ofReal_pow,hR2]


end
end Goldberg

#print axioms Goldberg.r92_actual_log_split

#print axioms Goldberg.r92_source_scale
#print axioms Goldberg.r92_actual_g1_projection
