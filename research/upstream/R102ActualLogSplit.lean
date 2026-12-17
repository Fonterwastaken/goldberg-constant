import R102NegativeMoment
import R92LogProjection

namespace Goldberg
open Complex Metric Set Filter NoWanderingDomains
open scoped BigOperators Topology
noncomputable section

/-- The actual periodic source logarithm determines its own first
negative Laurent moment, including every zero multiplicity. -/
theorem r102_actual_log_split (c : Configuration) (r : ℝ)
    (hr : 0<r) (hr1 : r<1) (hc : c.Encloses r)
    (J : ℂ → ℂ)
    (hJ : DifferentiableOn ℂ J (goldberg_horizStrip (r73_sourceH r)))
    (hex : ∀ w∈goldberg_horizStrip (r73_sourceH r),
      Complex.exp (J w+(c.zeroMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*w)=
        c.f (Complex.exp (r73_sourceZ r w))) :
    let R := Real.exp (Real.log r/2)
    ∃ g L N : ℂ → ℂ,
      DifferentiableOn ℂ L (closedBall (0:ℂ) 1) ∧
      DifferentiableOn ℂ N (closedBall (0:ℂ) 1) ∧
      ContinuousOn g (sphere (0:ℂ) 1) ∧
      (∀ w∈goldberg_horizStrip (r73_sourceH r),
        J w=g (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w))) ∧
      (∀ z∈sphere (0:ℂ) 1,g z=L z+N z⁻¹) ∧
      Real.circleAverage (fun z => z*g z) 0 1=
        -(∑ i∈normalizedZeroIndex c,i.1/(R:ℂ)) ∧
      ‖Real.circleAverage (fun z => z*g z) 0 1‖≤(c.zeroMass:ℝ)*R ∧
      (∀ z∈closedBall (0:ℂ) R,(N z-N 0).re≤(c.zeroMass:ℝ)*r) := by
  classical
  dsimp only
  let R := Real.exp (Real.log r/2)
  obtain ⟨hR,hR1,hR2,hZ⟩ := r92_source_scale r hr hr1
  have hRr : r<R := by
    have hp := mul_pos hR (sub_pos.mpr hR1)
    nlinarith only [hp,hR2]
  have hRn : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let S := normalizedZeroIndex c
  let a : (Σ _ : ℂ, ℕ) → ℂ := fun i => i.1/(R:ℂ)
  have ha (i : Σ _ : ℂ, ℕ) (hi : i∈S) : ‖a i‖≤R := by
    dsimp [a]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    apply (div_le_iff₀ hR).2
    rw [← pow_two,hR2]
    exact hc.1 _ (normalizedZeroIndex_mem c i hi)
  obtain ⟨H,hH,hH0,hfac⟩ := c.zero_factorization
  obtain ⟨G,hG,hGe⟩ := exists_log_of_ball_of_ne_zero hH hH0
  have hunit (z : ℂ) (hz : z∈disk) : (1:ℂ)-z≠0 := by
    intro he
    have hz' : z=1 := (sub_eq_zero.mp he).symm
    rw [hz'] at hz
    simpa [disk,mem_ball,dist_zero_right] using hz
  obtain ⟨B,hB,hBe0⟩ := exists_log_of_ball_of_ne_zero
    ((differentiableOn_const (1:ℂ)).sub differentiableOn_id :
      DifferentiableOn ℂ (fun z : ℂ => 1-z) disk) hunit
  have hBe (z : ℂ) (hz : z∈disk) : Complex.exp (B z)=1-z := hBe0 z hz
  let Z : ℂ → ℂ := fun w => Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w)
  let V := goldberg_horizStrip (r73_sourceH r)
  let L : ℂ → ℂ := fun z => G ((R:ℂ)*z)
  let N₀ : ℂ → ℂ := fun z => (c.zeroMass:ℂ)*(Real.log R:ℂ)+∑ i∈S,B (a i*z)
  let Q : ℂ → ℂ := fun w => L (Z w)+N₀ (Z w)⁻¹
  have hZd : Differentiable ℂ Z := by unfold Z; fun_prop
  have hZn (w : ℂ) : Z w≠0 := Complex.exp_ne_zero _
  have hmaps (w : ℂ) (hw : w∈V) : (R:ℂ)*Z w∈disk := by
    have hn := goldberg_exp_in_annulus hr (r73_sourceZ_maps r w hw)
    have hd : Complex.exp (r73_sourceZ r w)∈disk := by
      simpa [disk,mem_ball,dist_zero_right] using hn.2
    rw [hZ w] at hd
    exact hd
  have hmapa (w : ℂ) (hw : w∈V) (i : Σ _ : ℂ, ℕ) (hi : i∈S) :
      a i*(Z w)⁻¹∈disk := by
    have hn := goldberg_exp_in_annulus hr (r73_sourceZ_maps r w hw)
    have hratio : ‖i.1/Complex.exp (r73_sourceZ r w)‖<1 := by
      rw [norm_div]
      exact (div_lt_one (norm_pos_iff.mpr (Complex.exp_ne_zero _))).2
        ((hc.1 _ (normalizedZeroIndex_mem c i hi)).trans_lt hn.1)
    have he : a i*(Z w)⁻¹=i.1/Complex.exp (r73_sourceZ r w) := by
      rw [hZ w]
      change (i.1/(R:ℂ))*(Z w)⁻¹=i.1/((R:ℂ)*Z w)
      field_simp [hRn,hZn w] <;> ring
    rw [he]
    simpa [disk,mem_ball,dist_zero_right] using hratio
  have hQ : DifferentiableOn ℂ Q V := by
    have hd₁ : DifferentiableOn ℂ (fun w => G ((R:ℂ)*Z w)) V :=
      hG.comp (((differentiable_const (R:ℂ)).mul hZd).differentiableOn) hmaps
    have hd₂ : DifferentiableOn ℂ (fun w => ∑ i∈S,B (a i*(Z w)⁻¹)) V := by
      apply DifferentiableOn.fun_sum
      intro i hi
      apply hB.comp
      · exact (differentiableOn_const _).mul
          (hZd.differentiableOn.inv (fun w _ => hZn w))
      · exact fun w hw => hmapa w hw i hi
    exact hd₁.add (hd₂.const_add _)
  have hcard : S.card=c.zeroMass := by
    simp [S,normalizedZeroIndex,Configuration.zeroMass,Finset.card_sigma]
  have hprod (z : ℂ) :
      zeroPolynomial c.zeros c.zeroOrder ((R:ℂ)*z) =
        (R:ℂ)^c.zeroMass * ∏ i∈S,(z-a i) := by
    unfold zeroPolynomial Configuration.zeroMass
    have he (p : ℂ) : (R:ℂ)*z-p=(R:ℂ)*(z-p/(R:ℂ)) := by
      field_simp [hRn] <;> ring
    simp_rw [he,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    congr 1
    dsimp [S,normalizedZeroIndex,a]
    rw [Finset.prod_sigma]
    simp
  have hE (w : ℂ) (hw : w∈V) : Complex.exp (J w)=Complex.exp (Q w) := by
    have he := hex w hw
    have he' : (c.zeroMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*w =
        (c.zeroMass:ℂ)*((2*(Real.pi:ℂ)*Complex.I)*w) := by ring
    rw [Complex.exp_add,he',Complex.exp_nat_mul,hZ w] at he
    change Complex.exp (J w)*(Z w)^c.zeroMass=c.f ((R:ℂ)*Z w) at he
    rw [hfac _ (hmaps w hw),hprod] at he
    have hRexp : Complex.exp ((c.zeroMass:ℂ)*(Real.log R:ℂ)) =
        (R:ℂ)^c.zeroMass := by
      rw [Complex.exp_nat_mul,← Complex.ofReal_exp,Real.exp_log hR]
    have hprod' : (∏ i∈S,(Z w-a i)) =
        (Z w)^c.zeroMass*∏ i∈S,(1-a i*(Z w)⁻¹) := by
      have hh (i : Σ _ : ℂ, ℕ) : Z w-a i=Z w*(1-a i*(Z w)⁻¹) := by
        field_simp [hZn w] <;> ring
      simp_rw [hh,Finset.prod_mul_distrib,Finset.prod_const,hcard]
    rw [hprod'] at he
    change Complex.exp (J w)=
      Complex.exp (G ((R:ℂ)*Z w)+((c.zeroMass:ℂ)*(Real.log R:ℂ)+
        ∑ i∈S,B (a i*(Z w)⁻¹)))
    rw [Complex.exp_add,Complex.exp_add,hGe _ (hmaps w hw),hRexp,Complex.exp_sum]
    have hbprod : (∏ i∈S,Complex.exp (B (a i*(Z w)⁻¹))) =
        ∏ i∈S,(1-a i*(Z w)⁻¹) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hBe _ (hmapa w hw i hi)
    rw [hbprod]
    apply mul_right_cancel₀ (pow_ne_zero _ (hZn w))
    linear_combination he
  have hh := r73_sourceH_pos r hr hr1
  have h0 : (0:ℂ)∈V := by
    change -r73_sourceH r<(0:ℂ).im ∧ (0:ℂ).im<r73_sourceH r
    simp only [Complex.zero_im]
    exact ⟨by linarith,hh⟩
  let C := (c.zeroMass:ℂ)*(Real.log R:ℂ)+(J 0-Q 0)
  let N : ℂ → ℂ := fun z => C+∑ i∈S,B (a i*z)
  let g : ℂ → ℂ := fun z => L z+N z⁻¹
  have hLd : DifferentiableOn ℂ L (closedBall (0:ℂ) 1) := by
    apply hG.comp ((differentiable_const (R:ℂ)).mul differentiable_id).differentiableOn
    intro z hz
    have hn : ‖z‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hz
    change (R:ℂ)*z∈ball (0:ℂ) 1
    rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left hn hR.le).trans_lt (by simpa using hR1)
  have hNd : DifferentiableOn ℂ N (closedBall (0:ℂ) 1) := by
    apply DifferentiableOn.const_add
    apply DifferentiableOn.fun_sum
    intro i hi
    apply hB.comp ((differentiable_const _).mul differentiable_id).differentiableOn
    intro z hz
    have hn : ‖z‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hz
    change a i*z∈ball (0:ℂ) 1
    rw [mem_ball,dist_zero_right,norm_mul]
    exact ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans
      (by simpa using ha i hi)).trans_lt hR1
  have hg : ContinuousOn g (sphere (0:ℂ) 1) := by
    apply (hLd.continuousOn.mono sphere_subset_closedBall).add
    apply hNd.continuousOn.comp
    · apply continuousOn_id.inv₀
      intro z hz
      change z≠0
      have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
      exact norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    · intro z hz
      have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
      rw [mem_closedBall,dist_zero_right,norm_inv,hn,inv_one]
  have hdec (w : ℂ) (hw : w∈V) : J w=g (Z w) := by
    have h := r86_log_difference_constant (goldberg_horizStrip_open _)
      (goldberg_horizStrip_convex _) J Q hJ hQ hE w 0 hw h0
    dsimp [g,N,C,Q,N₀] at *
    linear_combination h
  have hmoment := r102_negative_moment g L N hLd hNd hg (fun _ _ => rfl)
  have hNder := r102_negative_sum_deriv S a B C hB hBe
  change deriv N 0= -∑ i∈S,a i at hNder
  rw [hNder] at hmoment
  refine ⟨g,L,N,hLd,hNd,hg,hdec,(fun _ _ => rfl),hmoment,?_,?_⟩
  · rw [hmoment,norm_neg]
    exact r102_actual_zero_moment_bound c r R hR hR2 hc
  · intro z hz
    have hn : ‖z‖≤R := by simpa [mem_closedBall,dist_zero_right] using hz
    have hterm (i : Σ _ : ℂ, ℕ) (hi : i∈S) : (B (a i*z)-B 0).re≤r := by
      have hnorm : ‖a i*z‖≤r := by
        rw [norm_mul,← hR2,pow_two]
        exact mul_le_mul (ha i hi) hn (norm_nonneg _) hR.le
      have hmem : a i*z∈disk := by simpa [disk,mem_ball,dist_zero_right] using hnorm.trans_lt hr1
      exact (r102_log_real_upper B hBe _ hmem).trans hnorm
    have hsum : (N z-N 0).re=∑ i∈S,(B (a i*z)-B 0).re := by
      dsimp [N]
      simp only [mul_zero,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
      change Complex.reAddGroupHom (∑ i∈S,(B (a i*z)-B 0)) =
        ∑ i∈S,Complex.reAddGroupHom (B (a i*z)-B 0)
      exact map_sum Complex.reAddGroupHom _ _
    rw [hsum]
    exact (Finset.sum_le_sum hterm).trans_eq (by simp [hcard,nsmul_eq_mul])

end
end Goldberg

#print axioms Goldberg.r102_actual_log_split
