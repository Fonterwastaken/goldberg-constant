import R103G8Kernel
import R102ActualLogSplit
import ActualJensenLower
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Goldberg
open Complex Metric Set NoWanderingDomains
open scoped BigOperators ComplexConjugate
noncomputable section

private theorem r103_inv_on_sphere (N : ℂ → ℂ)
    (hN : DifferentiableOn ℂ N (closedBall (0:ℂ) 1)) :
    ContinuousOn (fun z => N z⁻¹) (sphere (0:ℂ) 1) := by
  apply hN.continuousOn.comp
  · apply continuousOn_id.inv₀
    intro z hz
    change z≠0
    have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
    exact norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  · intro z hz
    have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
    rw [mem_closedBall,dist_zero_right,norm_inv,hn,inv_one]

/-- Poisson extension of the actual split: inversion of the negative
part conjugates the evaluation point, not the analytic coefficients. -/
theorem r103_poisson_split (g L N : ℂ → ℂ) (w : ℂ)
    (hL : DifferentiableOn ℂ L (closedBall (0:ℂ) 1))
    (hN : DifferentiableOn ℂ N (closedBall (0:ℂ) 1))
    (hg : ContinuousOn g (sphere (0:ℂ) 1))
    (hdec : ∀ z∈sphere (0:ℂ) 1,g z=L z+N z⁻¹)
    (hw : w∈ball (0:ℂ) 1) :
    Real.circleAverage (fun z => poissonKernel 0 w z*(g z).re) 0 1 =
      (L w+N (conj w)).re := by
  let p := poissonKernel 0 w
  have hp : ContinuousOn p (sphere (0:ℂ) 1) := by
    unfold p
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw)
  have hcL : ContinuousOn L (sphere (0:ℂ) 1) := hL.continuousOn.mono sphere_subset_closedBall
  have hcN := r103_inv_on_sphere N hN
  have hL' : DiffContOnCl ℂ L (ball (0:ℂ) 1) :=
    (hL.mono closure_ball_subset_closedBall).diffContOnCl
  have hN' : DiffContOnCl ℂ N (ball (0:ℂ) 1) :=
    (hN.mono closure_ball_subset_closedBall).diffContOnCl
  have hwc : conj w∈ball (0:ℂ) 1 := by
    simpa [mem_ball,dist_zero_right,Complex.norm_conj] using hw
  have hLp : Real.circleAverage (fun z => p z • L z) 0 1=L w := by
    exact hL'.circleAverage_poissonKernel_smul hw
  have hNp : Real.circleAverage (fun z => p z • N z⁻¹) 0 1=N (conj w) := by
    calc
      _ = Real.circleAverage (fun z => poissonKernel 0 (conj w) z⁻¹ • N z⁻¹) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
        have he : p z=poissonKernel 0 (conj w) z⁻¹ := by
          unfold p
          rw [Complex.inv_eq_conj hn,poissonKernel_def,poissonKernel_def]
          simp only [sub_zero,Complex.norm_conj,← map_sub]
        rw [he]
      _ = Real.circleAverage (fun z => poissonKernel 0 (conj w) z • N z) 0 1 :=
        Real.circleAverage_zero_one_congr_inv
      _ = _ := hN'.circleAverage_poissonKernel_smul hwc
  have hiL : CircleIntegrable (fun z => p z • L z) 0 1 := (hp.smul hcL).circleIntegrable (by norm_num)
  have hiN : CircleIntegrable (fun z => p z • N z⁻¹) 0 1 := (hp.smul hcN).circleIntegrable (by norm_num)
  have hsplit : Real.circleAverage (fun z => p z • g z) 0 1=L w+N (conj w) := by
    calc
      _ = Real.circleAverage (fun z => p z • L z+p z • N z⁻¹) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        rw [hdec z (by simpa using hz),smul_add]
      _ = _ := by rw [Real.circleAverage_fun_add hiL hiN,hLp,hNp]
  have hi : CircleIntegrable (fun z => p z • g z) 0 1 := (hp.smul hg).circleIntegrable (by norm_num)
  have he := Complex.reCLM.circleAverage_comp_comm hi
  rw [hsplit] at he
  simpa [Function.comp_def,Complex.smul_re,smul_eq_mul,p] using he

/-- The subtracted Cauchy functional isolates precisely the part
bounded by the signed finite G8 polynomial certificate. -/
theorem r103_joint_functional (g L N : ℂ → ℂ) (w c : ℂ)
    (hL : DifferentiableOn ℂ L (closedBall (0:ℂ) 1))
    (hN : DifferentiableOn ℂ N (closedBall (0:ℂ) 1))
    (hg : ContinuousOn g (sphere (0:ℂ) 1))
    (hdec : ∀ z∈sphere (0:ℂ) 1,g z=L z+N z⁻¹)
    (hw : w∈ball (0:ℂ) 1) :
    Real.circleAverage (fun z => z*(r103_q w z-c)*g z) 0 1 =
      L w+N 0-c*Real.circleAverage (fun z => z*g z) 0 1 := by
  have hn : ‖w‖<1 := by simpa [mem_ball,dist_zero_right] using hw
  let k : ℂ → ℂ := fun z => z/(z-w)
  have hk : ContinuousOn k (sphere (0:ℂ) 1) := by
    have h := continuous_id.continuousOn.mul (r103_q_continuous w hn)
    simpa [k,r103_q,div_eq_mul_inv] using h
  have hLc := hL.continuousOn.mono sphere_subset_closedBall
  have hNc := r103_inv_on_sphere N hN
  have hc : Real.circleAverage (fun z => k z*g z) 0 1=L w+N 0 := by
    calc
      _ = Real.circleAverage (fun z => k z*L z+k z*N z⁻¹) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        change k z*g z=k z*L z+k z*N z⁻¹
        rw [hdec z (by simpa using hz),mul_add]
      _ = _ := by
        have hsum := Real.circleAverage_fun_add
          ((hk.mul hLc).circleIntegrable (by norm_num))
          ((hk.mul hNc).circleIntegrable (by norm_num))
        change Real.circleAverage (fun z => k z*L z+k z*N z⁻¹) 0 1 =
          Real.circleAverage (fun z => k z*L z) 0 1+
            Real.circleAverage (fun z => k z*N z⁻¹) 0 1 at hsum
        rw [hsum]
        exact congrArg₂ (·+·) (r90_positive_projection L w hL hw)
          (r90_negative_projection N w hN hw)
  have h1 : CircleIntegrable (fun z => k z*g z) 0 1 := (hk.mul hg).circleIntegrable (by norm_num)
  have h2 : CircleIntegrable (fun z => c • (z*g z)) 0 1 :=
    (continuousOn_const.smul (continuous_id.continuousOn.mul hg)).circleIntegrable (by norm_num)
  calc
    _ = Real.circleAverage (fun z => k z*g z-c • (z*g z)) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [k,r103_q,smul_eq_mul,div_eq_mul_inv,one_mul]
      ring
    _ = _ := by rw [Real.circleAverage_fun_sub h1 h2,Real.circleAverage_fun_smul,hc,smul_eq_mul]

/-- A point on the unit circle is obtained from a real source-strip
parameter. Thus the real part of the actual periodic logarithm is
the actual boundary log modulus, without assuming a Fourier identity. -/
theorem r103_actual_boundary_real (f J g : ℂ → ℂ) (r h R : ℝ) (m : ℕ)
    (hh : 0<h)
    (hdec : ∀ w∈goldberg_horizStrip h,
      J w=g (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w)))
    (hex : ∀ w∈goldberg_horizStrip h,
      Complex.exp (J w+(m:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*w)=
        f ((R:ℂ)*Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w))) :
    ∀ z∈sphere (0:ℂ) 1,(g z).re=Real.log ‖f ((R:ℂ)*z)‖ := by
  intro z hz
  have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
  let x : ℝ := Complex.arg z/(2*Real.pi)
  have hx : (x:ℂ)∈goldberg_horizStrip h := by
    change -h<(x:ℂ).im ∧ (x:ℂ).im<h
    simpa using And.intro (show -h<0 by linarith) hh
  have hZ : Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(x:ℂ))=z := by
    have he : (2*(Real.pi:ℂ)*Complex.I)*(x:ℂ)=(Complex.arg z:ℂ)*Complex.I := by
      dsimp [x]
      push_cast
      field_simp [Real.pi_ne_zero] <;> ring
    rw [he]
    simpa [hn] using Complex.norm_mul_exp_arg_mul_I z
  have he := hex (x:ℂ) hx
  rw [hZ,hdec (x:ℂ) hx,hZ] at he
  have hr := congrArg (fun z : ℂ => ‖z‖) he
  rw [Complex.norm_exp,Complex.add_re] at hr
  have hm : ((m:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(x:ℂ)).re=0 := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [hm,add_zero] at hr
  rw [← hr,Real.log_exp]

/-- Actual G8 Jensen upper bound from its own source logarithm and
zero multiplicities. Only the finite signed projection remains to
be bounded; no separately supplied moment or Jensen value occurs. -/
theorem r103_actual_jensen_upper (c : Configuration)
    (hc : c.Encloses (51/2000:ℝ)) (b : ℂ) (hb : b∈c.ones)
    (J : ℂ → ℂ)
    (hJ : DifferentiableOn ℂ J (goldberg_horizStrip (r73_sourceH (51/2000))))
    (hex : ∀ w∈goldberg_horizStrip (r73_sourceH (51/2000)),
      Complex.exp (J w+(c.zeroMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*w)=
        c.f (Complex.exp (r73_sourceZ (51/2000) w))) :
    let R := Real.exp (Real.log (51/2000:ℝ)/2)
    let w := b/(R:ℂ)
    ∃ g : ℂ → ℂ, ContinuousOn g (sphere (0:ℂ) 1) ∧
      (∀ x∈goldberg_horizStrip (r73_sourceH (51/2000)),
        J x=g (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*x))) ∧
      ∀ a : ℂ,
        (349/300:ℝ)*(c.zeroMass:ℝ)≤
          (Real.circleAverage (fun z => z*(r103_q w z-a)*g z) 0 1).re+
          ‖a‖*((c.zeroMass:ℝ)*R)+(c.zeroMass:ℝ)*(51/2000) := by
  dsimp only
  let r : ℝ := 51/2000
  let R := Real.exp (Real.log r/2)
  let w := b/(R:ℂ)
  have hr : 0<r := by norm_num [r]
  have hr1 : r<1 := by norm_num [r]
  obtain ⟨hR,hR1,hR2,hZ⟩ := r92_source_scale r hr hr1
  obtain ⟨g,L,N,hL,hN,hg,hdec,hsplit,hmoment,hmom,htail⟩ :=
    r102_actual_log_split c r hr hr1 hc J hJ hex
  have hw : ‖w‖≤R := by
    dsimp [w]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    apply (div_le_iff₀ hR).2
    rw [← pow_two,hR2]
    exact hc.2 b hb
  have hw' : w∈ball (0:ℂ) 1 := by
    simpa [mem_ball,dist_zero_right] using hw.trans_lt hR1
  have hcw : conj w∈closedBall (0:ℂ) R := by
    simpa [mem_closedBall,dist_zero_right,Complex.norm_conj] using hw
  have hreal := r103_actual_boundary_real c.f J g r (r73_sourceH r) R c.zeroMass
    (r73_sourceH_pos r hr hr1) hdec
    (fun x hx => by rw [← hZ x]; exact hex x hx)
  have hR' : R=Real.sqrt r := by
    rw [← hR2,Real.sqrt_sq_eq_abs,abs_of_pos hR]
  have hlo := ActualJensen.r77_actual_jensen_lower c hc b hb
  change _≤Real.circleAverage (fun z => poissonKernel 0 (b/(Real.sqrt r:ℂ)) z*
    Real.log ‖c.f ((Real.sqrt r:ℂ)*z)‖) 0 1 at hlo
  rw [← hR'] at hlo
  have he : Real.circleAverage (fun z => poissonKernel 0 w z*(g z).re) 0 1 =
      Real.circleAverage (fun z => poissonKernel 0 w z*Real.log ‖c.f ((R:ℂ)*z)‖) 0 1 := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [hreal z (by simpa using hz)]
  change _≤Real.circleAverage (fun z => poissonKernel 0 w z*Real.log ‖c.f ((R:ℂ)*z)‖) 0 1 at hlo
  rw [← he,r103_poisson_split g L N w hL hN hg hsplit hw'] at hlo
  refine ⟨g,hg,hdec,?_⟩
  intro a
  have hF := r103_joint_functional g L N w a hL hN hg hsplit hw'
  have ht := htail (conj w) hcw
  have hmul := mul_le_mul_of_nonneg_left hmom (norm_nonneg a)
  have hre := Complex.re_le_norm (a*Real.circleAverage (fun z => z*g z) 0 1)
  rw [norm_mul] at hre
  have heq := congrArg Complex.re hF
  simp only [Complex.sub_re,Complex.add_re] at heq
  rw [Complex.add_re] at hlo
  rw [Complex.sub_re] at ht
  linarith only [hlo,ht,hmul,hre,heq]

end
end Goldberg

#print axioms Goldberg.r103_poisson_split
#print axioms Goldberg.r103_joint_functional
#print axioms Goldberg.r103_actual_boundary_real
#print axioms Goldberg.r103_actual_jensen_upper
