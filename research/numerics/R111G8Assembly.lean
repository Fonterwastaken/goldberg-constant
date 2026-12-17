import R110ActualLaurent
import R105InputScalars

namespace Goldberg
open Complex Metric Set NoWanderingDomains
open scoped BigOperators
noncomputable section

/-- All 141 Laurent coefficients are represented in the existing
Cauchy/Jensen projection format, with the negative index -1 at q 0. -/
theorem r111_split70 (p : ℤ → ℂ) (z : ℂ) (hz : z≠0) :
    (∑ j∈r110_window 70,p j*z^j) =
      r104_poly (fun j => p (j:ℤ)) (fun j => p (-((j+1:ℕ):ℤ))) 70 69 z := by
  let I := (Finset.range 71).image (fun j : ℕ => (j:ℤ))
  let J := (Finset.range 70).image (fun j : ℕ => -((j+1:ℕ):ℤ))
  have hdis : Disjoint I J := by
    refine Finset.disjoint_left.mpr ?_
    intro j hi hj
    obtain ⟨i,hi',he⟩ := Finset.mem_image.mp hi
    obtain ⟨k,hk',hf⟩ := Finset.mem_image.mp hj
    omega
  have hcover : I ∪ J = r110_window 70 := by
    ext j
    simp only [I,J,Finset.mem_union,Finset.mem_image,Finset.mem_range,
      r110_window,Finset.mem_Icc]
    constructor
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩) <;> omega
    · intro hj
      by_cases h : 0≤j
      · exact Or.inl ⟨j.toNat,by omega,by omega⟩
      · exact Or.inr ⟨(-j-1).toNat,by omega,by omega⟩
  have hp : (∑ j∈I,p j*z^j)=r104_pos (fun j => p (j:ℤ)) 70 z := by
    unfold I r104_pos
    rw [Finset.sum_image]
    · simp [zpow_natCast]
    · intro a ha b hb he
      exact_mod_cast he
  have hn : (∑ j∈J,p j*z^j)=r104_neg (fun j => p (-((j+1:ℕ):ℤ))) 69 z⁻¹ := by
    unfold J r104_neg
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [zpow_neg,zpow_natCast,inv_pow]
    · intro a ha b hb he
      omega
  rw [← hcover,Finset.sum_union hdis,hp,hn]
  rfl

/-- Exact G8 projection for the full Laurent window. No positive
polynomial tail or coefficient-mass estimate is assumed. -/
theorem r111_full_projection (p : ℤ → ℂ) (w a : ℂ)
    (hw : w∈ball (0:ℂ) 1) :
    r104_proj w a (fun z => ∑ j∈r110_window 70,p j*z^j) =
      p 0-a*p (-1)+∑ j∈Finset.range 70,p ((j+1:ℕ):ℤ)*w^(j+1) := by
  calc
    _ = r104_proj w a (r104_poly (fun j => p (j:ℤ))
          (fun j => p (-((j+1:ℕ):ℤ))) 70 69) := by
      unfold r104_proj
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
      rw [r111_split70 p z (norm_ne_zero_iff.mp (by rw [hn]; norm_num))]
    _ = _ := by
      rw [r104_poly_projection _ _ 70 69 w a hw]
      norm_num

/-- Actual normalized source budgets are supplied by the actual
strip map, not independent free sequences. The paired truncation is
the very same one returned by R96. -/
def r111_v (u : ℂ → ℂ) (x : ℝ) : ℂ :=
  ∑ k∈Finset.range 6,
    (r55_coeff (fun t : ℝ => u (t:ℂ)) ((k+1:ℕ):ℤ)*
      r55_phase (-((k+1:ℕ):ℤ)) x+
     r55_coeff (fun t : ℝ => u (t:ℂ)) (-((k+1:ℕ):ℤ))*
      r55_phase ((k+1:ℕ):ℤ) x)

theorem r111_actual_source_budget (F : ℂ → ℂ)
    (hd : DifferentiableOn ℂ F (goldberg_horizStrip (r73_sourceH (51/2000))))
    (hper : ∀ z∈goldberg_horizStrip (r73_sourceH (51/2000)),F (z+1)=F z+1)
    (hmap : ∀ z∈goldberg_horizStrip (r73_sourceH (51/2000)),
      -r64_H31<(F z).im ∧ (F z).im<r64_H31) :
    ∃ c : ℂ,∃ u : ℂ → ℂ,
      (∀ z,u z=2*(Real.pi:ℂ)*Complex.I*(F z-z-c)) ∧
      |c.im|≤5063/100000 ∧
      ∀ x∈Ico (0:ℝ) 1,
        ‖u (x:ℂ)‖≤26/100 ∧ ‖r111_v u x‖≤26/100 ∧
        ‖u (x:ℂ)-r111_v u x‖≤4014/1000000000 := by
  obtain ⟨c,u,hu,hc,hud,hup,hb,hs,hm,hv⟩ :=
    r96_actual_strip_source (r73_sourceH (51/2000)) r64_H31
      (5063/100000) (159688/1000000)
      (r73_sourceH_pos _ (by norm_num) (by norm_num))
      r96_width32 r96_source_radius (by norm_num) F hd hper hmap
  refine ⟨c,u,hu,hc.trans r96_width32,?_⟩
  intro x hx
  obtain ⟨h1,h2,h3⟩ := hv 6 x hx
  change ‖u (x:ℂ)‖≤r96_mass (5063/100000) (159688/1000000) 0 at h1
  change ‖u (x:ℂ)-r111_v u x‖≤r96_mass (5063/100000) (159688/1000000) 6 at h2
  change ‖r111_v u x‖≤r96_mass (5063/100000) (159688/1000000) 0 at h3
  exact ⟨h1.trans r96_G8_mass.1.le,h3.trans r96_G8_mass.1.le,
    h2.trans r105_source_tail32⟩

/-- Every circle point is reached by the SAME fundamental period
used by the actual source estimates. In particular no extension of
a local approximation outside [0,1) is an extra premise. -/
theorem r111_circle_parameter (z : ℂ) (hz : z∈sphere (0:ℂ) 1) :
    ∃ x∈Ico (0:ℝ) 1, Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(x:ℂ))=z := by
  have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
  let y : ℝ := Complex.arg z/(2*Real.pi)
  let x : ℝ := y-(⌊y⌋:ℝ)
  have hy : Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(y:ℂ))=z := by
    have he : (2*(Real.pi:ℂ)*Complex.I)*(y:ℂ)=(Complex.arg z:ℂ)*Complex.I := by
      dsimp [y]
      push_cast
      field_simp [Real.pi_ne_zero] <;> ring
    rw [he]
    simpa [hn] using Complex.norm_mul_exp_arg_mul_I z
  have hx : x∈Ico (0:ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr (Int.floor_le y)
    · have h := Int.lt_floor_add_one y
      dsimp [x]
      linarith
  refine ⟨x,hx,?_⟩
  have he : (2*(Real.pi:ℂ)*Complex.I)*(y:ℂ)=
      (2*(Real.pi:ℂ)*Complex.I)*(x:ℂ)+
        ((⌊y⌋:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    dsimp [x]
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,
    _root_.one_zpow,mul_one] at hy
  exact hy

/-- Transfer a uniform approximation of the actual periodic J on its
central fundamental segment to the actual g supplied by R103. -/
theorem r111_circle_transfer (J g P : ℂ → ℂ) (h η : ℝ) (hh : 0<h)
    (hdec : ∀ x∈goldberg_horizStrip h,
      J x=g (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*x)))
    (herr : ∀ x∈Ico (0:ℝ) 1,
      ‖J (x:ℂ)-P (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(x:ℂ)))‖≤η) :
    ∀ z∈sphere (0:ℂ) 1,‖g z-P z‖≤η := by
  intro z hz
  obtain ⟨x,hx,he⟩ := r111_circle_parameter z hz
  have hx' : (x:ℂ)∈goldberg_horizStrip h := by
    change -h<(x:ℂ).im ∧ (x:ℂ).im<h
    simpa using And.intro (show -h<0 by linarith) hh
  have h1 := herr x hx
  rw [hdec _ hx',he] at h1
  exact h1

/-- Terminal conditional G8 analytic interface. The actual Jensen
lower bound and actual boundary log are constructed, rather than
premises about an independent function g. The remaining premises are
a finite polynomial approximation on the central source segment and
the explicit finite coefficient upper budget. -/
theorem r111_actual_jensen_contradiction (c : Configuration)
    (hc : c.Encloses (51/2000:ℝ)) (hm : c.zeroMass=3)
    (b : ℂ) (hb : b∈c.ones) (J : ℂ → ℂ)
    (hJ : DifferentiableOn ℂ J (goldberg_horizStrip (r73_sourceH (51/2000))))
    (hex : ∀ w∈goldberg_horizStrip (r73_sourceH (51/2000)),
      Complex.exp (J w+(c.zeroMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*w)=
        c.f (Complex.exp (r73_sourceZ (51/2000) w)))
    (p : ℤ → ℂ) (a : ℂ)
    (hB : 1/(1-(159688/1000000:ℝ)^2)+‖a‖^2≤(3/2:ℝ)^2)
    (herr : ∀ x∈Ico (0:ℝ) 1,
      ‖J (x:ℂ)-∑ j∈r110_window 70,p j*
        (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(x:ℂ)))^j‖≤2338/1000000)
    (hcap : (p 0-a*p (-1)).re+
      (∑ j∈Finset.range 70,‖p ((j+1:ℕ):ℤ)‖*(159688/1000000:ℝ)^(j+1))+
      (2338/1000000:ℝ)*(3/2)+‖a‖*(3*(159688/1000000:ℝ))+
      3*(51/2000:ℝ)<349/100) : False := by
  let r : ℝ := 51/2000
  let R : ℝ := Real.exp (Real.log r/2)
  let R0 : ℝ := 159688/1000000
  let w : ℂ := b/(R:ℂ)
  obtain ⟨hR,hR1,hR2,hZ⟩ := r92_source_scale r (by norm_num [r]) (by norm_num [r])
  have hR0 : R≤R0 := by
    change 0<R at hR
    change R^2=r at hR2
    by_contra! hbad
    have hp := mul_pos (sub_pos.mpr hbad) (show 0<R+R0 by positivity)
    norm_num [R0,r] at hp hR2
    nlinarith only [hp,hR2]
  have hw : ‖w‖≤R := by
    dsimp [w]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    apply (div_le_iff₀ hR).2
    rw [← pow_two,hR2]
    exact hc.2 b hb
  have hw0 := hw.trans hR0
  have hden : 0<1-R0^2 := by norm_num [R0]
  have hsq := pow_le_pow_left₀ (norm_nonneg w) hw0 2
  have hB' : 1/(1-‖w‖^2)+‖a‖^2≤(3/2:ℝ)^2 := by
    have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) hden
      (by linarith only [hsq] : 1-R0^2≤1-‖w‖^2)
    exact (add_le_add_right hh _).trans hB
  obtain ⟨g,hg,hdec,hlo⟩ := r103_actual_jensen_upper c hc b hb J hJ hex
  have hl := hlo a
  change (349/300:ℝ)*(c.zeroMass:ℝ)≤
    (r104_proj w a g).re+‖a‖*((c.zeroMass:ℝ)*R)+(c.zeroMass:ℝ)*r at hl
  rw [hm] at hl
  norm_num at hl
  let P := r104_poly (fun j => p (j:ℤ)) (fun j => p (-((j+1:ℕ):ℤ))) 70 69
  have ht := r111_circle_transfer J g
    (fun z => ∑ j∈r110_window 70,p j*z^j)
    (r73_sourceH r) (2338/1000000)
    (r73_sourceH_pos _ (by norm_num [r]) (by norm_num [r])) hdec herr
  have hP : ∀ z∈sphere (0:ℂ) 1,‖g z-P z‖≤2338/1000000 := by
    intro z hz
    have hn : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
    have h := ht z hz
    rw [r111_split70 p z (norm_ne_zero_iff.mp (by rw [hn]; norm_num))] at h
    exact h
  have hu := r104_finite_approx_bound g (fun j => p (j:ℤ))
    (fun j => p (-((j+1:ℕ):ℤ))) 70 69 w a R0 (2338/1000000) (3/2)
    (by norm_num [R0]) (by norm_num [R0]) hw0 (by norm_num) (by norm_num)
    hB' hg hP
  norm_num [R0] at hu
  have ha := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hR0 (by norm_num : (0:ℝ)≤3)) (norm_nonneg a)
  change ‖a‖*(3*R)≤‖a‖*(3*(159688/1000000:ℝ)) at ha
  dsimp [r] at hl
  linarith only [hl,hu,ha,hcap]

end
end Goldberg

#print axioms Goldberg.r111_split70
#print axioms Goldberg.r111_full_projection
#print axioms Goldberg.r111_actual_source_budget
#print axioms Goldberg.r111_circle_parameter
#print axioms Goldberg.r111_circle_transfer
#print axioms Goldberg.r111_actual_jensen_contradiction
