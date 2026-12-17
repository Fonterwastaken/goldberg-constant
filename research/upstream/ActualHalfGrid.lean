import ActualInverseHeight

namespace NoWanderingDomains
open Complex Set MeasureTheory
open scoped BigOperators ComplexConjugate
noncomputable section

/-- The actual half-grid quadrature is the real part of the full
32-point DFT, not an independent approximate numerical operation. -/
theorem r79_phase_real (n : ℤ) (x : ℝ) :
    (r55_phase n x).re=Real.cos (2*Real.pi*(n:ℝ)*x) := by
  unfold r55_phase
  let z : ℂ := -(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(x:ℂ)
  have hre : z.re=0 := by
    dsimp [z]
    simp [Complex.mul_re,Complex.mul_im]
  have him : z.im=-(2*Real.pi*(n:ℝ)*x) := by
    dsimp [z]
    norm_num [Complex.mul_re,Complex.mul_im] <;> ring <;> simp
  change (Complex.exp z).re=_
  rw [Complex.exp_re,hre,Real.exp_zero,one_mul,him,Real.cos_neg]

/-- Exact pairing for a symmetric 32-point sequence, including both
unpaired endpoints and Nyquist. -/
theorem r79_half_sum (v : ℕ → ℝ)
    (hpair : ∀ i≤32,v (32-i)=v i) :
    (∑ i∈Finset.range 32,v i)=
      ∑ i∈Finset.range 17,(if i=0 ∨ i=16 then 1 else 2)*v i := by
  have h31 : v 31=v 1 := by simpa using hpair 1 (by decide)
  have h30 : v 30=v 2 := by simpa using hpair 2 (by decide)
  have h29 : v 29=v 3 := by simpa using hpair 3 (by decide)
  have h28 : v 28=v 4 := by simpa using hpair 4 (by decide)
  have h27 : v 27=v 5 := by simpa using hpair 5 (by decide)
  have h26 : v 26=v 6 := by simpa using hpair 6 (by decide)
  have h25 : v 25=v 7 := by simpa using hpair 7 (by decide)
  have h24 : v 24=v 8 := by simpa using hpair 8 (by decide)
  have h23 : v 23=v 9 := by simpa using hpair 9 (by decide)
  have h22 : v 22=v 10 := by simpa using hpair 10 (by decide)
  have h21 : v 21=v 11 := by simpa using hpair 11 (by decide)
  have h20 : v 20=v 12 := by simpa using hpair 12 (by decide)
  have h19 : v 19=v 13 := by simpa using hpair 13 (by decide)
  have h18 : v 18=v 14 := by simpa using hpair 14 (by decide)
  have h17 : v 17=v 15 := by simpa using hpair 15 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num
  rw [h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31]
  ring

theorem r79_dft_half_real (U : ℝ → ℝ) (hs : ∀ x : ℝ,U (1-x)=U x)
    (n : ℕ) :
    ((∑ j∈Finset.range 32, (U ((j:ℝ)/32):ℂ)*r55_phase (n:ℤ) ((j:ℝ)/32))/(32:ℂ)).re=
      (∑ j∈Finset.range 17,(if j=0 ∨ j=16 then 1 else 2)*
        U ((j:ℝ)/32)*Real.cos (Real.pi*((n*j:ℕ):ℝ)/16))/32 := by
  let v : ℕ → ℝ := fun i =>
    U ((i:ℝ)/32)*(r55_phase (n:ℤ) ((i:ℝ)/32)).re
  have hp (i : ℕ) (hi : i≤32) : v (32-i)=v i := by
    have he : (((32-i:ℕ):ℝ)/32)=1-(i:ℝ)/32 := by
      rw [Nat.cast_sub hi]
      norm_num
      ring
    dsimp [v]
    rw [he,hs,r77_phase_reflect]
    have hc := congrArg Complex.re (r55_phase_conj (n:ℤ) ((i:ℝ)/32))
    rw [Complex.conj_re] at hc
    rw [hc]
  have h32 : (32:ℂ)=((32:ℝ):ℂ) := by norm_num
  rw [h32,Complex.div_ofReal_re]
  change Complex.reAddGroupHom (∑ j∈Finset.range 32, (U ((j:ℝ)/32):ℂ)*r55_phase (n:ℤ) ((j:ℝ)/32))/32 = _
  rw [map_sum (Complex.reAddGroupHom)]
  simp only [Complex.coe_reAddGroupHom]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change (∑ j∈Finset.range 32,v j)/32=_
  rw [r79_half_sum v hp]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  dsimp [v]
  rw [r79_phase_real]
  have harg : 2*Real.pi*((n:ℤ):ℝ)*((j:ℝ)/32)=
      Real.pi*((n*j:ℕ):ℝ)/16 := by push_cast; ring
  rw [harg]
  ring

/-- The actual real Fourier integral is within the certified alias
budget of the actual weighted half-grid quadrature. The remaining
hypothesis is the genuine geometric coefficient envelope. -/
theorem r79_actual_half_alias (U : ℝ → ℝ)
    (hc : Continuous U) (hs : ∀ x : ℝ,U (1-x)=U x)
    (M q : ℝ) (hM : 0≤M) (hq0 : 0≤q) (hq1 : q<1)
    (hA : ∀ j : ℤ,j≠0 → ‖r55_coeff (fun x => (U x:ℂ)) j‖≤M*q^j.natAbs)
    (n : ℕ) (hn : n≤16) :
    |(r55_coeff (fun x => (U x:ℂ)) (n:ℤ)).re-
      (∑ j∈Finset.range 17,(if j=0 ∨ j=16 then 1 else 2)*
        U ((j:ℝ)/32)*Real.cos (Real.pi*((n*j:ℕ):ℝ)/16))/32|≤
      2*M*q^16/(1-q^32) := by
  let f : ℝ → ℂ := fun x => (U x:ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp hc
  have hper : f 0=f 1 := by
    dsimp [f]
    have h := hs 0
    norm_num at h
    rw [h]
  let D : ℂ := (∑ j∈Finset.range 32,f ((j:ℝ)/32)*r55_phase (n:ℤ) ((j:ℝ)/32))/32
  have hb : ‖D-r55_coeff f (n:ℤ)‖≤2*M*q^16/(1-q^32) :=
    r70_actual_dft_error f hf.continuousOn hper 32 n 16 (by decide) hn (by decide) M q hM hq0 hq1 hA
  have hr := (Complex.abs_re_le_norm (D-r55_coeff f (n:ℤ))).trans hb
  rw [Complex.sub_re,abs_sub_comm] at hr
  have hD : D.re=(∑ j∈Finset.range 17,(if j=0 ∨ j=16 then 1 else 2)*
        U ((j:ℝ)/32)*Real.cos (Real.pi*((n*j:ℕ):ℝ)/16))/32 :=
    r79_dft_half_real U hs n
  rw [hD] at hr
  exact hr

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r79_phase_real
#print axioms NoWanderingDomains.r79_half_sum
#print axioms NoWanderingDomains.r79_dft_half_real
#print axioms NoWanderingDomains.r79_actual_half_alias
