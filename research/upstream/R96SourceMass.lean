import SourceDeficit
import FourierReconstruction
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace NoWanderingDomains
open Complex Set MeasureTheory
open scoped BigOperators
noncomputable section

/-- Pair the signed coefficients before estimating. The dependence
on the imaginary mean cancels exactly, including in the tail. -/
theorem r96_pair_envelope (a b q R E t ε : ℝ)
    (hq : 0≤q) (hqR : q≤R) (hR : R<1)
    (he : ε≤E) (ht : |t|≤ε)
    (ha : a≤4*Real.pi*(q*(ε+t)+q^3*(ε-t))/(1-q^4))
    (hb : b≤4*Real.pi*(q*(ε-t)+q^3*(ε+t))/(1-q^4)) :
    a+b≤8*Real.pi*E*(R+R^3)/(1-R^4) := by
  have hR0 : 0≤R := hq.trans hqR
  have he0 : 0≤ε := (abs_nonneg t).trans ht
  have hE0 : 0≤E := he0.trans he
  have hq1 : q<1 := hqR.trans_lt hR
  have hdq : 0<1-q^4 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hq1 hq (n := 4) (by decide))
  have hdR : 0<1-R^4 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hR hR0 (n := 4) (by decide))
  have hsum : a+b≤8*Real.pi*ε*(q+q^3)/(1-q^4) := by
    have h := add_le_add ha hb
    rw [← add_div] at h
    have heq : (4*Real.pi*(q*(ε+t)+q^3*(ε-t))+
        4*Real.pi*(q*(ε-t)+q^3*(ε+t)))/(1-q^4) =
        8*Real.pi*ε*(q+q^3)/(1-q^4) := by ring
    rw [heq] at h
    exact h
  have hq3 := pow_le_pow_left₀ hq hqR 3
  have hq4 := pow_le_pow_left₀ hq hqR 4
  have hn : 8*Real.pi*ε*(q+q^3)≤8*Real.pi*E*(R+R^3) := by
    have h1 := mul_le_mul_of_nonneg_left he (show 0≤8*Real.pi by positivity)
    exact mul_le_mul h1 (add_le_add hqR hq3) (by positivity) (by positivity)
  exact hsum.trans ((div_le_div_of_nonneg_right hn hdq.le).trans
    (div_le_div_of_nonneg_left (by positivity) hdR (by linarith only [hq4])))

/-- The geometric majorant has an exact closed sum. The indices
are positive, hence the truncation after N has first omitted N+1. -/
theorem r96_geometric_mass (C R : ℝ) (N : ℕ)
    (hC : 0≤C) (hR : 0≤R) (hR1 : R<1) :
    Summable (fun k : ℕ => C*(R^(k+N+1)+R^(3*(k+N+1)))) ∧
      (∑' k : ℕ,C*(R^(k+N+1)+R^(3*(k+N+1)))) =
        C*(R^(N+1)/(1-R)+R^(3*(N+1))/(1-R^3)) := by
  have h3 : R^3<1 := by
    simpa using pow_lt_pow_left₀ hR1 hR (n := 3) (by decide)
  have hA := (summable_geometric_of_lt_one hR hR1).mul_left (C*R^(N+1))
  have hB := (summable_geometric_of_lt_one (pow_nonneg hR 3) h3).mul_left
    (C*R^(3*(N+1)))
  have he (k : ℕ) : C*(R^(k+N+1)+R^(3*(k+N+1))) =
      (C*R^(N+1))*R^k+(C*R^(3*(N+1)))*(R^3)^k := by
    rw [show k+N+1=(N+1)+k by omega, Nat.mul_add, pow_add R (N+1) k,
      pow_add R (3*(N+1)) (3*k),pow_mul R 3 k]
    ring
  simp_rw [he]
  refine ⟨hA.add hB,?_⟩
  rw [hA.tsum_add hB,tsum_mul_left,tsum_mul_left,
    tsum_geometric_of_lt_one hR hR1,tsum_geometric_of_lt_one (pow_nonneg hR 3) h3]
  ring

/-- For any absolutely summable signed series with zero constant,
the two signed tails may be paired without changing its sum. -/
theorem r96_pair_tsum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℤ → E) (hf : Summable f) (h0 : f 0=0) :
    (∑' n : ℤ,f n)=∑' k : ℕ,(f ((k+1:ℕ):ℤ)+f (-((k+1:ℕ):ℤ))) := by
  have hnat := (summable_int_iff_summable_nat_and_neg.mp hf).1
  have hn := (summable_int_iff_summable_nat_and_neg.mp hf).2
  have hp : Summable (fun k : ℕ => f ((k+1:ℕ):ℤ)) :=
    (summable_nat_add_iff 1).2 hnat
  have hm : Summable (fun k : ℕ => f (-((k+1:ℕ):ℤ))) :=
    (summable_nat_add_iff 1).2 hn
  have hneg : Summable (fun k : ℕ => f (-((k:ℤ)+1))) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hm
  rw [← tsum_nat_add_neg_add_one hf,hnat.tsum_add hneg,hnat.tsum_eq_zero_add]
  simp only [Nat.cast_zero,h0,zero_add]
  rw [hp.tsum_add hm]
  simp only [Nat.cast_add,Nat.cast_one]

/-- Absolute norm and tail of the ACTUAL source Fourier coefficients,
with a signed pair envelope from the actual strip map. The truncated
series is defined by the same coefficients, not an independent input. -/
theorem r96_actual_source_mass (f : ℝ → ℂ) (C R : ℝ)
    (hC : 0≤C) (hR : 0≤R) (hR1 : R<1)
    (hf : ContinuousOn f (Icc 0 1)) (hper : f 0=f 1)
    (hzero : r55_coeff f 0=0)
    (hb : ∀ k : ℕ,
      ‖r55_coeff f ((k+1:ℕ):ℤ)‖+‖r55_coeff f (-((k+1:ℕ):ℤ))‖≤
        C*(R^(k+1)+R^(3*(k+1)))) :
    let A := r55_coeff f
    let V := fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.range N,
      (A ((k+1:ℕ):ℤ)*r55_phase (-((k+1:ℕ):ℤ)) x+
        A (-((k+1:ℕ):ℤ))*r55_phase ((k+1:ℕ):ℤ) x)
    Summable (fun j : ℤ => ‖A j‖) ∧
      (∑' j : ℤ,‖A j‖)≤C*(R/(1-R)+R^3/(1-R^3)) ∧
      ∀ N x, x∈Ico (0:ℝ) 1 →
        ‖f x‖≤C*(R/(1-R)+R^3/(1-R^3)) ∧
        ‖f x-V N x‖≤C*(R^(N+1)/(1-R)+R^(3*(N+1))/(1-R^3)) ∧
        ‖V N x‖≤C*(R/(1-R)+R^3/(1-R^3)) := by
  dsimp only
  let A := r55_coeff f
  let B : ℕ → ℝ := fun k => C*(R^(k+1)+R^(3*(k+1)))
  have hB : Summable B := by simpa [B] using (r96_geometric_mass C R 0 hC hR hR1).1
  have hP : Summable (fun k : ℕ => ‖A ((k+1:ℕ):ℤ)‖) :=
    hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      exact (le_add_of_nonneg_right (norm_nonneg (A (-((k+1:ℕ):ℤ))))).trans (hb k))
  have hM : Summable (fun k : ℕ => ‖A (-((k+1:ℕ):ℤ))‖) :=
    hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      exact (le_add_of_nonneg_left (norm_nonneg (A ((k+1:ℕ):ℤ)))).trans (hb k))
  have hs : Summable (fun j : ℤ => ‖A j‖) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    exact ⟨(summable_nat_add_iff 1).1 hP, (summable_nat_add_iff 1).1 hM⟩
  have hmass : (∑' j : ℤ,‖A j‖)≤C*(R/(1-R)+R^3/(1-R^3)) := by
    rw [r96_pair_tsum _ hs (by simp [A,hzero])]
    have ht := (hP.add hM).tsum_le_tsum hb hB
    exact ht.trans_eq (by simpa [B] using (r96_geometric_mass C R 0 hC hR hR1).2)
  refine ⟨hs,hmass,?_⟩
  intro N x hx
  refine ⟨(r63_reconstruct_bound f hf hper hs x hx).trans hmass,?_⟩
  let F : ℤ → ℂ := fun j => A j*r55_phase (-j) x
  let G : ℕ → ℂ := fun k => F ((k+1:ℕ):ℤ)+F (-((k+1:ℕ):ℤ))
  have hFn (j : ℤ) : ‖F j‖=‖A j‖ := by simp [F,norm_mul,r55_phase_norm]
  have hFs : Summable F := Summable.of_norm (by simpa only [hFn] using hs)
  have hGnorm (k : ℕ) : ‖G k‖≤B k := by
    exact (norm_add_le _ _).trans (by rw [hFn,hFn]; exact hb k)
  have hGn : Summable (fun k => ‖G k‖) :=
    hB.of_nonneg_of_le (fun _ => norm_nonneg _) hGnorm
  have hGs : Summable G := Summable.of_norm hGn
  have hF := r63_reconstruct f hf hper hs x hx
  have hsum : f x=∑' k : ℕ,G k := by
    rw [← hF.tsum_eq]
    exact r96_pair_tsum F hFs (by simp [F,A,hzero])
  have hv : (∑ k∈Finset.range N,G k)=
      ∑ k∈Finset.range N,
        (A ((k+1:ℕ):ℤ)*r55_phase (-((k+1:ℕ):ℤ)) x+
          A (-((k+1:ℕ):ℤ))*r55_phase ((k+1:ℕ):ℤ) x) := by
    simp [G,F]
  rw [← hv,hsum]
  have htail : Summable (fun k : ℕ => ‖G (k+N)‖) := (summable_nat_add_iff N).2 hGn
  have hBt := r96_geometric_mass C R N hC hR hR1
  constructor
  · rw [← hGs.sum_add_tsum_nat_add N,add_sub_cancel_left]
    exact (norm_tsum_le_tsum_norm htail).trans
      ((htail.tsum_le_tsum (fun k => hGnorm (k+N)) hBt.1).trans_eq hBt.2)
  · refine (norm_sum_le _ _).trans ?_
    exact ((Finset.sum_le_sum (fun k _ => hGnorm k)).trans
      (hB.sum_le_tsum _ (fun k _ => by dsimp [B]; positivity))).trans_eq
      (by simpa [B] using (r96_geometric_mass C R 0 hC hR hR1).2)

/-- Actual degree-one source strip map: obtain a single normalized
periodic perturbation, its absolute coefficient mass and the
uniform error of its own truncation. No supplied coefficient
sequence or source approximation is needed. -/
theorem r96_actual_strip_source (h H E R : ℝ) (hh : 0<h)
    (hE : H-h≤E) (hR : Real.exp (-(2*Real.pi)*h)≤R) (hR1 : R<1)
    (F : ℂ → ℂ) (hd : DifferentiableOn ℂ F (goldberg_horizStrip h))
    (hper : ∀ z∈goldberg_horizStrip h,F (z+1)=F z+1)
    (hmap : ∀ z∈goldberg_horizStrip h,-H<(F z).im ∧ (F z).im<H) :
    ∃ c : ℂ, ∃ u : ℂ → ℂ,
      (∀ z,u z=2*(Real.pi:ℂ)*Complex.I*(F z-z-c)) ∧
      |c.im|≤H-h ∧
      DifferentiableOn ℂ u (goldberg_horizStrip h) ∧
      (∀ z∈goldberg_horizStrip h,u (z+1)=u z) ∧
      (∀ n : ℤ, 0<n →
        let q := Real.exp (-(2*Real.pi)*(n:ℝ)*h)
        ‖r55_coeff (fun x => u (x:ℂ)) n‖≤
          4*Real.pi*(q*(H-h+c.im)+q^3*(H-h-c.im))/(1-q^4) ∧
        ‖r55_coeff (fun x => u (x:ℂ)) (-n)‖≤
          4*Real.pi*(q*(H-h-c.im)+q^3*(H-h+c.im))/(1-q^4)) ∧
      let A := r55_coeff (fun x : ℝ => u (x:ℂ))
      let C := 8*Real.pi*E/(1-R^4)
      let V := fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.range N,
        (A ((k+1:ℕ):ℤ)*r55_phase (-((k+1:ℕ):ℤ)) x+
          A (-((k+1:ℕ):ℤ))*r55_phase ((k+1:ℕ):ℤ) x)
      Summable (fun j : ℤ => ‖A j‖) ∧
      (∑' j : ℤ,‖A j‖)≤C*(R/(1-R)+R^3/(1-R^3)) ∧
      ∀ N x, x∈Ico (0:ℝ) 1 →
        ‖u (x:ℂ)‖≤C*(R/(1-R)+R^3/(1-R^3)) ∧
        ‖u (x:ℂ)-V N x‖≤C*(R^(N+1)/(1-R)+R^(3*(N+1))/(1-R^3)) ∧
        ‖V N x‖≤C*(R/(1-R)+R^3/(1-R^3)) := by
  obtain ⟨c,u,hu,hud,hup,hm,ht,hb⟩ :=
    r62_normalized_strip_map hh F hd hper hmap
  refine ⟨c,u,hu,ht,hud,hup,hb,?_⟩
  dsimp only
  let f : ℝ → ℂ := fun x => u (x:ℂ)
  have hc : Continuous f := by
    simpa [f] using r62_line_continuous u hud 0 (by linarith) hh
  have hz : (0:ℂ)∈goldberg_horizStrip h := by
    change -h<(0:ℂ).im ∧ (0:ℂ).im<h
    simpa using And.intro (show -h<0 by linarith) hh
  have hp : f 0=f 1 := by simpa [f] using (hup 0 hz).symm
  have h0 : r55_coeff f 0=0 := by
    unfold r55_coeff r55_phase
    simpa [f] using hm 0 (by linarith) hh
  have hR0 : 0≤R := (Real.exp_pos _).le.trans hR
  have hE0 : 0≤E := ((abs_nonneg _).trans ht).trans hE
  have hdR : 0<1-R^4 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hR1 hR0 (n := 4) (by decide))
  let C := 8*Real.pi*E/(1-R^4)
  have hC : 0≤C := by dsimp [C]; positivity
  apply r96_actual_source_mass f C R hC hR0 hR1 hc.continuousOn hp h0
  intro k
  let n : ℕ := k+1
  let q := Real.exp (-(2*Real.pi)*(n:ℝ)*h)
  have hq : q≤R^n := by
    have he : q=(Real.exp (-(2*Real.pi)*h))^n := by
      dsimp [q]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hR n
  have hRn : R^n≤R := by
    dsimp [n]
    rw [pow_succ]
    have h := pow_le_one₀ hR0 hR1.le (n := k)
    simpa using mul_le_mul_of_nonneg_right h hR0
  have hRn1 : R^n<1 := hRn.trans_lt hR1
  have he := hb (n:ℤ) (by dsimp [n]; exact_mod_cast Nat.succ_pos k)
  simp only [Int.cast_natCast] at he
  have h := r96_pair_envelope _ _ q (R^n) E c.im (H-h)
    (Real.exp_pos _).le hq hRn1 hE ht he.1 he.2
  have hden : 0<1-(R^n)^4 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hRn1 (pow_nonneg hR0 n) (n := 4) (by decide))
  have hd := pow_le_pow_left₀ (pow_nonneg hR0 n) hRn 4
  have h' := h.trans (div_le_div_of_nonneg_left
    (show 0≤8*Real.pi*E*(R^n+(R^n)^3) by positivity) hdR
    (by linarith only [hd]))
  change _ ≤ C*(R^n+R^(3*n))
  calc
    _ ≤ 8*Real.pi*E*(R^n+(R^n)^3)/(1-R^4) := h'
    _ = _ := by dsimp [C]; rw [Nat.mul_comm 3 n,pow_mul]; ring


end
end NoWanderingDomains

#print axioms NoWanderingDomains.r96_pair_envelope
#print axioms NoWanderingDomains.r96_geometric_mass
#print axioms NoWanderingDomains.r96_pair_tsum
#print axioms NoWanderingDomains.r96_actual_source_mass

#print axioms NoWanderingDomains.r96_actual_strip_source
