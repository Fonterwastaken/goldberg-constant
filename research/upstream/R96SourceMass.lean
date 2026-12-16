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
    convert h using 1 <;> ring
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
    rw [show k+N+1=(N+1)+k by omega, pow_add, Nat.mul_add,pow_add,pow_mul R 3 k]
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
  have hnat := (summable_int_iff_summable_nat_and_neg_add_one.mp hf).1
  have hneg := (summable_int_iff_summable_nat_and_neg_add_one.mp hf).2
  have hp : Summable (fun k : ℕ => f ((k+1:ℕ):ℤ)) :=
    (summable_nat_add_iff 1).2 hnat
  have hm : Summable (fun k : ℕ => f (-((k+1:ℕ):ℤ))) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hneg
  rw [← tsum_nat_add_neg_add_one hf,hnat.tsum_add hneg,hnat.tsum_eq_zero_add,h0,zero_add]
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
        ‖f x-V N x‖≤C*(R^(N+1)/(1-R)+R^(3*(N+1))/(1-R^3)) ∧
        ‖V N x‖≤C*(R/(1-R)+R^3/(1-R^3)) := by
  dsimp only
  let A := r55_coeff f
  let B : ℕ → ℝ := fun k => C*(R^(k+1)+R^(3*(k+1)))
  have hB : Summable B := by simpa [B] using (r96_geometric_mass C R 0 hC hR hR1).1
  have hP : Summable (fun k : ℕ => ‖A ((k+1:ℕ):ℤ)‖) :=
    hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      have h := hb k
      dsimp [A,B] at *
      linarith [norm_nonneg (r55_coeff f (-((k+1:ℕ):ℤ)))])
  have hM : Summable (fun k : ℕ => ‖A (-((k+1:ℕ):ℤ))‖) :=
    hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      have h := hb k
      dsimp [A,B] at *
      linarith [norm_nonneg (r55_coeff f ((k+1:ℕ):ℤ))])
  have hs : Summable (fun j : ℤ => ‖A j‖) := by
    apply summable_int_iff_summable_nat_and_neg_add_one.mpr
    exact ⟨(summable_nat_add_iff 1).1 hP, by simpa [Nat.cast_add] using hM⟩
  have hmass : (∑' j : ℤ,‖A j‖)≤C*(R/(1-R)+R^3/(1-R^3)) := by
    rw [r96_pair_tsum _ hs (by simp [A,hzero])]
    have ht := (hP.add hM).tsum_le_tsum hb hB
    exact ht.trans_eq (by simpa [B] using (r96_geometric_mass C R 0 hC hR hR1).2)
  refine ⟨hs,hmass,?_⟩
  intro N x hx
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

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r96_pair_envelope
#print axioms NoWanderingDomains.r96_geometric_mass
#print axioms NoWanderingDomains.r96_pair_tsum
#print axioms NoWanderingDomains.r96_actual_source_mass
