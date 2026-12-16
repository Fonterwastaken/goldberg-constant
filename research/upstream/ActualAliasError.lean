import ActualFourierAlias
import Goldberg.R42AliasTail

namespace NoWanderingDomains
open Complex Set
open scoped BigOperators
noncomputable section

/-- Reindex the actual residue-class filter by its entire integer
lattice. This uses support inclusion, not an assumed alias identity. -/
theorem r70_alias_reindex (N n : ℕ) (hN : 0<N) (A : ℤ → ℂ) :
    (∑' k : ℤ, if (N:ℤ) ∣ (k-(n:ℤ)) then A k else 0) =
      ∑' j : ℤ, A ((n:ℤ)+(N:ℤ)*j) := by
  let e : ℤ → ℤ := fun j => (n:ℤ)+(N:ℤ)*j
  let F : ℤ → ℂ := fun k => if (N:ℤ) ∣ (k-(n:ℤ)) then A k else 0
  have hn : (N:ℤ)≠0 := by exact_mod_cast (ne_of_gt hN)
  have hi : Function.Injective e := by
    intro x y he
    change (n:ℤ)+(N:ℤ)*x=(n:ℤ)+(N:ℤ)*y at he
    exact mul_left_cancel₀ hn (add_left_cancel he)
  have hsup : Function.support F ⊆ Set.range e := by
    intro k hk
    have hdiv : (N:ℤ) ∣ (k-(n:ℤ)) := by
      by_contra hd
      change F k≠0 at hk
      exact hk (if_neg hd)
    obtain ⟨j,hj⟩ := hdiv
    refine ⟨j,?_⟩
    change (n:ℤ)+(N:ℤ)*j=k
    linarith only [hj]
  have h := hi.tsum_eq hsup
  have he (j : ℤ) : F (e j)=A (e j) := by
    have hd : (N:ℤ) ∣ (e j-(n:ℤ)) := ⟨j,by dsimp [e]; ring⟩
    exact if_pos hd
  simp_rw [he] at h
  exact h.symm

/-- Both signed progressions of omitted modes are bounded by the
same arithmetic-geometric tail. Includes n=0 and the Nyquist mode. -/
theorem r70_alias_lattice_tail (N n K : ℕ) (hN : 0<N)
    (hn : n≤K) (hK : K<N) (A : ℤ → ℂ) (M q : ℝ)
    (hM : 0≤M) (hq0 : 0≤q) (hq1 : q<1)
    (hA : ∀ j : ℤ, j≠0 → ‖A j‖≤M*q^j.natAbs) :
    ‖(∑' j : ℤ,A ((n:ℤ)+(N:ℤ)*j))-A (n:ℤ)‖≤
      2*M*q^(N-K)/(1-q^N) := by
  let p : ℕ → ℂ := fun j => A ((n:ℤ)+(N:ℤ)*((j:ℤ)+1))
  let m : ℕ → ℂ := fun j => A ((n:ℤ)-(N:ℤ)*((j:ℤ)+1))
  have hpos (j : ℕ) : 0<(n:ℤ)+(N:ℤ)*((j:ℤ)+1) := by positivity
  have hneg (j : ℕ) : (n:ℤ)-(N:ℤ)*((j:ℤ)+1)<0 := by
    have h1 : (N:ℤ)≤(N:ℤ)*((j:ℤ)+1) := by
      have hh : (0:ℤ)≤(N:ℤ)*(j:ℤ) := by positivity
      nlinarith only [hh]
    have h2 : (n:ℤ)<(N:ℤ) := by exact_mod_cast hn.trans_lt hK
    linarith only [h1,h2]
  have hp (j : ℕ) : ‖p j‖≤M*q^(N-K+N*j) := by
    have hlen : N-K+N*j≤((n:ℤ)+(N:ℤ)*((j:ℤ)+1)).natAbs := by
      have he : (N:ℤ)*((j:ℤ)+1)=((N*j:ℕ):ℤ)+(N:ℤ) := by push_cast; ring
      have hz := hpos j
      omega
    exact (hA _ (ne_of_gt (hpos j))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le hlen) hM)
  have hm (j : ℕ) : ‖m j‖≤M*q^(N-K+N*j) := by
    have hlen : N-K+N*j≤((n:ℤ)-(N:ℤ)*((j:ℤ)+1)).natAbs := by
      have he : (N:ℤ)*((j:ℤ)+1)=((N*j:ℕ):ℤ)+(N:ℤ) := by push_cast; ring
      have hz := hneg j
      omega
    exact (hA _ (ne_of_lt (hneg j))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le hlen) hM)
  have hps := (Goldberg.r42_alias_progression p M q N (N-K) hM hq0 hq1 hN hp).1
  have hms := (Goldberg.r42_alias_progression m M q N (N-K) hM hq0 hq1 hN hm).1
  let F : ℤ → ℂ := fun j => A ((n:ℤ)+(N:ℤ)*j)
  have hpF : Summable (fun j : ℕ => F ((j:ℤ)+1)) := Summable.of_norm hps
  have hmF : Summable (fun j : ℕ => F (-((j:ℤ)+1))) := by
    have he : (fun j : ℕ => F (-((j:ℤ)+1)))=m := by
      funext j
      dsimp [F,m]
      congr 1 <;> ring
    rw [he]
    exact Summable.of_norm hms
  have he := tsum_of_add_one_of_neg_add_one hpF hmF
  have hzero : F 0=A (n:ℤ) := by simp [F]
  have he' : (∑' j : ℤ,F j)-A (n:ℤ)=(∑' j,p j)+(∑' j,m j) := by
    rw [he,hzero]
    have hpEq : (fun j : ℕ => F ((j:ℤ)+1))=p := rfl
    have hmEq : (fun j : ℕ => F (-((j:ℤ)+1)))=m := by
      funext j
      dsimp [F,m]
      congr 1 <;> ring
    rw [hpEq,hmEq]
    ring
  change ‖(∑' j : ℤ,F j)-A (n:ℤ)‖≤_
  rw [he']
  exact Goldberg.r42_alias_two_tails p m M q N (N-K) hM hq0 hq1 hN hp hm

/-- The actual DFT average differs from the actual Fourier integral
by at most the certified geometric alias tail. No separate supplied
DFT or alias identity is an input. -/
theorem r70_actual_dft_error (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc 0 1)) (hper : f 0=f 1)
    (N n K : ℕ) (hN : 0<N) (hn : n≤K) (hK : K<N)
    (M q : ℝ) (hM : 0≤M) (hq0 : 0≤q) (hq1 : q<1)
    (hA : ∀ j : ℤ, j≠0 → ‖r55_coeff f j‖≤M*q^j.natAbs) :
    ‖(∑ j∈Finset.range N,f ((j:ℝ)/N)*r55_phase (n:ℤ) ((j:ℝ)/N))/(N:ℂ)
      -r55_coeff f (n:ℤ)‖≤2*M*q^(N-K)/(1-q^N) := by
  have hs := r63_geometric_coeff (r55_coeff f) M q hM hq0 hq1 hA
  have h := r64_actual_dft f hf hper hs N hN (n:ℤ)
  have he : (∑' k : ℤ,if (N:ℤ) ∣ (k-(n:ℤ)) then (N:ℂ)*r55_coeff f k else 0) =
      (N:ℂ)*(∑' k : ℤ,if (N:ℤ) ∣ (k-(n:ℤ)) then r55_coeff f k else 0) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    split_ifs <;> simp
  rw [he,r70_alias_reindex N n hN (r55_coeff f)] at h
  rw [h]
  have hnc : (N:ℂ)≠0 := by exact_mod_cast (ne_of_gt hN)
  rw [mul_comm (N:ℂ),mul_div_cancel_right₀ _ hnc]
  exact r70_alias_lattice_tail N n K hN hn hK (r55_coeff f) M q hM hq0 hq1 hA

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r70_alias_reindex
#print axioms NoWanderingDomains.r70_alias_lattice_tail
#print axioms NoWanderingDomains.r70_actual_dft_error
