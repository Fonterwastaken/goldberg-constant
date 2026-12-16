import Goldberg.R35ThetaTail

namespace Goldberg
noncomputable section
open scoped BigOperators

/-- Summation of one arithmetic progression of omitted frequencies.
The input is a coefficient envelope, not a claimed bound on its sum. -/
theorem r42_alias_progression (f : ℕ → ℂ) (M q : ℝ) (N d : ℕ)
    (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1) (hN : 0 < N)
    (hf : ∀ k, ‖f k‖ ≤ M*q^(d+N*k)) :
    Summable (fun k => ‖f k‖) ∧
    ‖∑' k, f k‖ ≤ M*q^d/(1-q^N) := by
  have hqN : q^N < 1 := by
    simpa using pow_lt_pow_left₀ hq1 hq0 (n := N) (ne_of_gt hN)
  have hg : Summable (fun k : ℕ => M*q^d*(q^N)^k) :=
    (summable_geometric_of_lt_one (pow_nonneg hq0 N) hqN).mul_left _
  have hbound (k : ℕ) : ‖f k‖ ≤ M*q^d*(q^N)^k := by
    calc
      _ ≤ M*q^(d+N*k) := hf k
      _ = _ := by rw [pow_add,pow_mul]; ring
  have hs : Summable (fun k => ‖f k‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  refine ⟨hs,?_⟩
  calc
    _ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, M*q^d*(q^N)^k := hs.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (pow_nonneg hq0 N) hqN,div_eq_mul_inv]

/-- Both sides of the alias lattice, with d=N-|n|. -/
theorem r42_alias_two_tails (p m : ℕ → ℂ) (M q : ℝ) (N d : ℕ)
    (hM : 0≤M) (hq0 : 0≤q) (hq1 : q<1) (hN : 0<N)
    (hp : ∀ k, ‖p k‖≤M*q^(d+N*k))
    (hm : ∀ k, ‖m k‖≤M*q^(d+N*k)) :
    ‖(∑' k, p k)+(∑' k, m k)‖ ≤ 2*M*q^d/(1-q^N) := by
  have h1 := (r42_alias_progression p M q N d hM hq0 hq1 hN hp).2
  have h2 := (r42_alias_progression m M q N d hM hq0 hq1 hN hm).2
  calc
    _ ≤ ‖∑' k,p k‖+‖∑' k,m k‖ := norm_add_le _ _
    _ ≤ M*q^d/(1-q^N)+M*q^d/(1-q^N) := add_le_add h1 h2
    _ = _ := by ring

/-- A single rational bound dominates the alias errors in all five
128-point modular coefficient certificates. -/
theorem r42_alias_numeric :
    2*(1500:ℝ)*(2/5:ℝ)^112/(1-(2/5:ℝ)^128) < 1/10^40 := by
  norm_num

end
end Goldberg
#print axioms Goldberg.r42_alias_progression
#print axioms Goldberg.r42_alias_two_tails
#print axioms Goldberg.r42_alias_numeric
