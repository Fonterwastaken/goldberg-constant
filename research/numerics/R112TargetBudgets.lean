import R111G8Assembly

namespace Goldberg
open Complex NoWanderingDomains
open scoped BigOperators
noncomputable section

/-- Pair the two signs only after intersecting each actual DFT
enclosure with its independent all-mode decay bound. -/
def r112_A (s : Bool) (n : ℕ) : ℝ :=
  min (max |(DFT65_32.lowerQ s n:ℝ)| |(DFT65_32.upperQ s n:ℝ)|)
    (640*(208/1000:ℝ)^n)

def r112_pairA (n : ℕ) : ℝ := r112_A false n+r112_A true n

def r112_W (n : ℕ) : ℝ :=
  r112_pairA n*(1376/1000:ℝ)^n*
    (r107_upperExp ((n:ℝ)*(26/100)/2))^2

def r112_T (n : ℕ) : ℝ :=
  r112_pairA n*(1376/1000:ℝ)^n*2*((n:ℝ)*(26/100))^11/
    (Nat.factorial 11:ℝ)

def r112_wTable : List ℕ :=
  [5415875864807,1546138614631,251619664129,64988675441,
   11365066122,2587591097,508647705,257847309,159252948,186435192,
   238785496,310653418,405596886,530364656,447904043,166258293]

def r112_tTable : List ℕ :=
  [1,35,376,1772,2782,3628,2997,5089,8853,25465,
   71751,187436,455132,1036889,1442187,839498]

/-- Every finite pair is checked directly against the original
DFT endpoints. The exponent is halved so the R107 proven range
[-4,4] is sufficient even for n=16. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r112_tables (n : ℕ) (hn : 0<n) (h16 : n≤16) :
    r112_W n*(10^12:ℝ)≤(r112_wTable.getD (n-1) 0:ℝ) ∧
    r112_T n*(10^12:ℝ)≤(r112_tTable.getD (n-1) 0:ℝ) := by
  interval_cases n <;>
    norm_num [r112_W,r112_T,r112_pairA,r112_A,r112_wTable,r112_tTable,
      DFT65_32.lowerQ,DFT65_32.upperQ,r107_upperExp,r107_poly,
      Finset.sum_range_succ,Nat.factorial,List.getD]

theorem r112_exp_weight (n : ℕ) (hn : n≤16) :
    Real.exp ((n:ℝ)*(26/100))≤
      (r107_upperExp ((n:ℝ)*(26/100)/2))^2 := by
  have hnR : (n:ℝ)≤16 := by exact_mod_cast hn
  have hx : |(n:ℝ)*(26/100)/2|≤4 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h := r107_exp_bound _ hx
  have he : Real.exp ((n:ℝ)*(26/100))=
      (Real.exp ((n:ℝ)*(26/100)/2))^2 := by
    rw [← Real.exp_nat_mul]
    congr 1 <;> ring
  rw [he]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h 2

/-- The actual target coefficients have the paired magnitude bound.
The constant coefficient is deliberately excluded. -/
theorem r112_actual_pair (g : ℂ → ℂ) (n : ℕ) (hn : 0<n) (h16 : n≤16)
    (hbox : ∀ s n,0<n → n≤16 →
      (DFT65_32.lowerQ s n:ℝ)≤r79_A g s n ∧
      r79_A g s n≤(DFT65_32.upperQ s n:ℝ))
    (hdec : ∀ j : ℤ,j≠0 →
      ‖r55_coeff (fun x => g (x:ℂ)) j‖≤640*(208/1000:ℝ)^j.natAbs)
    (hreal : ∀ j : ℤ,j≠0 → (r55_coeff (fun x => g (x:ℂ)) j).im=0) :
    ‖r55_coeff (fun x => g (x:ℂ)) (n:ℤ)‖+
      ‖r55_coeff (fun x => g (x:ℂ)) (-(n:ℤ))‖≤r112_pairA n := by
  have hb (s : Bool) :
      ‖r55_coeff (fun x => g (x:ℂ)) (r79_signed s n)‖≤r112_A s n := by
    have hj : r79_signed s n≠0 := by
      cases s <;> simp [r79_signed,show n≠0 by omega]
    have hnat : (r79_signed s n).natAbs=n := by cases s <;> simp [r79_signed]
    have hd := hdec _ hj
    rw [hnat] at hd
    exact r107_norm_from_real_box _ _ _ _ (hreal _ hj)
      (hbox s n hn h16).1 (hbox s n hn h16).2 hd
  exact add_le_add (by simpa [r79_signed] using hb false)
    (by simpa [r79_signed] using hb true)

/-- The positive and negative modes share one complex mean shift.
The phase bound holds for every integer, including zero. -/
theorem r112_phase_bound (c : ℂ) (j : ℤ) (hc : |c.im|≤5063/100000) :
    ‖Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*c)‖≤
      (1376/1000:ℝ)^j.natAbs := by
  rw [r107_shift_norm]
  have hj : |(j:ℝ)|=(j.natAbs:ℝ) := by
    cases j with
    | ofNat n => simp
    | negSucc n => simp [Int.cast_negSucc]
  have harg : Real.pi*(-2*(j:ℝ)*c.im)≤
      (j.natAbs:ℝ)*(2*Real.pi*(5063/100000)) := by
    calc
      _ ≤ Real.pi*|-2*(j:ℝ)*c.im| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le
      _ = Real.pi*(2*(j.natAbs:ℝ)*|c.im|) := by
        rw [abs_mul,abs_mul,hj,abs_of_nonpos (by norm_num : (-2:ℝ)≤0)]
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hc
          (show 0≤2*Real.pi*(j.natAbs:ℝ) by positivity)
        convert h using 1 <;> ring
  exact (Real.exp_le_exp.mpr harg).trans (by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le r105_shift32 _)

/-- Finite weighted and Taylor budgets, with conservative upward
rounding at 10^12, not an assumption about the analytic coefficients. -/
set_option maxHeartbeats 0 in
theorem r112_scalar_budgets :
    (∑ i∈Finset.range 10,((i+1:ℕ):ℝ)*(r112_wTable.getD i 0:ℝ)/10^12)
      ≤9605/1000 ∧
    (∑ i∈Finset.range 10,(r112_tTable.getD i 0:ℝ)/10^12)
      ≤51/1000000000 ∧
    (∑ i∈Finset.range 6,(r112_wTable.getD (i+10) 0:ℝ)/10^12)+
      1280*(38/100:ℝ)^17/(1-38/100)≤2247863/1000000000 := by
  norm_num [r112_wTable,r112_tTable,Finset.sum_range_succ,List.getD]

/-- Summation of all positive Taylor degrees of the exact R110
convolution, with one common Laurent window. No analytic remainder
or numerical approximation is introduced by this rearrangement. -/
theorem r112_all_degrees (U : ℤ → ℂ) (D : ℕ → ℤ → ℂ)
    (z : ℂ) (hz : z≠0) :
    (∑ j∈r110_window 70,
      (∑ k∈Finset.range 10,r110_degree (r110_window 6)
        (r110_window 10) U (D (k+1)) (k+1) j)*z^j) =
      ∑ k∈Finset.range 10,
        (∑ n∈r110_window 10,D (k+1) n*z^n)*
        (∑ i∈r110_window 6,U i*z^i)^(k+1)/((k+1).factorial:ℂ) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  exact r110_G8_degree U (D (k+1)) (k+1) (by
    have h := Finset.mem_range.mp hk
    omega) z hz

/-- The remaining infinite part is a single ordinary geometric
series once the paired nonzero-mode decay is known. -/
theorem r112_geometric_tail :
    Summable (fun k : ℕ => 1280*(38/100:ℝ)^(k+17)) ∧
    (∑' k : ℕ,1280*(38/100:ℝ)^(k+17)) =
      1280*(38/100:ℝ)^17/(1-38/100) := by
  have he (k : ℕ) : 1280*(38/100:ℝ)^(k+17)=
      (1280*(38/100:ℝ)^17)*(38/100:ℝ)^k := by
    rw [pow_add]
    ring
  simp_rw [he]
  refine ⟨(summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤38/100)
    (by norm_num : (38/100:ℝ)<1)).mul_left _,?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤38/100)
    (by norm_num : (38/100:ℝ)<1)]
  ring

end
end Goldberg

#print axioms Goldberg.r112_tables
#print axioms Goldberg.r112_exp_weight
#print axioms Goldberg.r112_actual_pair
#print axioms Goldberg.r112_phase_bound
#print axioms Goldberg.r112_scalar_budgets
#print axioms Goldberg.r112_all_degrees
#print axioms Goldberg.r112_geometric_tail
