import R112TargetBudgets

namespace Goldberg
open Complex Metric Set NoWanderingDomains
open scoped BigOperators
noncomputable section

/-- Pair the positive and negative integer indices of a finite
symmetric window, retaining the zero mode exactly once. -/
theorem r113_pair_window {E : Type*} [AddCommMonoid E]
    (f : ℤ → E) (N : ℕ) :
    (∑ j∈r110_window N,f j)=f 0+
      ∑ i∈Finset.range N,(f ((i+1:ℕ):ℤ)+f (-((i+1:ℕ):ℤ))) := by
  let I := (Finset.range (N+1)).image (fun i : ℕ => (i:ℤ))
  let J := (Finset.range N).image (fun i : ℕ => -((i+1:ℕ):ℤ))
  have hd : Disjoint I J := by
    refine Finset.disjoint_left.mpr ?_
    intro j hi hj
    obtain ⟨i,hi',he⟩ := Finset.mem_image.mp hi
    obtain ⟨k,hk',hf⟩ := Finset.mem_image.mp hj
    omega
  have hc : I∪J=r110_window N := by
    ext j
    simp only [I,J,Finset.mem_union,Finset.mem_image,Finset.mem_range,
      r110_window,Finset.mem_Icc]
    constructor
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩) <;> omega
    · intro hj
      by_cases h : 0≤j
      · exact Or.inl ⟨j.toNat,by omega,by omega⟩
      · exact Or.inr ⟨(-j-1).toNat,by omega,by omega⟩
  rw [← hc,Finset.sum_union hd]
  have hi : (∑ j∈I,f j)=∑ i∈Finset.range (N+1),f (i:ℤ) := by
    unfold I
    rw [Finset.sum_image]
    intro a ha b hb he
    exact_mod_cast he
  have hj : (∑ j∈J,f j)=∑ i∈Finset.range N,f (-((i+1:ℕ):ℤ)) := by
    unfold J
    rw [Finset.sum_image]
    intro a ha b hb he
    omega
  rw [hi,hj,Finset.sum_range_succ',Finset.sum_add_distrib]
  simp only [Nat.cast_zero]
  ac_rfl

def r113_B (g : ℂ → ℂ) (c : ℂ) (x : ℝ) (j : ℤ) : ℂ :=
  r55_coeff (fun t => g (t:ℂ)) j*
    (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*c)*
     Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*(x:ℂ)))

def r113_W (B : ℤ → ℂ) (j : ℤ) : ℝ :=
  ‖B j‖*Real.exp ((j.natAbs:ℝ)*(26/100))

def r113_T (B : ℤ → ℂ) (j : ℤ) : ℝ :=
  ‖B j‖*(2*((j.natAbs:ℝ)*(26/100))^11/(Nat.factorial 11:ℝ))

theorem r113_B_norm (g : ℂ → ℂ) (c : ℂ) (x : ℝ) (j : ℤ)
    (hc : |c.im|≤5063/100000) :
    ‖r113_B g c x j‖≤
      ‖r55_coeff (fun t => g (t:ℂ)) j‖*(1376/1000:ℝ)^j.natAbs := by
  unfold r113_B
  rw [norm_mul,norm_mul,r107_shift_norm j (x:ℂ)]
  simp only [Complex.ofReal_im,mul_zero,Real.exp_zero,mul_one]
  exact mul_le_mul_of_nonneg_left (r112_phase_bound c j hc) (norm_nonneg _)

/-- The actual weighted nonzero mode has the all-mode geometric
envelope. No finite DFT bounds are needed beyond index 16. -/
theorem r113_geometric_mode (g : ℂ → ℂ) (c : ℂ) (x : ℝ) (j : ℤ)
    (hc : |c.im|≤5063/100000) (hj : j≠0)
    (hdec : ∀ j : ℤ,j≠0 →
      ‖r55_coeff (fun t => g (t:ℂ)) j‖≤640*(208/1000:ℝ)^j.natAbs) :
    r113_W (r113_B g c x) j≤640*(38/100:ℝ)^j.natAbs := by
  unfold r113_W
  have h := (r113_B_norm g c x j hc).trans
    (mul_le_mul_of_nonneg_right (hdec j hj) (by positivity : 0≤(1376/1000:ℝ)^j.natAbs))
  have he : Real.exp ((j.natAbs:ℝ)*(26/100))=
      (Real.exp (26/100))^j.natAbs := Real.exp_nat_mul _ _
  rw [he]
  calc
    _ ≤ (640*(208/1000:ℝ)^j.natAbs*(1376/1000:ℝ)^j.natAbs)*
        (Real.exp (26/100))^j.natAbs :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = 640*((208/1000:ℝ)*(1376/1000)*Real.exp (26/100))^j.natAbs := by
      simp only [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) r105_decay32 _) (by norm_num)

/-- A finite signed pair of the actual shifted coefficients
satisfies both the weighted and Taylor error table entries. -/
theorem r113_pair_bounds (g : ℂ → ℂ) (c : ℂ) (x : ℝ) (n : ℕ)
    (hn : 0<n) (h16 : n≤16) (hc : |c.im|≤5063/100000)
    (hbox : ∀ s n,0<n → n≤16 →
      (DFT65_32.lowerQ s n:ℝ)≤r79_A g s n ∧
      r79_A g s n≤(DFT65_32.upperQ s n:ℝ))
    (hdec : ∀ j : ℤ,j≠0 → ‖r55_coeff (fun t => g (t:ℂ)) j‖≤640*(208/1000:ℝ)^j.natAbs)
    (hreal : ∀ j : ℤ,j≠0 → (r55_coeff (fun t => g (t:ℂ)) j).im=0) :
    r113_W (r113_B g c x) (n:ℤ)+r113_W (r113_B g c x) (-(n:ℤ))≤
      (r112_wTable.getD (n-1) 0:ℝ)/10^12 ∧
    r113_T (r113_B g c x) (n:ℤ)+r113_T (r113_B g c x) (-(n:ℤ))≤
      (r112_tTable.getD (n-1) 0:ℝ)/10^12 := by
  let B := r113_B g c x
  have hp := r113_B_norm g c x (n:ℤ) hc
  have hm := r113_B_norm g c x (-(n:ℤ)) hc
  simp only [Int.natAbs_neg,Int.natAbs_natCast] at hp hm
  have hB : ‖B (n:ℤ)‖+‖B (-(n:ℤ))‖≤r112_pairA n*(1376/1000:ℝ)^n := by
    refine (add_le_add hp hm).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (r112_actual_pair g n hn h16 hbox hdec hreal)
      (by positivity)
  have ht := r112_tables n hn h16
  have hw : r113_W B (n:ℤ)+r113_W B (-(n:ℤ))≤r112_W n := by
    simp only [r113_W,Int.natAbs_neg,Int.natAbs_natCast,← add_mul]
    unfold r112_W
    exact mul_le_mul hB (r112_exp_weight n h16) (by positivity)
      ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hB)
  have hT : r113_T B (n:ℤ)+r113_T B (-(n:ℤ))≤r112_T n := by
    simp only [r113_T,Int.natAbs_neg,Int.natAbs_natCast,← add_mul]
    have h := mul_le_mul_of_nonneg_right hB
      (show 0≤2*((n:ℝ)*(26/100))^11/(Nat.factorial 11:ℝ) by positivity)
    exact h.trans_eq (by unfold r112_T; ring)
  exact ⟨hw.trans ((le_div_iff₀ (by norm_num : (0:ℝ)<10^12)).2 ht.1),
    hT.trans ((le_div_iff₀ (by norm_num : (0:ℝ)<10^12)).2 ht.2)⟩

/-- The finite weighted sum and Taylor error of the actual B
satisfy R105. In both sums the zero mode contributes exactly zero. -/
theorem r113_finite_budgets (B : ℤ → ℂ)
    (hp : ∀ n : ℕ,0<n → n≤10 →
      r113_W B (n:ℤ)+r113_W B (-(n:ℤ))≤(r112_wTable.getD (n-1) 0:ℝ)/10^12 ∧
      r113_T B (n:ℤ)+r113_T B (-(n:ℤ))≤(r112_tTable.getD (n-1) 0:ℝ)/10^12) :
    (∑ j∈r110_window 10,(j.natAbs:ℝ)*r113_W B j)≤9605/1000 ∧
    (∑ j∈r110_window 10,r113_T B j)≤51/1000000000 := by
  rw [r113_pair_window (fun j => (j.natAbs:ℝ)*r113_W B j) 10,
    r113_pair_window (r113_T B) 10]
  simp only [Int.natAbs_zero,Nat.cast_zero,zero_mul,zero_add,
    Int.natAbs_neg,Int.natAbs_natCast,← mul_add]
  constructor
  · refine (Finset.sum_le_sum (fun i hi => ?_)).trans r112_scalar_budgets.1
    have h := Finset.mem_range.mp hi
    have hh := (hp (i+1) (by omega) (by omega)).1
    rw [Nat.add_sub_cancel] at hh
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hh
      (show 0≤((i+1:ℕ):ℝ) by positivity)
  · have hzero : r113_T B 0=0 := by norm_num [r113_T]
    rw [hzero,zero_add]
    refine (Finset.sum_le_sum (fun i hi => ?_)).trans r112_scalar_budgets.2.1
    have h := Finset.mem_range.mp hi
    simpa only [Nat.add_sub_cancel] using (hp (i+1) (by omega) (by omega)).2

/-- Actual complement of the retained integer window, with all
indices >16 bounded by the geometric remainder. The finite tail
11..16 is the same table as in R112. -/
theorem r113_tail_budget (W : ℤ → ℝ)
    (h0 : ∀ j,0≤W j)
    (hg : ∀ j : ℤ,j≠0 → W j≤640*(38/100:ℝ)^j.natAbs)
    (hp : ∀ n : ℕ,11≤n → n≤16 →
      W (n:ℤ)+W (-(n:ℤ))≤(r112_wTable.getD (n-1) 0:ℝ)/10^12) :
    Summable (fun j : {j // j∉r110_window 10} => W j) ∧
      (∑' j : {j // j∉r110_window 10},W j)≤2247863/1000000000 := by
  classical
  have hs : Summable W := by
    have hh := r63_geometric_coeff (fun j => (W j:ℂ)) 640 (38/100)
      (by norm_num) (by norm_num) (by norm_num)
      (fun j hj => by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h0 j)] using hg j hj)
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h0 _)] using hh
  let T := r110_window 10
  let f : ℤ → ℝ := fun j => if j∈T then 0 else W j
  have hfs : Summable f := hs.of_nonneg_of_le
    (fun j => by dsimp [f]; split_ifs <;> positivity)
    (fun j => by dsimp [f]; split_ifs <;> simp [h0 j])
  have hf0 : f 0=0 := by norm_num [f,T,r110_window]
  have hfinite : ∑ j∈T,f j=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [f,hj]
  have hcomp := (T.hasSum_iff_compl).1 hfs.hasSum
  rw [hfinite,sub_zero] at hcomp
  have hsame : (fun j : {j // j∉T} => f j) = fun j => W j := by
    funext j
    simp [f,j.property]
  rw [hsame] at hcomp
  refine ⟨hcomp.summable,?_⟩
  rw [hcomp.tsum_eq,r96_pair_tsum f hfs hf0]
  let P : ℕ → ℝ := fun k => f ((k+1:ℕ):ℤ)+f (-((k+1:ℕ):ℤ))
  have hP : Summable P :=
    ((summable_nat_add_iff 1).2 (summable_int_iff_summable_nat_and_neg.mp hfs).1).add
      ((summable_nat_add_iff 1).2 (summable_int_iff_summable_nat_and_neg.mp hfs).2)
  change (∑' k : ℕ,P k)≤_
  rw [← hP.sum_add_tsum_nat_add 16,show (16:ℕ)=10+6 by decide,Finset.sum_range_add]
  have hz : (∑ i∈Finset.range 10,P i)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h := Finset.mem_range.mp hi
    have hpos : ((i+1:ℕ):ℤ)∈T := by
      dsimp [T,r110_window]; apply Finset.mem_Icc.mpr; constructor <;> omega
    have hneg : (-((i+1:ℕ):ℤ))∈T := by
      dsimp [T,r110_window]; apply Finset.mem_Icc.mpr; constructor <;> omega
    simp [P,f,hpos,hneg]
  rw [hz,zero_add]
  have h6 : (∑ i∈Finset.range 6,P (10+i))≤
      ∑ i∈Finset.range 6,(r112_wTable.getD (i+10) 0:ℝ)/10^12 := by
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    have hpos : ((10+i+1:ℕ):ℤ)∉T := by
      dsimp [T,r110_window]; simp; omega
    have hneg : (-((10+i+1:ℕ):ℤ))∉T := by
      dsimp [T,r110_window]; simp; omega
    simpa [P,f,hpos,hneg,Nat.add_comm 10 i] using hp (10+i+1) (by omega) (by omega)
  have htail : (∑' k : ℕ,P (k+16))≤1280*(38/100:ℝ)^17/(1-38/100) := by
    rw [← r112_geometric_tail.2]
    apply ((summable_nat_add_iff 16).2 hP).tsum_le_tsum _ r112_geometric_tail.1
    intro k
    have hpos : ((k+16+1:ℕ):ℤ)∉T := by
      dsimp [T,r110_window]; simp; omega
    have hneg : (-((k+16+1:ℕ):ℤ))∉T := by
      dsimp [T,r110_window]; simp; omega
    have h := add_le_add (hg ((k+16+1:ℕ):ℤ) (by omega))
      (hg (-((k+16+1:ℕ):ℤ)) (by omega))
    simp only [Int.natAbs_neg,Int.natAbs_natCast] at h
    change P (k+16)≤_
    simp only [P,f,if_neg hpos,if_neg hneg]
    rw [show k+16+1=k+17 by omega] at h
    linarith only [h]
  exact (add_le_add h6 htail).trans r112_scalar_budgets.2.2

/-- R105 applied to the SAME actual Fourier coefficients and source
point. No weighted mass, tail, or Taylor budget remains a hypothesis.
The strip map and its actual normalized source bounds are inputs. -/
theorem r113_actual_approximation (g F u : ℂ → ℂ) (c C : ℂ) (x : ℝ)
    (hh : 0<r64_H31)
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip r64_H31))
    (hp : ∀ z∈goldberg_horizStrip r64_H31,g (z+1)=g z)
    (hF : F (x:ℂ)∈goldberg_horizStrip r64_H31)
    (hu : u (x:ℂ)=2*(Real.pi:ℂ)*Complex.I*(F (x:ℂ)-(x:ℂ)-c))
    (hc : |c.im|≤5063/100000)
    (hU : ‖u (x:ℂ)‖≤26/100) (hV : ‖r111_v u x‖≤26/100)
    (hUV : ‖u (x:ℂ)-r111_v u x‖≤4014/1000000000)
    (hbox : ∀ s n,0<n → n≤16 →
      (DFT65_32.lowerQ s n:ℝ)≤r79_A g s n ∧
      r79_A g s n≤(DFT65_32.upperQ s n:ℝ))
    (hdec : ∀ j : ℤ,j≠0 → ‖r55_coeff (fun t => g (t:ℂ)) j‖≤640*(208/1000:ℝ)^j.natAbs)
    (hreal : ∀ j : ℤ,j≠0 → (r55_coeff (fun t => g (t:ℂ)) j).im=0) :
    ‖(C+3*u (x:ℂ)+g (F (x:ℂ)))-
      (C+3*r111_v u x+∑ j∈r110_window 10,r113_B g c x j*
        r105_taylor10 ((j:ℂ)*r111_v u x))‖≤2338/1000000 := by
  let B := r113_B g c x
  have hpair := fun n hn h16 => r113_pair_bounds g c x n hn h16 hc hbox hdec hreal
  have hfin := r113_finite_budgets B (fun n hn h10 => hpair n hn (by omega))
  have ht := r113_tail_budget (r113_W B) (fun j => by unfold r113_W; positivity)
    (fun j hj => r113_geometric_mode g c x j hc hj hdec)
    (fun n hn h16 => (hpair n (by omega) h16).1)
  have hseries := r105_actual_composed_series hh g F u c x 640 (208/1000)
    (5063/100000) (26/100) (1376/1000) (38/100) hd hp
    (by norm_num) (by norm_num) hdec hF hu hc hU r105_shift32 r105_decay32 (by norm_num)
  have hseries' : HasSum (fun j : ℤ => B j*Complex.exp ((j:ℂ)*u (x:ℂ))) (g (F (x:ℂ))) := by
    simpa only [B,r113_B,mul_assoc] using hseries
  exact r105_G8_approximation (r110_window 10) B (r113_W B) C
    (g (F (x:ℂ))) (u (x:ℂ)) (r111_v u x)
    (fun n hn => by
      have hh := Finset.mem_Icc.mp (show n∈Finset.Icc (-10:ℤ) 10 from hn)
      omega) hU hV hUV hseries' (fun _ => le_rfl) ht.1 ht.2 hfin.1 hfin.2

end
end Goldberg

#print axioms Goldberg.r113_pair_window
#print axioms Goldberg.r113_B_norm
#print axioms Goldberg.r113_geometric_mode
#print axioms Goldberg.r113_pair_bounds
#print axioms Goldberg.r113_finite_budgets
#print axioms Goldberg.r113_tail_budget
#print axioms Goldberg.r113_actual_approximation
