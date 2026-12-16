import ActualSample31
import LeanCert.API.Bounds

namespace NoWanderingDomains
namespace DFT31
noncomputable section
open scoped BigOperators
open LeanCert.Core LeanCert.API.Bounds

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lo (s : Bool) (i : ℕ) : ℤ :=
  (if s then [-33159,-32023,-28709,-23508,-16853,-9215,-1050,7085,14332,19492,21382] else [-69247,-66053,-57469,-45798,-33360,-21756,-11839,-3975,1712,5165,6326]).getD i 0
def mid (s : Bool) (i : ℕ) : ℝ := ((lo s i:ℝ)+1/2)/10000
def sample (s : Bool) (i : ℕ) : ℝ :=
  Real.log ‖modularLambdaH (axis31 ((i:ℝ)/20) (if s then -1/20 else 1/20))‖
def weight (i : ℕ) : ℝ := if i=0 ∨ i=10 then 1 else 2
def cosNum (k : ℕ) : ℤ :=
  [1000000,951057,809017,587785,309017,0,-309017,-587785,-809017,-951057,
    -1000000,-951057,-809017,-587785,-309017,0,309017,587785,809017,951057].getD (k%20) 0
def co (k : ℕ) : ℝ := (cosNum k:ℝ)/1000000
def centerNum (s : Bool) (n : ℕ) : ℤ :=
  (if s then [-305330000000,-535802416832,33219152424,-9477044504,1638400888,-130000000,
    44847576,-4584712,1599112] else [-1059314000000,-738522397660,-96985301764,-16690101140,
    -2494489876,-506000000,-60698236,-11579388,-3510124]).getD n 0
def centerQ (s : Bool) (n : ℕ) : ℚ := (centerNum s n:ℚ)/400000000000
def center (s : Bool) (n : ℕ) : ℝ := (centerQ s n:ℝ)
def dft (s : Bool) (n : ℕ) : ℝ :=
  (∑ i∈Finset.range 11,weight i*sample s i*Real.cos (Real.pi*((n*i:ℕ):ℝ)/10))/20

/-- Each actual sample interval was proved in the successful
R55 numeric run. No numerical premise is added here. -/
theorem sample_error (s : Bool) (i : ℕ) (hi : i<11) :
    |sample s i-mid s i|≤(1/20000:ℝ) := by
  cases s
  · interval_cases i
    · have h := actual_0_0
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_1
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_2
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_3
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_4
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_5
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_6
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_7
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_8
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_9
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_10
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
  · interval_cases i
    · have h := actual_1_0
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_1
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_2
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_3
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_4
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_5
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_6
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_7
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_8
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_9
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_10
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem mid_bound (s : Bool) (i : ℕ) (hi : i<11) : |mid s i|≤7 := by
  cases s <;> interval_cases i <;> norm_num [mid,lo,List.getD]

private def c (q : ℚ) : Expr := .const q
private def ePi : Expr := .namedConst .pi
private def prec : LeanCert.PrecisionOptions := {dyadicExponent := -100,taylorDepth := 40}
private def zeroBox : IntervalRat := ⟨0,0,by norm_num⟩
private theorem zero_mem : (0:ℝ)∈zeroBox := by norm_num [zeroBox,IntervalRat.mem_def]
private def ev (e : Expr) : ℝ := e.eval (fun _ => 0)
private theorem lowerChecked (e : Expr) (q : ℚ)
    (h : checkLowerBound e zeroBox q prec=true) : (q:ℝ) ≤ ev e :=
  verifyLowerBound h 0 zero_mem
private theorem upperChecked (e : Expr) (q : ℚ)
    (h : checkUpperBound e zeroBox q prec=true) : ev e≤(q:ℝ) :=
  verifyUpperBound h 0 zero_mem

private def eCos (k : ℕ) : Expr := .cos (.mul ePi (c ((k:ℚ)/10)))
private def coQ (k : ℕ) : ℚ := (cosNum k:ℚ)/1000000
private theorem cos_sound (k : ℕ)
    (hl : checkLowerBound (eCos k) zeroBox (coQ k-1/1000000) prec=true)
    (hu : checkUpperBound (eCos k) zeroBox (coQ k+1/1000000) prec=true) :
    |Real.cos (Real.pi*(k:ℝ)/10)-co k|≤(1/1000000:ℝ) := by
  have hL := lowerChecked _ _ hl
  have hU := upperChecked _ _ hu
  simp [ev,eCos,c,ePi,MathConst.toReal,coQ] at hL hU
  push_cast at hL hU
  unfold co
  have harg : Real.pi*((k:ℝ)/10)=Real.pi*(k:ℝ)/10 := by ring
  rw [harg] at hL hU
  exact abs_le.mpr ⟨by linarith only [hL],by linarith only [hU]⟩

private theorem cos_small (k : ℕ) (hk : k<20) :
    |Real.cos (Real.pi*(k:ℝ)/10)-co k|≤(1/1000000:ℝ) := by
  interval_cases k <;> apply cos_sound <;> decide +kernel

theorem cos_error (k : ℕ) :
    |Real.cos (Real.pi*(k:ℝ)/10)-co k|≤(1/1000000:ℝ) := by
  have hd : (k:ℝ)=((k%20:ℕ):ℝ)+20*((k/20:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div k 20).symm
  have he : Real.pi*(k:ℝ)/10=Real.pi*((k%20:ℕ):ℝ)/10+
      ((k/20:ℕ):ℝ)*(2*Real.pi) := by rw [hd]; ring
  rw [he,Real.cos_add_nat_mul_two_pi]
  have hc : co (k%20)=co k := by simp [co,cosNum,Nat.mod_mod]
  rw [← hc]
  exact cos_small _ (Nat.mod_lt _ (by decide))

private theorem center_eq (s : Bool) (n : ℕ) (hn : n<9) :
    center s n=(∑ i∈Finset.range 11,weight i*mid s i*co (n*i))/20 := by
  cases s <;> interval_cases n <;>
    norm_num [center,centerQ,centerNum,weight,mid,lo,co,cosNum,
      Finset.sum_range_succ,List.getD]

/-- Recover the half-grid cosine DFT from verified actual samples.
The only error here is the midpoint error plus the checked cosine
approximation, not a series-tail assumption. -/
theorem dft_error (s : Bool) (n : ℕ) (hn : n<9) :
    |dft s n-center s n|≤(60/1000000:ℝ) := by
  have hterm (i : ℕ) (hi : i<11) :
      |sample s i*Real.cos (Real.pi*((n*i:ℕ):ℝ)/10)-mid s i*co (n*i)|≤(57/1000000:ℝ) := by
    let x := sample s i
    let m := mid s i
    let z := Real.cos (Real.pi*((n*i:ℕ):ℝ)/10)
    let w := co (n*i)
    have hx : |x-m|≤(1/20000:ℝ) := sample_error s i hi
    have hm : |m|≤7 := mid_bound s i hi
    have hz : |z|≤1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    have hw : |z-w|≤(1/1000000:ℝ) := cos_error (n*i)
    change |x*z-m*w|≤_
    rw [show x*z-m*w=(x-m)*z+m*(z-w) by ring]
    calc
      _≤|(x-m)*z|+|m*(z-w)| := abs_add_le _ _
      _=|x-m| *|z|+|m| *|z-w| := by rw [abs_mul,abs_mul]
      _≤(1/20000:ℝ)*1+7*(1/1000000) :=
        add_le_add (mul_le_mul hx hz (abs_nonneg _) (by norm_num))
          (mul_le_mul hm hw (abs_nonneg _) (by norm_num))
      _= _ := by norm_num
  have hw (i : ℕ) : 0 ≤ weight i := by unfold weight; split_ifs <;> norm_num
  have hsum : (∑ i∈Finset.range 11,weight i)=20 := by
    norm_num [Finset.sum_range_succ,weight]
  let d : ℕ → ℝ := fun i =>
    weight i*(sample s i*Real.cos (Real.pi*((n*i:ℕ):ℝ)/10)-mid s i*co (n*i))
  have hs : |∑ i∈Finset.range 11,d i|≤20*(57/1000000:ℝ) := by
    calc
      _≤∑ i∈Finset.range 11,|d i| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ i∈Finset.range 11,weight i*(57/1000000:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [show d i=weight i*(sample s i*Real.cos (Real.pi*((n*i:ℕ):ℝ)/10)-mid s i*co (n*i)) by rfl,
          abs_mul,abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hterm i (Finset.mem_range.mp hi)) (hw i)
      _= _ := by rw [← Finset.sum_mul,hsum]
  rw [center_eq s n hn,dft,← sub_div,← Finset.sum_sub_distrib]
  have he : (∑ i∈Finset.range 11,
      (weight i*sample s i*Real.cos (Real.pi*((n*i:ℕ):ℝ)/10)-weight i*mid s i*co (n*i))) =
      ∑ i∈Finset.range 11,d i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [d]
    ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<20)]
  linarith only [hs]

def aliasBound : ℝ := 1280*(29/100:ℝ)^12/(1-(29/100:ℝ)^20)
def totalError : ℝ := 513/1000000
theorem alias_lt : aliasBound < (453/1000000:ℝ) := by norm_num [aliasBound]

/-- Alias input is still an analytic premise. Once instantiated
by the actual root filter, the numerical sample error is proved. -/
theorem center_error (B : Bool → ℕ → ℝ)
    (hAlias : ∀ s n, n<9 → |B s n-dft s n| ≤ aliasBound)
    (s : Bool) (n : ℕ) (hn : n<9) :
    |B s n-center s n| ≤ totalError := by
  calc
    _≤|B s n-dft s n|+|dft s n-center s n| := abs_sub_le _ _ _
    _ ≤ aliasBound+60/1000000 := add_le_add (hAlias s n hn) (dft_error s n hn)
    _ ≤ totalError := by unfold totalError; linarith only [alias_lt]

def qR (n : ℕ) : ℝ := Real.exp (-Real.pi*(n:ℝ)/10)
def capQ (s : Bool) (n : ℕ) : ℚ :=
  ((if s then [0,2313,310,31,5,1,1,1,1] else [0,726,178,15,3,1,1,1,1]).getD n (0:ℕ):ℚ)/1000
private def eQ (n : ℕ) : Expr := .exp (.mul (.neg ePi) (c ((n:ℚ)/10)))
private def eInv (n : ℕ) (p m : ℚ) : Expr :=
  .div (.mul (c 2) (.sub (.mul (eQ n) (c m)) (.mul (.pow (eQ n) 3) (c p))))
    (.sub (c 1) (.pow (eQ n) 4))
def inverse (n : ℕ) (p m : ℝ) : ℝ := 2*(qR n*m-qR n^3*p)/(1-qR n^4)
private theorem evInv (n : ℕ) (p m : ℚ) :
    ev (eInv n p m)=inverse n (p:ℝ) (m:ℝ) := by
  simp [ev,eInv,eQ,c,ePi,MathConst.toReal,inverse,qR] <;> push_cast <;> ring_nf

private def errQ : ℚ := 513/1000000
private theorem inv_sound (s : Bool) (n : ℕ)
    (hl : checkLowerBound (eInv n (centerQ s n+errQ) (centerQ (!s) n-errQ))
      zeroBox (-capQ s n) prec=true)
    (hu : checkUpperBound (eInv n (centerQ s n-errQ) (centerQ (!s) n+errQ))
      zeroBox (capQ s n) prec=true) :
    -(capQ s n:ℝ)≤ inverse n (center s n+totalError) (center (!s) n-totalError) ∧
      inverse n (center s n-totalError) (center (!s) n+totalError)≤(capQ s n:ℝ) := by
  have hL := lowerChecked _ _ hl
  have hU := upperChecked _ _ hu
  rw [evInv] at hL hU
  push_cast at hL hU
  simpa [center,totalError,errQ] using And.intro hL hU

theorem inv_boxes (s : Bool) (n : ℕ) (hn : 0 < n) (hn8 : n≤8) :
    -(capQ s n:ℝ)≤ inverse n (center s n+totalError) (center (!s) n-totalError) ∧
      inverse n (center s n-totalError) (center (!s) n+totalError)≤(capQ s n:ℝ) := by
  cases s <;> interval_cases n <;> apply inv_sound <;> decide +kernel

/-- Inverse two-height map is decreasing in p, increasing in m.
All numerical boxes are checked on the actual endpoint expressions. -/
theorem inverse_mono (n : ℕ) (hn : 0 < n) (p p' m m' : ℝ)
    (hp : p' ≤ p) (hm : m ≤ m') : inverse n p m≤ inverse n p' m' := by
  have hq : 0 < qR n := Real.exp_pos _
  have hnR : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hq1 : qR n<1 := by
    unfold qR
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hnR) (by norm_num)
  have hden : 0<1-qR n^4 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hq1 hq.le (n := 4) (by decide))
  unfold inverse
  apply div_le_div_of_nonneg_right _ hden.le
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left hm hq.le)
      (mul_le_mul_of_nonneg_left hp (pow_nonneg hq.le _))) (by norm_num)

/-- The verified actual 22 samples imply the original R51 coefficient
boxes, conditional ONLY on the actual aliasBound bound and the real
two-height inversion identities. -/
theorem recover (B : Bool → ℕ → ℝ) (A : Bool → ℕ → ℝ)
    (hAlias : ∀ s n, n<9 → |B s n-dft s n| ≤ aliasBound)
    (hInv : ∀ s n, 0 < n → n≤8 → A s n=inverse n (B s n) (B (!s) n))
    (hZero : A false 0=(B false 0+B true 0)/2) :
    A false 0≤-(17/10:ℝ) ∧
      ∀ s n, 0 < n → n≤8 → |A s n|≤(capQ s n:ℝ) := by
  have hp0 := (abs_le.mp (center_error B hAlias false 0 (by decide))).2
  have hm0 := (abs_le.mp (center_error B hAlias true 0 (by decide))).2
  constructor
  · rw [hZero]
    norm_num [center,centerQ,centerNum,totalError,List.getD] at hp0 hm0
    linarith only [hp0,hm0]
  · intro s n hn hn8
    obtain ⟨hpL,hpU⟩ := abs_le.mp (center_error B hAlias s n (by omega))
    obtain ⟨hmL,hmU⟩ := abs_le.mp (center_error B hAlias (!s) n (by omega))
    obtain ⟨hl,hu⟩ := inv_boxes s n hn hn8
    rw [hInv s n hn hn8]
    apply abs_le.mpr
    exact ⟨hl.trans (inverse_mono n hn _ _ _ _ (by linarith only [hpU]) (by linarith only [hmL])),
      (inverse_mono n hn _ _ _ _ (by linarith only [hpL]) (by linarith only [hmU])).trans hu⟩

end
end DFT31
end NoWanderingDomains

#print axioms NoWanderingDomains.DFT31.sample_error
#print axioms NoWanderingDomains.DFT31.cos_error
#print axioms NoWanderingDomains.DFT31.dft_error
#print axioms NoWanderingDomains.DFT31.alias_lt
#print axioms NoWanderingDomains.DFT31.center_error
#print axioms NoWanderingDomains.DFT31.inv_boxes
#print axioms NoWanderingDomains.DFT31.inverse_mono
#print axioms NoWanderingDomains.DFT31.recover
