import R65Actual21
import LeanCert.API.Bounds

namespace NoWanderingDomains
namespace DFT65_21
noncomputable section
open scoped BigOperators
open LeanCert.Core LeanCert.API.Bounds
open Goldberg.Numerics21

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lo (s : Bool) (i : ℕ) : ℤ :=
  (if s then [-11355600291,-11054056787,-10157506868,-8689745632,-6689194061,-4207794689,-1310575279,1923721934,5401041882,9010058569,12620884697,16085778396,19243306235,21927165862,23979936923,25270354801,25710778137] else [-25710778138,-25270354802,-23979936924,-21927165863,-19243306236,-16085778397,-12620884698,-9010058570,-5401041883,-1923721935,1310575278,4207794688,6689194060,8689745631,10157506867,11054056786,11355600290]).getD i 0
def mid (s : Bool) (i : ℕ) : ℝ := ((lo s i:ℝ)+1/2)/10000000000
def sample (s : Bool) (i : ℕ) : ℝ :=
  Real.log ‖modularLambdaH (axis ((i:ℝ)/32) (if s then -1/20 else 1/20))‖
def weight (i : ℕ) : ℝ := if i=0 ∨ i=16 then 1 else 2
def cosNum (k : ℕ) : ℤ :=
  [1000000000000000000,980785280403,923879532511,831469612303,707106781187,555570233020,382683432365,195090322016,0,-195090322016,-382683432365,-555570233020,-707106781187,-831469612303,-923879532511,-980785280403,-1000000000000000000,-980785280403,-923879532511,-831469612303,-707106781187,-555570233020,-382683432365,-195090322016,0,195090322016,382683432365,555570233020,707106781187,831469612303,923879532511,980785280403].getD (k%32) 0
def co (k : ℕ) : ℝ := (cosNum k:ℝ)/1000000000000
def centerNum (s : Bool) (n : ℕ) : ℤ :=
  (if s then [402123859656000000000000,-589923684467904759949196,28423076627233354492540,-3111886669770332635728,196149046611244505840,-26391749531062384448,1675967910285152572,-90706095717637156,14026400000000000000000000000,-1247620799314132,59429666398476,-4708656436904,1388755494160,-1022192841288,1426693956412,-1346478801148,-8000000000000] else [-402123859656000000000000,-589923684467904759949196,-28423076627233354492540,-3111886669770332635728,-196149046611244505840,-26391749531062384448,-1675967910285152572,-90706095717637156,-14024000000000000,-1247620799314132,-59429666398476,-4708656436904,-1388755494160,-1022192841288,-1426693956412,-1346478801148,8000000000000]).getD n 0
def centerQ (s : Bool) (n : ℕ) : ℚ := (centerNum s n:ℚ)/640000000000000000000000
def center (s : Bool) (n : ℕ) : ℝ := (centerQ s n:ℝ)
def dft (s : Bool) (n : ℕ) : ℝ :=
  (∑ i∈Finset.range 17,weight i*sample s i*Real.cos (Real.pi*((n*i:ℕ):ℝ)/16))/32

/-- All 34 actual point inequalities supply the midpoint error. -/
theorem sample_error (s : Bool) (i : ℕ) (hi : i<17) :
    |sample s i-mid s i|≤(1/20000000000:ℝ) := by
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
    · have h := actual_0_11
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_12
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_13
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_14
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_15
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_0_16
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
    · have h := actual_1_11
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_12
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_13
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_14
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_15
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · have h := actual_1_16
      norm_num [sample,mid,lo] at h ⊢
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem mid_bound (s : Bool) (i : ℕ) (hi : i<17) : |mid s i|≤7 := by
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

private def eCos (k : ℕ) : Expr := .cos (.mul ePi (c ((k:ℚ)/16)))
private def coQ (k : ℕ) : ℚ := (cosNum k:ℚ)/1000000000000
private theorem cos_sound (k : ℕ)
    (hl : checkLowerBound (eCos k) zeroBox (coQ k-1/1000000000000) prec=true)
    (hu : checkUpperBound (eCos k) zeroBox (coQ k+1/1000000000000) prec=true) :
    |Real.cos (Real.pi*(k:ℝ)/16)-co k|≤(1/1000000000000:ℝ) := by
  have hL := lowerChecked _ _ hl
  have hU := upperChecked _ _ hu
  simp [ev,eCos,c,ePi,MathConst.toReal,coQ] at hL hU
  push_cast at hL hU
  unfold co
  have harg : Real.pi*((k:ℝ)/16)=Real.pi*(k:ℝ)/16 := by ring
  rw [harg] at hL hU
  exact abs_le.mpr ⟨by linarith only [hL],by linarith only [hU]⟩

private theorem cos_small (k : ℕ) (hk : k<32) :
    |Real.cos (Real.pi*(k:ℝ)/16)-co k|≤(1/1000000000000:ℝ) := by
  interval_cases k <;> apply cos_sound <;> decide +kernel

theorem cos_error (k : ℕ) :
    |Real.cos (Real.pi*(k:ℝ)/16)-co k|≤(1/1000000000000:ℝ) := by
  have hd : (k:ℝ)=((k%32:ℕ):ℝ)+32*((k/32:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div k 32).symm
  have he : Real.pi*(k:ℝ)/16=Real.pi*((k%32:ℕ):ℝ)/16+
      ((k/32:ℕ):ℝ)*(2*Real.pi) := by rw [hd]; ring
  rw [he,Real.cos_add_nat_mul_two_pi]
  have hc : co (k%32)=co k := by simp [co,cosNum,Nat.mod_mod]
  rw [← hc]
  exact cos_small _ (Nat.mod_lt _ (by decide))

private theorem center_eq (s : Bool) (n : ℕ) (hn : n<17) :
    center s n=(∑ i∈Finset.range 17,weight i*mid s i*co (n*i))/32 := by
  cases s <;> interval_cases n <;>
    norm_num [center,centerQ,centerNum,weight,mid,lo,co,cosNum,
      Finset.sum_range_succ,List.getD]

/-- Recover the half-grid cosine DFT from verified actual samples.
The only error here is the midpoint error plus the checked cosine
approximation, not a series-tail assumption. -/
theorem dft_error (s : Bool) (n : ℕ) (hn : n<17) :
    |dft s n-center s n|≤(60/1000000000000:ℝ) := by
  have hterm (i : ℕ) (hi : i<17) :
      |sample s i*Real.cos (Real.pi*((n*i:ℕ):ℝ)/16)-mid s i*co (n*i)|≤(57/1000000000000:ℝ) := by
    let x := sample s i
    let m := mid s i
    let z := Real.cos (Real.pi*((n*i:ℕ):ℝ)/16)
    let w := co (n*i)
    have hx : |x-m|≤(1/20000000000:ℝ) := sample_error s i hi
    have hm : |m|≤7 := mid_bound s i hi
    have hz : |z|≤1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    have hw : |z-w|≤(1/1000000000000:ℝ) := cos_error (n*i)
    change |x*z-m*w|≤_
    rw [show x*z-m*w=(x-m)*z+m*(z-w) by ring]
    calc
      _≤|(x-m)*z|+|m*(z-w)| := abs_add_le _ _
      _=|x-m| *|z|+|m| *|z-w| := by rw [abs_mul,abs_mul]
      _≤(1/20000000000:ℝ)*1+7*(1/1000000000000) :=
        add_le_add (mul_le_mul hx hz (abs_nonneg _) (by norm_num))
          (mul_le_mul hm hw (abs_nonneg _) (by norm_num))
      _= _ := by norm_num
  have hw (i : ℕ) : 0 ≤ weight i := by unfold weight; split_ifs <;> norm_num
  have hsum : (∑ i∈Finset.range 17,weight i)=32 := by
    norm_num [Finset.sum_range_succ,weight]
  let d : ℕ → ℝ := fun i =>
    weight i*(sample s i*Real.cos (Real.pi*((n*i:ℕ):ℝ)/16)-mid s i*co (n*i))
  have hs : |∑ i∈Finset.range 17,d i|≤32*(57/1000000000000:ℝ) := by
    calc
      _≤∑ i∈Finset.range 17,|d i| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ i∈Finset.range 17,weight i*(57/1000000000000:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [show d i=weight i*(sample s i*Real.cos (Real.pi*((n*i:ℕ):ℝ)/16)-mid s i*co (n*i)) by rfl,
          abs_mul,abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hterm i (Finset.mem_range.mp hi)) (hw i)
      _= _ := by rw [← Finset.sum_mul,hsum]
  rw [center_eq s n hn,dft,← sub_div,← Finset.sum_sub_distrib]
  have he : (∑ i∈Finset.range 17,
      (weight i*sample s i*Real.cos (Real.pi*((n*i:ℕ):ℝ)/16)-weight i*mid s i*co (n*i))) =
      ∑ i∈Finset.range 17,d i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [d]
    ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<32)]
  linarith only [hs]

def aliasBound : ℝ := 3000*(113/1000:ℝ)^16/(1-(113/1000:ℝ)^32)
def totalError : ℝ := 64/1000000000000
theorem alias_lt : aliasBound+60/1000000000000 < totalError := by norm_num [aliasBound,totalError]

/-- Alias input is still an analytic premise. Once instantiated
by the actual root filter, the numerical sample error is proved. -/
theorem center_error (B : Bool → ℕ → ℝ)
    (hAlias : ∀ s n, n<17 → |B s n-dft s n| ≤ aliasBound)
    (s : Bool) (n : ℕ) (hn : n<17) :
    |B s n-center s n| ≤ totalError := by
  calc
    _≤|B s n-dft s n|+|dft s n-center s n| := abs_sub_le _ _ _
    _ ≤ aliasBound+60/1000000000000 := add_le_add (hAlias s n hn) (dft_error s n hn)
    _ ≤ totalError := alias_lt.le

def qR (n : ℕ) : ℝ := Real.exp (-Real.pi*(n:ℝ)/10)
def lowerQ (s : Bool) (n : ℕ) : ℚ :=
  ((if s then [-66,-878067315234,-66237311273,-3289806259,-189832904,-16434536,-814013,-31071,-3586,-240,-16,-7,-6,-5,-4,-4,-3] else [-66,-878067315234,66237311077,-3289806259,189832820,-16434536,813968,-31071,3560,-240,0,-7,-5,-5,-4,-4,-4]).getD n 0:ℚ)/1000000000000
def upperQ (s : Bool) (n : ℕ) : ℚ :=
  ((if s then [66,-878067314829,-66237311077,-3289806136,-189832820,-16434476,-813968,-31037,-3560,-220,0,6,5,5,4,4,4] else [66,-878067314829,66237311273,-3289806136,189832904,-16434476,814013,-31037,3586,-220,16,6,6,5,4,4,3]).getD n 0:ℚ)/1000000000000
private def eQ (n : ℕ) : Expr := .exp (.mul (.neg ePi) (c ((n:ℚ)/10)))
private def eInv (n : ℕ) (p m : ℚ) : Expr :=
  .div (.mul (c 2) (.sub (.mul (eQ n) (c m)) (.mul (.pow (eQ n) 3) (c p))))
    (.sub (c 1) (.pow (eQ n) 4))
def inverse (n : ℕ) (p m : ℝ) : ℝ := 2*(qR n*m-qR n^3*p)/(1-qR n^4)
private theorem evInv (n : ℕ) (p m : ℚ) :
    ev (eInv n p m)=inverse n (p:ℝ) (m:ℝ) := by
  simp [ev,eInv,eQ,c,ePi,MathConst.toReal,inverse,qR] <;> push_cast <;> ring_nf

private def errQ : ℚ := 64/1000000000000
private theorem inv_sound (s : Bool) (n : ℕ)
    (hl : checkLowerBound (eInv n (centerQ s n+errQ) (centerQ (!s) n-errQ))
      zeroBox (lowerQ s n) prec=true)
    (hu : checkUpperBound (eInv n (centerQ s n-errQ) (centerQ (!s) n+errQ))
      zeroBox (upperQ s n) prec=true) :
    (lowerQ s n:ℝ)≤inverse n (center s n+totalError) (center (!s) n-totalError) ∧
      inverse n (center s n-totalError) (center (!s) n+totalError)≤(upperQ s n:ℝ) := by
  have hL := lowerChecked _ _ hl
  have hU := upperChecked _ _ hu
  rw [evInv] at hL hU
  push_cast at hL hU
  simpa [center,totalError,errQ] using And.intro hL hU

theorem inv_boxes (s : Bool) (n : ℕ) (hn : 0<n) (hn16 : n≤16) :
    (lowerQ s n:ℝ)≤inverse n (center s n+totalError) (center (!s) n-totalError) ∧
      inverse n (center s n-totalError) (center (!s) n+totalError)≤(upperQ s n:ℝ) := by
  cases s <;> interval_cases n <;> apply inv_sound <;> decide +kernel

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


theorem recover (B A : Bool → ℕ → ℝ)
    (hAlias : ∀ s n, n<17 → |B s n-dft s n|≤aliasBound)
    (hInv : ∀ s n, 0<n → n≤16 → A s n=inverse n (B s n) (B (!s) n))
    (hZero : A false 0=(B false 0+B true 0)/2) :
    ((lowerQ false 0:ℝ)≤A false 0 ∧ A false 0≤(upperQ false 0:ℝ)) ∧
      ∀ s n, 0<n → n≤16 → (lowerQ s n:ℝ)≤A s n ∧ A s n≤(upperQ s n:ℝ) := by
  constructor
  · obtain ⟨hpL,hpU⟩ := abs_le.mp (center_error B hAlias false 0 (by decide))
    obtain ⟨hmL,hmU⟩ := abs_le.mp (center_error B hAlias true 0 (by decide))
    rw [hZero]
    norm_num [center,centerQ,centerNum,totalError,lowerQ,upperQ,List.getD] at hpL hpU hmL hmU ⊢
    exact ⟨by linarith only [hpL,hmL],by linarith only [hpU,hmU]⟩
  · intro s n hn hn16
    obtain ⟨hpL,hpU⟩ := abs_le.mp (center_error B hAlias s n (by omega))
    obtain ⟨hmL,hmU⟩ := abs_le.mp (center_error B hAlias (!s) n (by omega))
    obtain ⟨hl,hu⟩ := inv_boxes s n hn hn16
    rw [hInv s n hn hn16]
    exact ⟨hl.trans (inverse_mono n hn _ _ _ _ (by linarith only [hpU]) (by linarith only [hmL])),
      (inverse_mono n hn _ _ _ _ (by linarith only [hpL]) (by linarith only [hmU])).trans hu⟩

end
end DFT65_21
end NoWanderingDomains

#print axioms NoWanderingDomains.DFT65_21.sample_error
#print axioms NoWanderingDomains.DFT65_21.cos_error
#print axioms NoWanderingDomains.DFT65_21.dft_error
#print axioms NoWanderingDomains.DFT65_21.alias_lt
#print axioms NoWanderingDomains.DFT65_21.center_error
#print axioms NoWanderingDomains.DFT65_21.inv_boxes
#print axioms NoWanderingDomains.DFT65_21.inverse_mono
#print axioms NoWanderingDomains.DFT65_21.recover
