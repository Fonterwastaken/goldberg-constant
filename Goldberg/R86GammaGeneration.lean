import Goldberg.R77WordConjugacy

namespace Goldberg.WordCertificate
open Letter

/-- Entrywise congruence is written with witnesses to keep every
row operation exact, including negative entries. -/
def GammaTwo (X : Mat) : Prop :=
  det X=1 ∧ ∃ a b c d : ℤ,
    X.a=2*a+1 ∧ X.b=2*b ∧ X.c=2*c ∧ X.d=2*d+1

def upperStep (k : ℤ) : Mat := ⟨1,2*k,0,1⟩
def lowerStep (k : ℤ) : Mat := ⟨1,0,2*k,1⟩

theorem r86_balanced_remainder (x y : ℤ) (hy : y≠0) :
    ∃ k : ℤ, (x+2*k*y).natAbs≤y.natAbs := by
  let d : ℤ := |y|
  have hd : 0<d := abs_pos.mpr hy
  let m := (x+d)/(2*d)
  let e := (x+d)%(2*d)
  have he0 : 0≤e := Int.emod_nonneg _ (by omega)
  have he1 : e<2*d := Int.emod_lt_of_pos _ (by omega)
  have hdiv : e+2*d*m=x+d := by
    dsimp [e,m]
    first | exact Int.emod_add_mul_ediv _ _ | exact Int.emod_add_ediv _ _
  have hbound : -d≤e-d ∧ e-d≤d := by omega
  by_cases hp : 0≤y
  · have hdy : d=y := abs_of_nonneg hp
    refine ⟨-m,?_⟩
    have hEq : x+2*(-m)*y=e-d := by rw [← hdy]; linear_combination -hdiv
    rw [hEq]
    have h1 : |e-d|≤|y| := abs_le.mpr hbound
    have hh : ((e-d).natAbs:ℤ) ≤ (y.natAbs:ℤ) := by
      simpa only [Int.natCast_natAbs] using h1
    exact_mod_cast hh
  · have hn : y≤0 := by omega
    have hdy : d= -y := abs_of_nonpos hn
    refine ⟨m,?_⟩
    have hEq : x+2*m*y=e-d := by rw [show y= -d by omega]; linear_combination -hdiv
    rw [hEq]
    have h1 : |e-d|≤|y| := abs_le.mpr hbound
    have hh : ((e-d).natAbs:ℤ) ≤ (y.natAbs:ℤ) := by
      simpa only [Int.natCast_natAbs] using h1
    exact_mod_cast hh

theorem r86_upper_preserves (X : Mat) (k : ℤ) (h : GammaTwo X) :
    GammaTwo (mul (upperStep k) X) := by
  obtain ⟨hd,a,b,c,d,ha,hb,hc,he⟩ := h
  refine ⟨?_,a+2*k*c,b+k*(2*d+1),c,d,?_,?_,?_,?_⟩
  · rw [r77_det_mul,hd]
    simp [det,upperStep]
  all_goals simp [mul,upperStep,ha,hb,hc,he] <;> ring

theorem r86_lower_preserves (X : Mat) (k : ℤ) (h : GammaTwo X) :
    GammaTwo (mul (lowerStep k) X) := by
  obtain ⟨hd,a,b,c,d,ha,hb,hc,he⟩ := h
  refine ⟨?_,a,b,c+k*(2*a+1),d+2*k*b,?_,?_,?_,?_⟩
  · rw [r77_det_mul,hd]
    simp [det,lowerStep]
  all_goals simp [mul,lowerStep,ha,hb,hc,he] <;> ring

theorem r86_upper_add (k l : ℤ) :
    mul (upperStep k) (upperStep l)=upperStep (k+l) := by
  simp only [upperStep,mul,Mat.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem r86_lower_add (k l : ℤ) :
    mul (lowerStep k) (lowerStep l)=lowerStep (k+l) := by
  simp only [lowerStep,mul,Mat.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

/-- Every even integral elementary row operation is an actual word
in the fixed alphabet, not an additional generator. -/
theorem r86_upper_word (k : ℤ) : ∃ w,wordMatrix w=upperStep k := by
  have hp (n : ℕ) : ∃ w,wordMatrix w=upperStep (n:ℤ) := by
    induction n with
    | zero => exact ⟨[],by decide⟩
    | succ n ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨[A]++w,?_⟩
      rw [r77_wordMatrix_append,hw,show wordMatrix [A]=upperStep 1 by decide,
        r86_upper_add]
      congr 1 <;> omega
  have hn (n : ℕ) : ∃ w,wordMatrix w=upperStep (-(n:ℤ)) := by
    induction n with
    | zero => exact ⟨[],by decide⟩
    | succ n ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨[Ai]++w,?_⟩
      rw [r77_wordMatrix_append,hw,show wordMatrix [Ai]=upperStep (-1) by decide,
        r86_upper_add]
      congr 1 <;> omega
  cases k with
  | ofNat n => exact hp n
  | negSucc n => simpa only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one] using hn (n+1)

theorem r86_lower_word (k : ℤ) : ∃ w,wordMatrix w=lowerStep k := by
  have hp (n : ℕ) : ∃ w,wordMatrix w=lowerStep (n:ℤ) := by
    induction n with
    | zero => exact ⟨[],by decide⟩
    | succ n ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨[Bi]++w,?_⟩
      rw [r77_wordMatrix_append,hw,show wordMatrix [Bi]=lowerStep 1 by decide,
        r86_lower_add]
      congr 1 <;> omega
  have hn (n : ℕ) : ∃ w,wordMatrix w=lowerStep (-(n:ℤ)) := by
    induction n with
    | zero => exact ⟨[],by decide⟩
    | succ n ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨[B]++w,?_⟩
      rw [r77_wordMatrix_append,hw,show wordMatrix [B]=lowerStep (-1) by decide,
        r86_lower_add]
      congr 1 <;> omega
  cases k with
  | ofNat n => exact hp n
  | negSucc n => simpa only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one] using hn (n+1)

def ProjectiveWord (X : Mat) : Prop :=
  ∃ w : List Letter, X=wordMatrix w ∨ X=neg (wordMatrix w)

theorem r86_mul_neg (X Y : Mat) : mul X (neg Y)=neg (mul X Y) := by
  cases X <;> cases Y
  simp only [mul,neg,Mat.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem r86_prepend (X Y : Mat) (p : List Letter)
    (hp : X=wordMatrix p) (hY : ProjectiveWord Y) :
    ProjectiveWord (mul X Y) := by
  obtain ⟨q,hq|hq⟩ := hY
  · exact ⟨p++q,Or.inl (by rw [hp,hq,r77_wordMatrix_append])⟩
  · exact ⟨p++q,Or.inr (by rw [hp,hq,r86_mul_neg,r77_wordMatrix_append])⟩

theorem r86_upper_undo (X : Mat) (k : ℤ) :
    mul (upperStep (-k)) (mul (upperStep k) X)=X := by
  rw [← r77_mul_assoc,r86_upper_add,neg_add_cancel]
  exact r77_identity_mul X

theorem r86_lower_undo (X : Mat) (k : ℤ) :
    mul (lowerStep (-k)) (mul (lowerStep k) X)=X := by
  rw [← r77_mul_assoc,r86_lower_add,neg_add_cancel]
  exact r77_identity_mul X

/-- Termination is on the sum of absolute first-column entries.
Odd/even parity makes ties impossible. This is the elementary
projective generation theorem for Gamma(2). -/
theorem r86_gamma_generation (X : Mat) (hX : GammaTwo X) :
    ProjectiveWord X := by
  classical
  let size : Mat → ℕ := fun Y => Y.a.natAbs+Y.c.natAbs
  suffices H : ∀ n : ℕ, ∀ Y : Mat, size Y=n → GammaTwo Y → ProjectiveWord Y by
    exact H (size X) X rfl hX
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y hsize hY
    obtain ⟨hd,a,b,c,d,ha,hb,hc,he⟩ := hY
    have ha0 : Y.a≠0 := by omega
    by_cases hz : Y.c=0
    · have hdet : Y.a*Y.d=1 := by simpa [det,hz] using hd
      have hunit := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
      rcases hunit with ⟨ha1,hd1⟩|⟨ha1,hd1⟩
      · obtain ⟨w,hw⟩ := r86_upper_word b
        refine ⟨w,Or.inl ?_⟩
        rw [hw]
        cases Y
        simp_all [upperStep]
      · obtain ⟨w,hw⟩ := r86_upper_word (-b)
        refine ⟨w,Or.inr ?_⟩
        rw [hw]
        cases Y
        simp_all [upperStep,neg]
    · have hne : Y.a.natAbs≠Y.c.natAbs := by omega
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · obtain ⟨k,hk⟩ := r86_balanced_remainder Y.c Y.a ha0
        let Z := mul (lowerStep k) Y
        have hZ : GammaTwo Z := r86_lower_preserves Y k ⟨hd,a,b,c,d,ha,hb,hc,he⟩
        have hs : size Z<n := by
          have hza : Z.a=Y.a := by simp [Z,mul,lowerStep]
          have hzc : Z.c=Y.c+2*k*Y.a := by simp [Z,mul,lowerStep] <;> ring
          unfold size at hsize ⊢
          rw [hza,hzc,← hsize]
          omega
        have hgen := ih (size Z) hs Z rfl hZ
        obtain ⟨p,hp⟩ := r86_lower_word (-k)
        have hpre := r86_prepend (lowerStep (-k)) Z p hp.symm hgen
        change ProjectiveWord (mul (lowerStep (-k)) (mul (lowerStep k) Y)) at hpre
        rwa [r86_lower_undo] at hpre
      · obtain ⟨k,hk⟩ := r86_balanced_remainder Y.a Y.c hz
        let Z := mul (upperStep k) Y
        have hZ : GammaTwo Z := r86_upper_preserves Y k ⟨hd,a,b,c,d,ha,hb,hc,he⟩
        have hs : size Z<n := by
          have hza : Z.a=Y.a+2*k*Y.c := by simp [Z,mul,upperStep] <;> ring
          have hzc : Z.c=Y.c := by simp [Z,mul,upperStep]
          unfold size at hsize ⊢
          rw [hza,hzc,← hsize]
          omega
        have hgen := ih (size Z) hs Z rfl hZ
        obtain ⟨p,hp⟩ := r86_upper_word (-k)
        have hpre := r86_prepend (upperStep (-k)) Z p hp.symm hgen
        change ProjectiveWord (mul (upperStep (-k)) (mul (upperStep k) Y)) at hpre
        rwa [r86_upper_undo] at hpre

end Goldberg.WordCertificate

#print axioms Goldberg.WordCertificate.r86_balanced_remainder
#print axioms Goldberg.WordCertificate.r86_upper_preserves
#print axioms Goldberg.WordCertificate.r86_lower_preserves
#print axioms Goldberg.WordCertificate.r86_upper_word
#print axioms Goldberg.WordCertificate.r86_lower_word
#print axioms Goldberg.WordCertificate.r86_gamma_generation
