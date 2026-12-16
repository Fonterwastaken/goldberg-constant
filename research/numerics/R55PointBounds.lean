import LeanCert.API.Bounds
import Mathlib

/-! R55B: concrete scalar point inequalities. The exact same Mathlib
revision is used by the upstream modular-function bridge. No native
certificate fallback is permitted. -/
namespace Goldberg.Numerics31
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def axisL : ℝ := 2*Real.log (5+Real.sqrt 24)
def axisX (x y : ℝ) : ℝ := -Real.exp (axisL*x)*Real.sin (axisL*y)
def axisY (x y : ℝ) : ℝ := Real.exp (axisL*x)*Real.cos (axisL*y)
def axisD (x y : ℝ) : ℝ := (1+axisX x y)^2+(axisY x y)^2
def tauRe (x y : ℝ) : ℝ :=
  3+Real.sqrt 6*((axisX x y-1)*(1+axisX x y)+(axisY x y)^2)/axisD x y
def tauIm (x y : ℝ) : ℝ :=
  Real.sqrt 6*(axisY x y*(1+axisX x y)-(axisX x y-1)*axisY x y)/axisD x y
def qr (u v : ℝ) (n : ℕ) : ℝ :=
  (Real.exp (-Real.pi*v))^n*Real.cos ((n:ℝ)*Real.pi*u)
def qi (u v : ℝ) (n : ℕ) : ℝ :=
  (Real.exp (-Real.pi*v))^n*Real.sin ((n:ℝ)*Real.pi*u)
def p2sq (u v : ℝ) : ℝ :=
  (1+qr u v 2+qr u v 6+qr u v 12)^2+(qi u v 2+qi u v 6+qi u v 12)^2
def p3sq (u v : ℝ) : ℝ :=
  (1+2*qr u v 1+2*qr u v 4+2*qr u v 9)^2+(2*qi u v 1+2*qi u v 4+2*qi u v 9)^2
def err : ℝ := 1/10000000
def lower (x y : ℝ) : ℝ :=
  Real.log 16-Real.pi*tauIm x y+
    2*Real.log (p2sq (tauRe x y) (tauIm x y)-err)-
    2*Real.log (p3sq (tauRe x y) (tauIm x y)+err)
def upper (x y : ℝ) : ℝ :=
  Real.log 16-Real.pi*tauIm x y+
    2*Real.log (p2sq (tauRe x y) (tauIm x y)+err)-
    2*Real.log (p3sq (tauRe x y) (tauIm x y)-err)
def PointBox (x y lo hi : ℝ) : Prop :=
  39/100 < tauIm x y ∧ err < p2sq (tauRe x y) (tauIm x y) ∧
  err < p3sq (tauRe x y) (tauIm x y) ∧
  lo < lower x y ∧ upper x y < hi

/-! Explicit closed expression syntax eliminates tactic reification.
The sound public Boolean checker is evaluated by the Lean kernel,
not by native_decide. -/
open LeanCert.Core
open LeanCert.API.Bounds

private def c (q : ℚ) : Expr := .const q
private def ePi : Expr := .namedConst .pi
private def eL : Expr := .mul (c 2) (.log (.add (c 5) (.sqrt (c 24))))
private def eX (x y : Expr) : Expr := .mul (.neg (.exp (.mul eL x))) (.sin (.mul eL y))
private def eY (x y : Expr) : Expr := .mul (.exp (.mul eL x)) (.cos (.mul eL y))
private def eD (x y : Expr) : Expr :=
  .add (.pow (.add (c 1) (eX x y)) 2) (.pow (eY x y) 2)
private def eRe (x y : Expr) : Expr :=
  .add (c 3) (.div (.mul (.sqrt (c 6))
    (.add (.mul (.sub (eX x y) (c 1)) (.add (c 1) (eX x y))) (.pow (eY x y) 2))) (eD x y))
private def eIm (x y : Expr) : Expr :=
  .div (.mul (.sqrt (c 6))
    (.sub (.mul (eY x y) (.add (c 1) (eX x y))) (.mul (.sub (eX x y) (c 1)) (eY x y)))) (eD x y)
private def eQr (u v : Expr) (n : ℕ) : Expr :=
  .mul (.pow (.exp (.mul (.neg ePi) v)) n) (.cos (.mul (.mul (c n) ePi) u))
private def eQi (u v : Expr) (n : ℕ) : Expr :=
  .mul (.pow (.exp (.mul (.neg ePi) v)) n) (.sin (.mul (.mul (c n) ePi) u))
private def eP2 (u v : Expr) : Expr :=
  .add (.pow (.add (.add (.add (c 1) (eQr u v 2)) (eQr u v 6)) (eQr u v 12)) 2)
       (.pow (.add (.add (eQi u v 2) (eQi u v 6)) (eQi u v 12)) 2)
private def eP3 (u v : Expr) : Expr :=
  .add (.pow (.add (.add (.add (c 1) (.mul (c 2) (eQr u v 1))) (.mul (c 2) (eQr u v 4))) (.mul (c 2) (eQr u v 9))) 2)
       (.pow (.add (.add (.mul (c 2) (eQi u v 1)) (.mul (c 2) (eQi u v 4))) (.mul (c 2) (eQi u v 9))) 2)
private def eErr : Expr := c (1/10000000)
private def eLow (x y : Expr) : Expr :=
  .sub (.add (.sub (.log (c 16)) (.mul ePi (eIm x y)))
    (.mul (c 2) (.log (.sub (eP2 (eRe x y) (eIm x y)) eErr))))
    (.mul (c 2) (.log (.add (eP3 (eRe x y) (eIm x y)) eErr)))
private def eHigh (x y : Expr) : Expr :=
  .sub (.add (.sub (.log (c 16)) (.mul ePi (eIm x y)))
    (.mul (c 2) (.log (.add (eP2 (eRe x y) (eIm x y)) eErr))))
    (.mul (c 2) (.log (.sub (eP3 (eRe x y) (eIm x y)) eErr)))

private def zeroBox : IntervalRat := ⟨0,0,by norm_num⟩
private def prec : LeanCert.PrecisionOptions :=
  {dyadicExponent := -100, taylorDepth := 40}
private def ev (e : Expr) : ℝ := e.eval (fun _ => 0)

private theorem checkedLower (e : Expr) (q : ℚ)
    (h : checkLowerBound e zeroBox q prec = true) : (q:ℝ)≤ev e :=
  verifyLowerBound h 0 (by norm_num [zeroBox,IntervalRat.mem_def])
private theorem checkedUpper (e : Expr) (q : ℚ)
    (h : checkUpperBound e zeroBox q prec = true) : ev e≤(q:ℝ) :=
  verifyUpperBound h 0 (by norm_num [zeroBox,IntervalRat.mem_def])

private theorem evRe (x y : Expr) : ev (eRe x y)=tauRe (ev x) (ev y) := by
  simp [ev,eRe,eD,eX,eY,eL,c,tauRe,axisD,axisX,axisY,axisL] <;> norm_num
private theorem evIm (x y : Expr) : ev (eIm x y)=tauIm (ev x) (ev y) := by
  simp [ev,eIm,eD,eX,eY,eL,c,tauIm,axisD,axisX,axisY,axisL] <;> norm_num
private theorem evP2 (u v : Expr) : ev (eP2 u v)=p2sq (ev u) (ev v) := by
  simp [ev,eP2,eQr,eQi,ePi,c,p2sq,qr,qi,MathConst.toReal] <;> norm_num
private theorem evP3 (u v : Expr) : ev (eP3 u v)=p3sq (ev u) (ev v) := by
  simp [ev,eP3,eQr,eQi,ePi,c,p3sq,qr,qi,MathConst.toReal] <;> norm_num
private theorem evLow (x y : Expr) : ev (eLow x y)=lower (ev x) (ev y) := by
  simp [ev,eLow,eErr,eP2,eP3,eQr,eQi,eRe,eIm,eD,eX,eY,eL,ePi,c,
    lower,err,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,MathConst.toReal] <;> norm_num
private theorem evHigh (x y : Expr) : ev (eHigh x y)=upper (ev x) (ev y) := by
  simp [ev,eHigh,eErr,eP2,eP3,eQr,eQi,eRe,eIm,eD,eX,eY,eL,ePi,c,
    upper,err,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,MathConst.toReal] <;> norm_num

private def slack : ℚ := 1/1000000000
private def pointCheck (x y lo hi : ℚ) : Bool :=
  checkLowerBound (eIm (c x) (c y)) (zeroBox) (39/100+slack) prec &&
  checkLowerBound (eP2 (eRe (c x) (c y)) (eIm (c x) (c y))) zeroBox (1/10000000+slack) prec &&
  checkLowerBound (eP3 (eRe (c x) (c y)) (eIm (c x) (c y))) zeroBox (1/10000000+slack) prec &&
  checkLowerBound (eLow (c x) (c y)) zeroBox (lo+slack) prec &&
  checkUpperBound (eHigh (c x) (c y)) zeroBox (hi-slack) prec

private theorem pointCheck_sound (x y lo hi : ℚ)
    (h : pointCheck x y lo hi = true) :
    PointBox (x:ℝ) (y:ℝ) (lo:ℝ) (hi:ℝ) := by
  simp only [pointCheck,Bool.and_eq_true] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have H1 := checkedLower _ _ h1
  have H2 := checkedLower _ _ h2
  have H3 := checkedLower _ _ h3
  have H4 := checkedLower _ _ h4
  have H5 := checkedUpper _ _ h5
  rw [evIm] at H1
  rw [evP2,evRe,evIm] at H2
  rw [evP3,evRe,evIm] at H3
  rw [evLow] at H4
  rw [evHigh] at H5
  simp only [slack,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat] at H1 H2 H3 H4 H5
  simp only [ev,c,Expr.eval_const] at H1 H2 H3 H4 H5
  norm_num [slack] at H1 H2 H3 H4 H5
  unfold PointBox err
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- Diagnostic only; native evaluation is NOT used in proofs. The
five entries expose any numerical/domain failure before kernel
checking the same comparisons separately. -/
private def pointDiagnostics (x y lo hi : ℚ) : List Bool :=
  [checkLowerBound (eIm (c x) (c y)) zeroBox (39/100+slack) prec,
   checkLowerBound (eP2 (eRe (c x) (c y)) (eIm (c x) (c y))) zeroBox (1/10000000+slack) prec,
   checkLowerBound (eP3 (eRe (c x) (c y)) (eIm (c x) (c y))) zeroBox (1/10000000+slack) prec,
   checkLowerBound (eLow (c x) (c y)) zeroBox (lo+slack) prec,
   checkUpperBound (eHigh (c x) (c y)) zeroBox (hi-slack) prec]

#eval pointDiagnostics 0 (1/20) (-69247/10000) (-69246/10000)
#eval pointDiagnostics (1/2) (-1/20) (21382/10000) (21383/10000)

theorem q_cutoff : Real.exp (-Real.pi*(39/100)) < (3/10:ℝ) := by
  have h := checkedUpper (.exp (.mul (.neg ePi) (c (39/100)))) (299/1000)
    (by decide +kernel)
  norm_num [ev,ePi,c,MathConst.toReal] at h
  rw [← neg_mul] at h
  exact h.trans_lt (by norm_num)

theorem point_0_0 : PointBox (0/20) (1/20) (-69247/10000) (-69246/10000) := by
  have h := pointCheck_sound (0/20) (1/20) (-69247/10000) (-69246/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_0_1 : PointBox (1/20) (1/20) (-66053/10000) (-66052/10000) := by
  have h := pointCheck_sound (1/20) (1/20) (-66053/10000) (-66052/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_0_2 : PointBox (2/20) (1/20) (-57469/10000) (-57468/10000) := by
  have h := pointCheck_sound (2/20) (1/20) (-57469/10000) (-57468/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_0_3 : PointBox (3/20) (1/20) (-45798/10000) (-45797/10000) := by
  have h := pointCheck_sound (3/20) (1/20) (-45798/10000) (-45797/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_0_4 : PointBox (4/20) (1/20) (-33360/10000) (-33359/10000) := by
  have h := pointCheck_sound (4/20) (1/20) (-33360/10000) (-33359/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_0_5 : PointBox (5/20) (1/20) (-21756/10000) (-21755/10000) := by
  have h := pointCheck_sound (5/20) (1/20) (-21756/10000) (-21755/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_0_6 : PointBox (6/20) (1/20) (-11839/10000) (-11838/10000) := by
  have h := pointCheck_sound (6/20) (1/20) (-11839/10000) (-11838/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_0_7 : PointBox (7/20) (1/20) (-3975/10000) (-3974/10000) := by
  have h := pointCheck_sound (7/20) (1/20) (-3975/10000) (-3974/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_0_8 : PointBox (8/20) (1/20) (1712/10000) (1713/10000) := by
  have h := pointCheck_sound (8/20) (1/20) (1712/10000) (1713/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_0_9 : PointBox (9/20) (1/20) (5165/10000) (5166/10000) := by
  have h := pointCheck_sound (9/20) (1/20) (5165/10000) (5166/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_0_10 : PointBox (10/20) (1/20) (6326/10000) (6327/10000) := by
  have h := pointCheck_sound (10/20) (1/20) (6326/10000) (6327/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_1_0 : PointBox (0/20) (-1/20) (-33159/10000) (-33158/10000) := by
  have h := pointCheck_sound (0/20) (-1/20) (-33159/10000) (-33158/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_1_1 : PointBox (1/20) (-1/20) (-32023/10000) (-32022/10000) := by
  have h := pointCheck_sound (1/20) (-1/20) (-32023/10000) (-32022/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_1_2 : PointBox (2/20) (-1/20) (-28709/10000) (-28708/10000) := by
  have h := pointCheck_sound (2/20) (-1/20) (-28709/10000) (-28708/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_1_3 : PointBox (3/20) (-1/20) (-23508/10000) (-23507/10000) := by
  have h := pointCheck_sound (3/20) (-1/20) (-23508/10000) (-23507/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_1_4 : PointBox (4/20) (-1/20) (-16853/10000) (-16852/10000) := by
  have h := pointCheck_sound (4/20) (-1/20) (-16853/10000) (-16852/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_1_5 : PointBox (5/20) (-1/20) (-9215/10000) (-9214/10000) := by
  have h := pointCheck_sound (5/20) (-1/20) (-9215/10000) (-9214/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_1_6 : PointBox (6/20) (-1/20) (-1050/10000) (-1049/10000) := by
  have h := pointCheck_sound (6/20) (-1/20) (-1050/10000) (-1049/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_1_7 : PointBox (7/20) (-1/20) (7085/10000) (7086/10000) := by
  have h := pointCheck_sound (7/20) (-1/20) (7085/10000) (7086/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_1_8 : PointBox (8/20) (-1/20) (14332/10000) (14333/10000) := by
  have h := pointCheck_sound (8/20) (-1/20) (14332/10000) (14333/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_1_9 : PointBox (9/20) (-1/20) (19492/10000) (19493/10000) := by
  have h := pointCheck_sound (9/20) (-1/20) (19492/10000) (19493/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num

theorem point_1_10 : PointBox (10/20) (-1/20) (21382/10000) (21383/10000) := by
  have h := pointCheck_sound (10/20) (-1/20) (21382/10000) (21383/10000)
    (by
      simp only [pointCheck,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel⟩)
  convert h using 1 <;> norm_num


end
end Goldberg.Numerics31

#print axioms Goldberg.Numerics31.q_cutoff
#print axioms Goldberg.Numerics31.point_0_0
#print axioms Goldberg.Numerics31.point_0_1
#print axioms Goldberg.Numerics31.point_0_2
#print axioms Goldberg.Numerics31.point_0_3
#print axioms Goldberg.Numerics31.point_0_4
#print axioms Goldberg.Numerics31.point_0_5
#print axioms Goldberg.Numerics31.point_0_6
#print axioms Goldberg.Numerics31.point_0_7
#print axioms Goldberg.Numerics31.point_0_8
#print axioms Goldberg.Numerics31.point_0_9
#print axioms Goldberg.Numerics31.point_0_10
#print axioms Goldberg.Numerics31.point_1_0
#print axioms Goldberg.Numerics31.point_1_1
#print axioms Goldberg.Numerics31.point_1_2
#print axioms Goldberg.Numerics31.point_1_3
#print axioms Goldberg.Numerics31.point_1_4
#print axioms Goldberg.Numerics31.point_1_5
#print axioms Goldberg.Numerics31.point_1_6
#print axioms Goldberg.Numerics31.point_1_7
#print axioms Goldberg.Numerics31.point_1_8
#print axioms Goldberg.Numerics31.point_1_9
#print axioms Goldberg.Numerics31.point_1_10
