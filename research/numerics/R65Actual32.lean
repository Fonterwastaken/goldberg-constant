import WideThetaSample
import LeanCert.API.Bounds

/-! R65: concrete scalar point inequalities for the residual profile. The exact same Mathlib
revision is used by the upstream modular-function bridge. No native
certificate fallback is permitted. -/
namespace Goldberg.Numerics32
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def axisL : ℝ := 2*Real.log (5+Real.sqrt 24)
def axisX (x y : ℝ) : ℝ := -Real.exp (axisL*x)*Real.sin (axisL*y)
def axisY (x y : ℝ) : ℝ := Real.exp (axisL*x)*Real.cos (axisL*y)
def axisD (x y : ℝ) : ℝ := (1+axisX x y)^2+(axisY x y)^2
def tauRe (x y : ℝ) : ℝ :=
  2+Real.sqrt (3/2)*((axisX x y-1)*(1+axisX x y)+(axisY x y)^2)/axisD x y
def tauIm (x y : ℝ) : ℝ :=
  Real.sqrt (3/2)*(axisY x y*(1+axisX x y)-(axisX x y-1)*axisY x y)/axisD x y
def qr (u v : ℝ) (n : ℕ) : ℝ :=
  (Real.exp (-Real.pi*v))^n*Real.cos ((n:ℝ)*Real.pi*u)
def qi (u v : ℝ) (n : ℕ) : ℝ :=
  (Real.exp (-Real.pi*v))^n*Real.sin ((n:ℝ)*Real.pi*u)
def p2sq (u v : ℝ) : ℝ :=
  (1+qr u v 2+qr u v 6+qr u v 12+qr u v 20+qr u v 30+qr u v 42)^2+(qi u v 2+qi u v 6+qi u v 12+qi u v 20+qi u v 30+qi u v 42)^2
def p3sq (u v : ℝ) : ℝ :=
  (1+2*qr u v 1+2*qr u v 4+2*qr u v 9+2*qr u v 16+2*qr u v 25+2*qr u v 36)^2+(2*qi u v 1+2*qi u v 4+2*qi u v 9+2*qi u v 16+2*qi u v 25+2*qi u v 36)^2
def err : ℝ := 1/10000000000000
def lower (x y : ℝ) : ℝ :=
  Real.log 16-Real.pi*tauIm x y+
    2*Real.log (p2sq (tauRe x y) (tauIm x y)-err)-
    2*Real.log (p3sq (tauRe x y) (tauIm x y)+err)
def upper (x y : ℝ) : ℝ :=
  Real.log 16-Real.pi*tauIm x y+
    2*Real.log (p2sq (tauRe x y) (tauIm x y)+err)-
    2*Real.log (p3sq (tauRe x y) (tauIm x y)-err)
def PointBox (x y lo hi : ℝ) : Prop :=
  9/40 < tauIm x y ∧ err < p2sq (tauRe x y) (tauIm x y) ∧
  err < p3sq (tauRe x y) (tauIm x y) ∧
  lo < lower x y ∧ upper x y < hi

/-! Explicit closed expression syntax eliminates tactic reification.
The sound public Boolean checker is evaluated by the Lean kernel,
not by native_decide. -/
open LeanCert.Core
open LeanCert.API.Bounds

private def c (q : ℚ) : Expr := .const q
private def ePi : Expr := .namedConst .pi
private def eL : Expr := .mul (c 2) (.log (.add (c 5) (.mul (c 4) (.var 0))))
private def eX (x y : Expr) : Expr := .mul (.neg (.exp (.mul eL x))) (.sin (.mul eL y))
private def eY (x y : Expr) : Expr := .mul (.exp (.mul eL x)) (.cos (.mul eL y))
private def eD (x y : Expr) : Expr :=
  .add (.pow (.add (c 1) (eX x y)) 2) (.pow (eY x y) 2)
private def eRe (x y : Expr) : Expr :=
  .add (c 2) (.div (.mul (.var 0)
    (.add (.mul (.sub (eX x y) (c 1)) (.add (c 1) (eX x y))) (.pow (eY x y) 2))) (eD x y))
private def eIm (x y : Expr) : Expr :=
  .div (.mul (.var 0)
    (.sub (.mul (eY x y) (.add (c 1) (eX x y))) (.mul (.sub (eX x y) (c 1)) (eY x y)))) (eD x y)
/-- Integer period shifts are arbitrary for semantic soundness. -/
private def eAngle (k : ℕ → ℤ) (u : Expr) (n : ℕ) : Expr :=
  .sub (.mul (.mul (c n) ePi) u) (.mul (c (k n)) (.mul (c 2) ePi))
private def eQr (k : ℕ → ℤ) (u v : Expr) (n : ℕ) : Expr :=
  .mul (.pow (.exp (.mul (.neg ePi) v)) n) (.cos (eAngle k u n))
private def eQi (k : ℕ → ℤ) (u v : Expr) (n : ℕ) : Expr :=
  .mul (.pow (.exp (.mul (.neg ePi) v)) n) (.sin (eAngle k u n))
private def eP2 (k : ℕ → ℤ) (u v : Expr) : Expr :=
  .add (.pow (.add (.add (.add (.add (.add (.add (c 1) (eQr k u v 2)) (eQr k u v 6)) (eQr k u v 12)) (eQr k u v 20)) (eQr k u v 30)) (eQr k u v 42)) 2)
       (.pow (.add (.add (.add (.add (.add (eQi k u v 2) (eQi k u v 6)) (eQi k u v 12)) (eQi k u v 20)) (eQi k u v 30)) (eQi k u v 42)) 2)
private def eP3 (k : ℕ → ℤ) (u v : Expr) : Expr :=
  .add (.pow (.add (.add (.add (.add (.add (.add (c 1) (.mul (c 2) (eQr k u v 1))) (.mul (c 2) (eQr k u v 4))) (.mul (c 2) (eQr k u v 9))) (.mul (c 2) (eQr k u v 16))) (.mul (c 2) (eQr k u v 25))) (.mul (c 2) (eQr k u v 36))) 2)
       (.pow (.add (.add (.add (.add (.add (.mul (c 2) (eQi k u v 1)) (.mul (c 2) (eQi k u v 4))) (.mul (c 2) (eQi k u v 9))) (.mul (c 2) (eQi k u v 16))) (.mul (c 2) (eQi k u v 25))) (.mul (c 2) (eQi k u v 36))) 2)
private def eErr : Expr := c (1/10000000000000)
private def eLow (k : ℕ → ℤ) (x y : Expr) : Expr :=
  .sub (.add (.sub (.log (c 16)) (.mul ePi (eIm x y)))
    (.mul (c 2) (.log (.sub (eP2 k (eRe x y) (eIm x y)) eErr))))
    (.mul (c 2) (.log (.add (eP3 k (eRe x y) (eIm x y)) eErr)))
private def eHigh (k : ℕ → ℤ) (x y : Expr) : Expr :=
  .sub (.add (.sub (.log (c 16)) (.mul ePi (eIm x y)))
    (.mul (c 2) (.log (.add (eP2 k (eRe x y) (eIm x y)) eErr))))
    (.mul (c 2) (.log (.sub (eP3 k (eRe x y) (eIm x y)) eErr)))

/-- Tight rational square-root interval, checked by ordinary
real algebra instead of the coarse Dyadic sqrt evaluator. -/
private def rootBox : IntervalRat :=
  ⟨1224744871391589049098642037352/1000000000000000000000000000000,
   1224744871391589049098642037353/1000000000000000000000000000000,by norm_num⟩

private theorem root_mem : Real.sqrt (3/2) ∈ rootBox := by
  have hn := Real.sqrt_nonneg (3/2:ℝ)
  have hs := Real.sq_sqrt (show (0:ℝ)≤6 by norm_num)
  change ((1224744871391589049098642037352/1000000000000000000000000000000:ℚ):ℝ)≤Real.sqrt (3/2) ∧
    Real.sqrt (3/2)≤((1224744871391589049098642037353/1000000000000000000000000000000:ℚ):ℝ)
  norm_num only [Rat.cast_div,Rat.cast_ofNat]
  constructor
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<(1224744871391589049098642037352/1000000000000000000000000000000:ℝ)+Real.sqrt (3/2) by linarith)
    nlinarith only [hs,hh]
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<Real.sqrt (3/2)+(1224744871391589049098642037353/1000000000000000000000000000000:ℝ) by linarith)
    nlinarith only [hs,hh]

private theorem root24 : Real.sqrt 24=4*Real.sqrt (3/2) := by
  rw [show (24:ℝ)=16*(3/2) by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤16)]
  norm_num

private def prec : LeanCert.PrecisionOptions :=
  {dyadicExponent := -100, taylorDepth := 60}
private def ev (e : Expr) : ℝ := e.eval (fun _ => Real.sqrt (3/2))

private theorem checkedLower (e : Expr) (q : ℚ)
    (h : checkLowerBound e rootBox q prec = true) : (q:ℝ)≤ev e :=
  verifyLowerBound h (Real.sqrt (3/2)) root_mem
private theorem checkedUpper (e : Expr) (q : ℚ)
    (h : checkUpperBound e rootBox q prec = true) : ev e≤(q:ℝ) :=
  verifyUpperBound h (Real.sqrt (3/2)) root_mem

private theorem evRe (x y : Expr) : ev (eRe x y)=tauRe (ev x) (ev y) := by
  simp [ev,eRe,eD,eX,eY,eL,c,tauRe,axisD,axisX,axisY,axisL,root24] <;> norm_num
private theorem evIm (x y : Expr) : ev (eIm x y)=tauIm (ev x) (ev y) := by
  simp [ev,eIm,eD,eX,eY,eL,c,tauIm,axisD,axisX,axisY,axisL,root24] <;> norm_num
private theorem evP2 (k : ℕ → ℤ) (u v : Expr) :
    ev (eP2 k u v)=p2sq (ev u) (ev v) := by
  simp [ev,eP2,eQr,eQi,eAngle,ePi,c,p2sq,qr,qi,MathConst.toReal] <;> norm_num
private theorem evP3 (k : ℕ → ℤ) (u v : Expr) :
    ev (eP3 k u v)=p3sq (ev u) (ev v) := by
  simp [ev,eP3,eQr,eQi,eAngle,ePi,c,p3sq,qr,qi,MathConst.toReal] <;> norm_num
private theorem evLow (k : ℕ → ℤ) (x y : Expr) :
    ev (eLow k x y)=lower (ev x) (ev y) := by
  simp [ev,eLow,eErr,eP2,eP3,eQr,eQi,eAngle,eRe,eIm,eD,eX,eY,eL,ePi,c,
    lower,err,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,root24,MathConst.toReal] <;> norm_num
private theorem evHigh (k : ℕ → ℤ) (x y : Expr) :
    ev (eHigh k x y)=upper (ev x) (ev y) := by
  simp [ev,eHigh,eErr,eP2,eP3,eQr,eQi,eAngle,eRe,eIm,eD,eX,eY,eL,ePi,c,
    upper,err,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,root24,MathConst.toReal] <;> norm_num

private def slack : ℚ := 1/1000000000000000000
/-- Five independent Boolean certificates, with no compound
Boolean normalization or dependent pattern matching. -/
private theorem pointCheck_sound (k : ℕ → ℤ) (x y lo hi : ℚ)
    (h1 : checkLowerBound (eIm (c x) (c y)) rootBox (9/40+slack) prec = true)
    (h2 : checkLowerBound (eP2 k (eRe (c x) (c y)) (eIm (c x) (c y)))
      rootBox (1/10000000000000+slack) prec = true)
    (h3 : checkLowerBound (eP3 k (eRe (c x) (c y)) (eIm (c x) (c y)))
      rootBox (1/10000000000000+slack) prec = true)
    (h4 : checkLowerBound (eLow k (c x) (c y)) rootBox (lo+slack) prec = true)
    (h5 : checkUpperBound (eHigh k (c x) (c y)) rootBox (hi-slack) prec = true) :
    PointBox (x:ℝ) (y:ℝ) (lo:ℝ) (hi:ℝ) := by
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


theorem q_cutoff : Real.exp (-Real.pi*(9/40)) < (1/2:ℝ) := by
  have h := checkedUpper (.exp (.mul (.neg ePi) (c (9/40)))) (499/1000)
    (by decide +kernel)
  norm_num [ev,ePi,c,MathConst.toReal] at h
  rw [← neg_mul] at h
  exact h.trans_lt (by norm_num)


private def shifts_0_0 (n : ℕ) : ℤ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42].getD n 0
private theorem point_0_0 : PointBox (0/32) (1/20) (-21382225223/10000000000) (-21382225222/10000000000) := by
  have h := pointCheck_sound shifts_0_0 (0/32) (1/20) (-21382225223/10000000000) (-21382225222/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_1 (n : ℕ) : ℤ := [0,1,2,3,4,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,26,27,28,29,30,31,32,33,34,36,37,38,39,40,41,42,43,44,46,47].getD n 0
private theorem point_0_1 : PointBox (1/32) (1/20) (-20632820719/10000000000) (-20632820718/10000000000) := by
  have h := pointCheck_sound shifts_0_1 (1/32) (1/20) (-20632820719/10000000000) (-20632820718/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_2 (n : ℕ) : ℤ := [0,1,2,4,5,6,7,9,10,11,12,13,15,16,17,18,19,21,22,23,24,26,27,28,29,30,32,33,34,35,37,38,39,40,41,43,44,45,46,48,49,50,51].getD n 0
private theorem point_0_2 : PointBox (2/32) (1/20) (-18469122212/10000000000) (-18469122211/10000000000) := by
  have h := pointCheck_sound shifts_0_2 (2/32) (1/20) (-18469122212/10000000000) (-18469122211/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_3 (n : ℕ) : ℤ := [0,1,3,4,5,7,8,9,11,12,13,14,16,17,18,20,21,22,24,25,26,28,29,30,32,33,34,35,37,38,39,41,42,43,45,46,47,49,50,51,53,54,55].getD n 0
private theorem point_0_3 : PointBox (3/32) (1/20) (-15118749701/10000000000) (-15118749700/10000000000) := by
  have h := pointCheck_sound shifts_0_3 (3/32) (1/20) (-15118749701/10000000000) (-15118749700/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_4 (n : ℕ) : ℤ := [0,1,3,4,6,7,8,10,11,13,14,15,17,18,20,21,22,24,25,26,28,29,31,32,33,35,36,38,39,40,42,43,45,46,47,49,50,52,53,54,56,57,59].getD n 0
private theorem point_0_4 : PointBox (4/32) (1/20) (-10888752143/10000000000) (-10888752142/10000000000) := by
  have h := pointCheck_sound shifts_0_4 (4/32) (1/20) (-10888752143/10000000000) (-10888752142/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_5 (n : ℕ) : ℤ := [0,1,3,4,6,7,9,10,12,13,15,16,18,19,20,22,23,25,26,28,29,31,32,34,35,36,38,39,41,42,44,45,47,48,50,51,53,54,55,57,58,60,61].getD n 0
private theorem point_0_5 : PointBox (5/32) (1/20) (-6095317732/10000000000) (-6095317731/10000000000) := by
  have h := pointCheck_sound shifts_0_5 (5/32) (1/20) (-6095317732/10000000000) (-6095317731/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_6 (n : ℕ) : ℤ := [0,2,3,5,6,8,9,11,12,14,15,17,18,20,21,23,24,26,27,29,30,32,33,35,36,38,39,41,42,44,45,47,48,50,51,53,54,56,57,59,60,62,63].getD n 0
private theorem point_0_6 : PointBox (6/32) (1/20) (-1013557249/10000000000) (-1013557248/10000000000) := by
  have h := pointCheck_sound shifts_0_6 (6/32) (1/20) (-1013557249/10000000000) (-1013557248/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_7 (n : ℕ) : ℤ := [0,2,3,5,6,8,9,11,12,14,15,17,19,20,22,23,25,26,28,29,31,32,34,36,37,39,40,42,43,45,46,48,50,51,53,54,56,57,59,60,62,63,65].getD n 0
private theorem point_0_7 : PointBox (7/32) (1/20) (4142525715/10000000000) (4142525716/10000000000) := by
  have h := pointCheck_sound shifts_0_7 (7/32) (1/20) (4142525715/10000000000) (4142525716/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_8 (n : ℕ) : ℤ := [0,2,3,5,6,8,9,11,13,14,16,17,19,20,22,24,25,27,28,30,32,33,35,36,38,39,41,43,44,46,47,49,50,52,54,55,57,58,60,61,63,65,66].getD n 0
private theorem point_0_8 : PointBox (8/32) (1/20) (9214356121/10000000000) (9214356122/10000000000) := by
  have h := pointCheck_sound shifts_0_8 (8/32) (1/20) (9214356121/10000000000) (9214356122/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_9 (n : ℕ) : ℤ := [0,2,3,5,6,8,10,11,13,14,16,18,19,21,22,24,26,27,29,30,32,34,35,37,38,40,41,43,45,46,48,49,51,53,54,56,57,59,61,62,64,65,67].getD n 0
private theorem point_0_9 : PointBox (9/32) (1/20) (14078821424/10000000000) (14078821425/10000000000) := by
  have h := pointCheck_sound shifts_0_9 (9/32) (1/20) (14078821424/10000000000) (14078821425/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_10 (n : ℕ) : ℤ := [0,2,3,5,6,8,10,11,13,14,16,18,19,21,23,24,26,27,29,31,32,34,35,37,39,40,42,43,45,47,48,50,51,53,55,56,58,60,61,63,64,66,68].getD n 0
private theorem point_0_10 : PointBox (10/32) (1/20) (18626179604/10000000000) (18626179605/10000000000) := by
  have h := pointCheck_sound shifts_0_10 (10/32) (1/20) (18626179604/10000000000) (18626179605/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_11 (n : ℕ) : ℤ := [0,2,3,5,6,8,10,11,13,15,16,18,19,21,23,24,26,28,29,31,32,34,36,37,39,40,42,44,45,47,49,50,52,53,55,57,58,60,61,63,65,66,68].getD n 0
private theorem point_0_11 : PointBox (11/32) (1/20) (22745085289/10000000000) (22745085290/10000000000) := by
  have h := pointCheck_sound shifts_0_11 (11/32) (1/20) (22745085289/10000000000) (22745085290/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_12 (n : ℕ) : ℤ := [0,2,3,5,6,8,10,11,13,15,16,18,19,21,23,24,26,28,29,31,32,34,36,37,39,41,42,44,45,47,49,50,52,54,55,57,58,60,62,63,65,67,68].getD n 0
private theorem point_0_12 : PointBox (12/32) (1/20) (26319139767/10000000000) (26319139768/10000000000) := by
  have h := pointCheck_sound shifts_0_12 (12/32) (1/20) (26319139767/10000000000) (26319139768/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_13 (n : ℕ) : ℤ := [0,2,3,5,7,8,10,11,13,15,16,18,20,21,23,24,26,28,29,31,33,34,36,37,39,41,42,44,46,47,49,50,52,54,55,57,59,60,62,63,65,67,68].getD n 0
private theorem point_0_13 : PointBox (13/32) (1/20) (29234052273/10000000000) (29234052274/10000000000) := by
  have h := pointCheck_sound shifts_0_13 (13/32) (1/20) (29234052273/10000000000) (29234052274/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_14 (n : ℕ) : ℤ := [0,2,3,5,7,8,10,11,13,15,16,18,20,21,23,24,26,28,29,31,33,34,36,37,39,41,42,44,46,47,49,50,52,54,55,57,59,60,62,64,65,67,68].getD n 0
private theorem point_0_14 : PointBox (14/32) (1/20) (31390126109/10000000000) (31390126110/10000000000) := by
  have h := pointCheck_sound shifts_0_14 (14/32) (1/20) (31390126109/10000000000) (31390126110/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_15 (n : ℕ) : ℤ := [0,2,3,5,7,8,10,11,13,15,16,18,20,21,23,24,26,28,29,31,33,34,36,37,39,41,42,44,46,47,49,50,52,54,55,57,59,60,62,64,65,67,68].getD n 0
private theorem point_0_15 : PointBox (15/32) (1/20) (32713101667/10000000000) (32713101669/10000000000) := by
  have h := pointCheck_sound shifts_0_15 (15/32) (1/20) (32713101667/10000000000) (32713101669/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_0_16 (n : ℕ) : ℤ := [0,2,3,5,7,8,10,11,13,15,16,18,20,21,23,24,26,28,29,31,33,34,36,37,39,41,42,44,46,47,49,50,52,54,55,57,59,60,62,64,65,67,68].getD n 0
private theorem point_0_16 : PointBox (16/32) (1/20) (33158881660/10000000000) (33158881661/10000000000) := by
  have h := pointCheck_sound shifts_0_16 (16/32) (1/20) (33158881660/10000000000) (33158881661/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_0 (n : ℕ) : ℤ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42].getD n 0
private theorem point_1_0 : PointBox (0/32) (-1/20) (-6326124411/10000000000) (-6326124409/10000000000) := by
  have h := pointCheck_sound shifts_1_0 (0/32) (-1/20) (-6326124411/10000000000) (-6326124409/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_1 (n : ℕ) : ℤ := [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39,40,41,42,43,44,45].getD n 0
private theorem point_1_1 : PointBox (1/32) (-1/20) (-5871984502/10000000000) (-5871984501/10000000000) := by
  have h := pointCheck_sound shifts_1_1 (1/32) (-1/20) (-5871984502/10000000000) (-5871984501/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_2 (n : ℕ) : ℤ := [0,1,2,3,5,6,7,8,9,10,11,13,14,15,16,17,18,19,21,22,23,24,25,26,27,29,30,31,32,33,34,35,36,38,39,40,41,42,43,44,46,47,48].getD n 0
private theorem point_1_2 : PointBox (2/32) (-1/20) (-4514779263/10000000000) (-4514779262/10000000000) := by
  have h := pointCheck_sound shifts_1_2 (2/32) (-1/20) (-4514779263/10000000000) (-4514779262/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_3 (n : ℕ) : ℤ := [0,1,2,4,5,6,7,8,10,11,12,13,14,16,17,18,19,20,22,23,24,25,27,28,29,30,31,33,34,35,36,37,39,40,41,42,43,45,46,47,48,49,51].getD n 0
private theorem point_1_3 : PointBox (3/32) (-1/20) (-2267480436/10000000000) (-2267480435/10000000000) := by
  have h := pointCheck_sound shifts_1_3 (3/32) (-1/20) (-2267480436/10000000000) (-2267480435/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_4 (n : ℕ) : ℤ := [0,1,3,4,5,6,8,9,10,11,13,14,15,16,18,19,20,22,23,24,25,27,28,29,30,32,33,34,35,37,38,39,40,42,43,44,46,47,48,49,51,52,53].getD n 0
private theorem point_1_4 : PointBox (4/32) (-1/20) (855015452/10000000000) (855015453/10000000000) := by
  have h := pointCheck_sound shifts_1_4 (4/32) (-1/20) (855015452/10000000000) (855015453/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_5 (n : ℕ) : ℤ := [0,1,3,4,5,7,8,9,11,12,13,15,16,17,18,20,21,22,24,25,26,28,29,30,32,33,34,36,37,38,40,41,42,44,45,46,47,49,50,51,53,54,55].getD n 0
private theorem point_1_5 : PointBox (5/32) (-1/20) (4839743621/10000000000) (4839743622/10000000000) := by
  have h := pointCheck_sound shifts_1_5 (5/32) (-1/20) (4839743621/10000000000) (4839743622/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_6 (n : ℕ) : ℤ := [0,1,3,4,5,7,8,10,11,12,14,15,16,18,19,20,22,23,25,26,27,29,30,31,33,34,36,37,38,40,41,42,44,45,46,48,49,51,52,53,55,56,57].getD n 0
private theorem point_1_6 : PointBox (6/32) (-1/20) (9672901463/10000000000) (9672901464/10000000000) := by
  have h := pointCheck_sound shifts_1_6 (6/32) (-1/20) (9672901463/10000000000) (9672901464/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_7 (n : ℕ) : ℤ := [0,1,3,4,6,7,8,10,11,13,14,15,17,18,20,21,23,24,25,27,28,30,31,32,34,35,37,38,39,41,42,44,45,46,48,49,51,52,53,55,56,58,59].getD n 0
private theorem point_1_7 : PointBox (7/32) (-1/20) (15329265929/10000000000) (15329265930/10000000000) := by
  have h := pointCheck_sound shifts_1_7 (7/32) (-1/20) (15329265929/10000000000) (15329265930/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_8 (n : ℕ) : ℤ := [0,1,3,4,6,7,9,10,12,13,14,16,17,19,20,22,23,25,26,27,29,30,32,33,35,36,37,39,40,42,43,45,46,48,49,50,52,53,55,56,58,59,61].getD n 0
private theorem point_1_8 : PointBox (8/32) (-1/20) (21755725417/10000000000) (21755725418/10000000000) := by
  have h := pointCheck_sound shifts_1_8 (8/32) (-1/20) (21755725417/10000000000) (21755725418/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_9 (n : ℕ) : ℤ := [0,1,3,4,6,7,9,10,12,13,15,16,18,19,21,22,24,25,26,28,29,31,32,34,35,37,38,40,41,43,44,46,47,49,50,51,53,54,56,57,59,60,62].getD n 0
private theorem point_1_9 : PointBox (9/32) (-1/20) (28850655290/10000000000) (28850655291/10000000000) := by
  have h := pointCheck_sound shifts_1_9 (9/32) (-1/20) (28850655290/10000000000) (28850655291/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_10 (n : ℕ) : ℤ := [0,1,3,4,6,7,9,10,12,13,15,16,18,19,21,22,24,25,27,28,30,31,33,34,36,37,39,40,42,43,45,46,48,49,51,52,54,55,57,58,60,61,63].getD n 0
private theorem point_1_10 : PointBox (10/32) (-1/20) (36438901668/10000000000) (36438901669/10000000000) := by
  have h := pointCheck_sound shifts_1_10 (10/32) (-1/20) (36438901668/10000000000) (36438901669/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_11 (n : ℕ) : ℤ := [0,2,3,5,6,8,9,11,12,14,15,17,18,20,21,23,24,26,27,29,30,32,33,35,36,38,39,41,42,44,45,47,49,50,52,53,55,56,58,59,61,62,64].getD n 0
private theorem point_1_11 : PointBox (11/32) (-1/20) (44243374877/10000000000) (44243374878/10000000000) := by
  have h := pointCheck_sound shifts_1_11 (11/32) (-1/20) (44243374877/10000000000) (44243374878/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_12 (n : ℕ) : ℤ := [0,2,3,5,6,8,9,11,12,14,15,17,18,20,21,23,25,26,28,29,31,32,34,35,37,38,40,41,43,44,46,48,49,51,52,54,55,57,58,60,61,63,64].getD n 0
private theorem point_1_12 : PointBox (12/32) (-1/20) (51861296377/10000000000) (51861296378/10000000000) := by
  have h := pointCheck_sound shifts_1_12 (12/32) (-1/20) (51861296377/10000000000) (51861296378/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_13 (n : ℕ) : ℤ := [0,2,3,5,6,8,9,11,12,14,15,17,19,20,22,23,25,26,28,29,31,32,34,36,37,39,40,42,43,45,46,48,49,51,53,54,56,57,59,60,62,63,65].getD n 0
private theorem point_1_13 : PointBox (13/32) (-1/20) (58762814284/10000000000) (58762814285/10000000000) := by
  have h := pointCheck_sound shifts_1_13 (13/32) (-1/20) (58762814284/10000000000) (58762814285/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_14 (n : ℕ) : ℤ := [0,2,3,5,6,8,9,11,12,14,16,17,19,20,22,23,25,26,28,30,31,33,34,36,37,39,40,42,44,45,47,48,50,51,53,54,56,58,59,61,62,64,65].getD n 0
private theorem point_1_14 : PointBox (14/32) (-1/20) (64334109909/10000000000) (64334109910/10000000000) := by
  have h := pointCheck_sound shifts_1_14 (14/32) (-1/20) (64334109909/10000000000) (64334109910/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_15 (n : ℕ) : ℤ := [0,2,3,5,6,8,9,11,13,14,16,17,19,20,22,23,25,27,28,30,31,33,34,36,38,39,41,42,44,45,47,49,50,52,53,55,56,58,60,61,63,64,66].getD n 0
private theorem point_1_15 : PointBox (15/32) (-1/20) (67976756526/10000000000) (67976756527/10000000000) := by
  have h := pointCheck_sound shifts_1_15 (15/32) (-1/20) (67976756526/10000000000) (67976756527/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

private def shifts_1_16 (n : ℕ) : ℤ := [0,2,3,5,6,8,9,11,13,14,16,17,19,20,22,24,25,27,28,30,31,33,35,36,38,39,41,42,44,46,47,49,50,52,54,55,57,58,60,61,63,65,66].getD n 0
private theorem point_1_16 : PointBox (16/32) (-1/20) (69246073540/10000000000) (69246073541/10000000000) := by
  have h := pointCheck_sound shifts_1_16 (16/32) (-1/20) (69246073540/10000000000) (69246073541/10000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  convert h using 1 <;> norm_num

open NoWanderingDomains Complex
/-- This is the exact analytic axis used in the (3,1) certificate. -/
def axis (x y : ℝ) : ℂ :=
  let t := Complex.I * Complex.exp ((axisL:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I))
  2+(Real.sqrt (3/2):ℝ)*(t-1)/(1+t)

theorem axis_coords (x y : ℝ) :
    (axis x y).re=tauRe x y ∧ (axis x y).im=tauIm x y := by
  let t := Complex.I * Complex.exp ((axisL:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I))
  have hr : t.re=axisX x y := by
    simp [t,axisX,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
    <;> ring
  have hi : t.im=axisY x y := by
    simp [t,axisY,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
    <;> ring
  change (2+(Real.sqrt (3/2):ℝ)*(t-1)/(1+t):ℂ).re=_ ∧
    (3+(Real.sqrt (3/2):ℝ)*(t-1)/(1+t):ℂ).im=_
  constructor <;>
    simp only [tauRe,tauIm,axisD,Complex.add_re,Complex.add_im,
      Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.normSq_apply,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
      Complex.natCast_re,Complex.natCast_im,hr,hi] <;> norm_num <;> ring


theorem actual_point (x y lo hi : ℝ) (h : PointBox x y lo hi) :
    lo < Real.log ‖modularLambdaH (axis x y)‖ ∧
    Real.log ‖modularLambdaH (axis x y)‖ < hi := by
  obtain ⟨hIm,hP2,hP3,hlo,hhi⟩ := h
  let τ := axis x y
  obtain ⟨hr,him⟩ := axis_coords x y
  have ht : 0<τ.im := by dsimp [τ]; rw [him]; linarith
  have hq : ‖goldbergQ τ‖≤1/2 := by
    unfold goldbergQ
    rw [Complex.norm_exp]
    have he : (((Real.pi:ℂ)*Complex.I*τ).re) = -Real.pi*τ.im := by
      simp [Complex.mul_re,Complex.mul_im]
    rw [he]
    have hv : (9/40:ℝ)≤τ.im := by dsimp [τ]; rw [him]; exact hIm.le
    have hh := mul_le_mul_of_nonpos_left hv (neg_nonpos.mpr Real.pi_pos.le)
    exact (Real.exp_le_exp.mpr hh).trans q_cutoff.le
  apply r65_actual_log_box τ lo hi ht hq
  · dsimp [τ]; rw [hr,him]; exact hP2
  · dsimp [τ]; rw [hr,him]; exact hP3
  · dsimp [τ]; rw [hr,him]; exact hlo
  · dsimp [τ]; rw [hr,him]; exact hhi

theorem actual_0_0 :
    (-21382225223/10000000000) < Real.log ‖modularLambdaH (axis (0/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (0/32) (1/20))‖ < (-21382225222/10000000000) :=
  actual_point _ _ _ _ point_0_0

theorem actual_0_1 :
    (-20632820719/10000000000) < Real.log ‖modularLambdaH (axis (1/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (1/32) (1/20))‖ < (-20632820718/10000000000) :=
  actual_point _ _ _ _ point_0_1

theorem actual_0_2 :
    (-18469122212/10000000000) < Real.log ‖modularLambdaH (axis (2/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (2/32) (1/20))‖ < (-18469122211/10000000000) :=
  actual_point _ _ _ _ point_0_2

theorem actual_0_3 :
    (-15118749701/10000000000) < Real.log ‖modularLambdaH (axis (3/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (3/32) (1/20))‖ < (-15118749700/10000000000) :=
  actual_point _ _ _ _ point_0_3

theorem actual_0_4 :
    (-10888752143/10000000000) < Real.log ‖modularLambdaH (axis (4/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (4/32) (1/20))‖ < (-10888752142/10000000000) :=
  actual_point _ _ _ _ point_0_4

theorem actual_0_5 :
    (-6095317732/10000000000) < Real.log ‖modularLambdaH (axis (5/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (5/32) (1/20))‖ < (-6095317731/10000000000) :=
  actual_point _ _ _ _ point_0_5

theorem actual_0_6 :
    (-1013557249/10000000000) < Real.log ‖modularLambdaH (axis (6/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (6/32) (1/20))‖ < (-1013557248/10000000000) :=
  actual_point _ _ _ _ point_0_6

theorem actual_0_7 :
    (4142525715/10000000000) < Real.log ‖modularLambdaH (axis (7/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (7/32) (1/20))‖ < (4142525716/10000000000) :=
  actual_point _ _ _ _ point_0_7

theorem actual_0_8 :
    (9214356121/10000000000) < Real.log ‖modularLambdaH (axis (8/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (8/32) (1/20))‖ < (9214356122/10000000000) :=
  actual_point _ _ _ _ point_0_8

theorem actual_0_9 :
    (14078821424/10000000000) < Real.log ‖modularLambdaH (axis (9/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (9/32) (1/20))‖ < (14078821425/10000000000) :=
  actual_point _ _ _ _ point_0_9

theorem actual_0_10 :
    (18626179604/10000000000) < Real.log ‖modularLambdaH (axis (10/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (10/32) (1/20))‖ < (18626179605/10000000000) :=
  actual_point _ _ _ _ point_0_10

theorem actual_0_11 :
    (22745085289/10000000000) < Real.log ‖modularLambdaH (axis (11/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (11/32) (1/20))‖ < (22745085290/10000000000) :=
  actual_point _ _ _ _ point_0_11

theorem actual_0_12 :
    (26319139767/10000000000) < Real.log ‖modularLambdaH (axis (12/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (12/32) (1/20))‖ < (26319139768/10000000000) :=
  actual_point _ _ _ _ point_0_12

theorem actual_0_13 :
    (29234052273/10000000000) < Real.log ‖modularLambdaH (axis (13/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (13/32) (1/20))‖ < (29234052274/10000000000) :=
  actual_point _ _ _ _ point_0_13

theorem actual_0_14 :
    (31390126109/10000000000) < Real.log ‖modularLambdaH (axis (14/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (14/32) (1/20))‖ < (31390126110/10000000000) :=
  actual_point _ _ _ _ point_0_14

theorem actual_0_15 :
    (32713101667/10000000000) < Real.log ‖modularLambdaH (axis (15/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (15/32) (1/20))‖ < (32713101669/10000000000) :=
  actual_point _ _ _ _ point_0_15

theorem actual_0_16 :
    (33158881660/10000000000) < Real.log ‖modularLambdaH (axis (16/32) (1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (16/32) (1/20))‖ < (33158881661/10000000000) :=
  actual_point _ _ _ _ point_0_16

theorem actual_1_0 :
    (-6326124411/10000000000) < Real.log ‖modularLambdaH (axis (0/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (0/32) (-1/20))‖ < (-6326124409/10000000000) :=
  actual_point _ _ _ _ point_1_0

theorem actual_1_1 :
    (-5871984502/10000000000) < Real.log ‖modularLambdaH (axis (1/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (1/32) (-1/20))‖ < (-5871984501/10000000000) :=
  actual_point _ _ _ _ point_1_1

theorem actual_1_2 :
    (-4514779263/10000000000) < Real.log ‖modularLambdaH (axis (2/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (2/32) (-1/20))‖ < (-4514779262/10000000000) :=
  actual_point _ _ _ _ point_1_2

theorem actual_1_3 :
    (-2267480436/10000000000) < Real.log ‖modularLambdaH (axis (3/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (3/32) (-1/20))‖ < (-2267480435/10000000000) :=
  actual_point _ _ _ _ point_1_3

theorem actual_1_4 :
    (855015452/10000000000) < Real.log ‖modularLambdaH (axis (4/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (4/32) (-1/20))‖ < (855015453/10000000000) :=
  actual_point _ _ _ _ point_1_4

theorem actual_1_5 :
    (4839743621/10000000000) < Real.log ‖modularLambdaH (axis (5/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (5/32) (-1/20))‖ < (4839743622/10000000000) :=
  actual_point _ _ _ _ point_1_5

theorem actual_1_6 :
    (9672901463/10000000000) < Real.log ‖modularLambdaH (axis (6/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (6/32) (-1/20))‖ < (9672901464/10000000000) :=
  actual_point _ _ _ _ point_1_6

theorem actual_1_7 :
    (15329265929/10000000000) < Real.log ‖modularLambdaH (axis (7/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (7/32) (-1/20))‖ < (15329265930/10000000000) :=
  actual_point _ _ _ _ point_1_7

theorem actual_1_8 :
    (21755725417/10000000000) < Real.log ‖modularLambdaH (axis (8/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (8/32) (-1/20))‖ < (21755725418/10000000000) :=
  actual_point _ _ _ _ point_1_8

theorem actual_1_9 :
    (28850655290/10000000000) < Real.log ‖modularLambdaH (axis (9/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (9/32) (-1/20))‖ < (28850655291/10000000000) :=
  actual_point _ _ _ _ point_1_9

theorem actual_1_10 :
    (36438901668/10000000000) < Real.log ‖modularLambdaH (axis (10/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (10/32) (-1/20))‖ < (36438901669/10000000000) :=
  actual_point _ _ _ _ point_1_10

theorem actual_1_11 :
    (44243374877/10000000000) < Real.log ‖modularLambdaH (axis (11/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (11/32) (-1/20))‖ < (44243374878/10000000000) :=
  actual_point _ _ _ _ point_1_11

theorem actual_1_12 :
    (51861296377/10000000000) < Real.log ‖modularLambdaH (axis (12/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (12/32) (-1/20))‖ < (51861296378/10000000000) :=
  actual_point _ _ _ _ point_1_12

theorem actual_1_13 :
    (58762814284/10000000000) < Real.log ‖modularLambdaH (axis (13/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (13/32) (-1/20))‖ < (58762814285/10000000000) :=
  actual_point _ _ _ _ point_1_13

theorem actual_1_14 :
    (64334109909/10000000000) < Real.log ‖modularLambdaH (axis (14/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (14/32) (-1/20))‖ < (64334109910/10000000000) :=
  actual_point _ _ _ _ point_1_14

theorem actual_1_15 :
    (67976756526/10000000000) < Real.log ‖modularLambdaH (axis (15/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (15/32) (-1/20))‖ < (67976756527/10000000000) :=
  actual_point _ _ _ _ point_1_15

theorem actual_1_16 :
    (69246073540/10000000000) < Real.log ‖modularLambdaH (axis (16/32) (-1/20))‖ ∧
    Real.log ‖modularLambdaH (axis (16/32) (-1/20))‖ < (69246073541/10000000000) :=
  actual_point _ _ _ _ point_1_16

end
end Goldberg.Numerics32

#print axioms Goldberg.Numerics32.q_cutoff
#print axioms Goldberg.Numerics32.axis_coords
#print axioms Goldberg.Numerics32.actual_point
#print axioms Goldberg.Numerics32.actual_0_0
#print axioms Goldberg.Numerics32.actual_0_1
#print axioms Goldberg.Numerics32.actual_0_2
#print axioms Goldberg.Numerics32.actual_0_3
#print axioms Goldberg.Numerics32.actual_0_4
#print axioms Goldberg.Numerics32.actual_0_5
#print axioms Goldberg.Numerics32.actual_0_6
#print axioms Goldberg.Numerics32.actual_0_7
#print axioms Goldberg.Numerics32.actual_0_8
#print axioms Goldberg.Numerics32.actual_0_9
#print axioms Goldberg.Numerics32.actual_0_10
#print axioms Goldberg.Numerics32.actual_0_11
#print axioms Goldberg.Numerics32.actual_0_12
#print axioms Goldberg.Numerics32.actual_0_13
#print axioms Goldberg.Numerics32.actual_0_14
#print axioms Goldberg.Numerics32.actual_0_15
#print axioms Goldberg.Numerics32.actual_0_16
#print axioms Goldberg.Numerics32.actual_1_0
#print axioms Goldberg.Numerics32.actual_1_1
#print axioms Goldberg.Numerics32.actual_1_2
#print axioms Goldberg.Numerics32.actual_1_3
#print axioms Goldberg.Numerics32.actual_1_4
#print axioms Goldberg.Numerics32.actual_1_5
#print axioms Goldberg.Numerics32.actual_1_6
#print axioms Goldberg.Numerics32.actual_1_7
#print axioms Goldberg.Numerics32.actual_1_8
#print axioms Goldberg.Numerics32.actual_1_9
#print axioms Goldberg.Numerics32.actual_1_10
#print axioms Goldberg.Numerics32.actual_1_11
#print axioms Goldberg.Numerics32.actual_1_12
#print axioms Goldberg.Numerics32.actual_1_13
#print axioms Goldberg.Numerics32.actual_1_14
#print axioms Goldberg.Numerics32.actual_1_15
#print axioms Goldberg.Numerics32.actual_1_16
