import LeanCert.Tactic

/-! R55B: concrete scalar point inequalities. The exact same Mathlib
revision is used by the upstream modular-function bridge. No native
certificate fallback is permitted. -/
namespace Goldberg.Numerics31
noncomputable section

set_option leancert.trust "kernel"
set_option maxHeartbeats 0
set_option maxRecDepth 8192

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

theorem q_cutoff : Real.exp (-Real.pi*(39/100)) < (3/10:ℝ) := by
  interval_decide 32 (trust := kernel)

theorem point_0_0 : PointBox (0/20) (1/20) (-69247/10000) (-69246/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_0_1 : PointBox (1/20) (1/20) (-66053/10000) (-66052/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_0_2 : PointBox (2/20) (1/20) (-57469/10000) (-57468/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_0_3 : PointBox (3/20) (1/20) (-45798/10000) (-45797/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_0_4 : PointBox (4/20) (1/20) (-33360/10000) (-33359/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_0_5 : PointBox (5/20) (1/20) (-21756/10000) (-21755/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_0_6 : PointBox (6/20) (1/20) (-11839/10000) (-11838/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_0_7 : PointBox (7/20) (1/20) (-3975/10000) (-3974/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_0_8 : PointBox (8/20) (1/20) (1712/10000) (1713/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_0_9 : PointBox (9/20) (1/20) (5165/10000) (5166/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_0_10 : PointBox (10/20) (1/20) (6326/10000) (6327/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_1_0 : PointBox (0/20) (-1/20) (-33159/10000) (-33158/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_1_1 : PointBox (1/20) (-1/20) (-32023/10000) (-32022/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_1_2 : PointBox (2/20) (-1/20) (-28709/10000) (-28708/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_1_3 : PointBox (3/20) (-1/20) (-23508/10000) (-23507/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_1_4 : PointBox (4/20) (-1/20) (-16853/10000) (-16852/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_1_5 : PointBox (5/20) (-1/20) (-9215/10000) (-9214/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_1_6 : PointBox (6/20) (-1/20) (-1050/10000) (-1049/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_1_7 : PointBox (7/20) (-1/20) (7085/10000) (7086/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_1_8 : PointBox (8/20) (-1/20) (14332/10000) (14333/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_1_9 : PointBox (9/20) (-1/20) (19492/10000) (19493/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

theorem point_1_10 : PointBox (10/20) (-1/20) (21382/10000) (21383/10000) := by
  unfold PointBox
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [lower,upper,p2sq,p3sq,qr,qi,tauRe,tauIm,axisD,axisX,axisY,axisL,err] <;>
    interval_decide 40 (trust := kernel)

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
