import Goldberg.R88G1Table

namespace Goldberg.ShortG1

/-- R100 checks the exact rational quadratic majorant directly,
without the old eight-step recurrence. -/
def r100_R : ℚ := 159688/1000000
def r100_U : ℚ := 76/100
def r100_J : List ℤ := [-3,-2,-1,0,1,2,3]
def r100_T : List ℤ := [-3,-2,-1,1,2,3]
def r100_w (j : ℤ) : ℚ :=
  if 0<j then (j:ℚ)*r100_R^j.toNat else 0
def r100_u (i : ℕ) (j : ℤ) : ℚ :=
  ((boxU.getD i []).getD (j+3).toNat 0:ℚ)/10^9
def r100_a (i : ℕ) (n : ℤ) : ℚ :=
  ((r88_boxA.getD i []).getD (n+4).toNat 0:ℚ)/10^9
def r100_expUpper (x : ℚ) : ℚ :=
  ((List.range 13).map (fun k => x^k/(k.factorial:ℚ))).sum+
    x^13/((Nat.factorial 13:ℚ)*(1-x/14))
def r100_eta (i : ℕ) : ℚ :=
  443/1000+(3/1000)*(2+2*(233/10))+
    (r100_a i (-4)+r100_a i 4)*r100_expUpper (4*r100_U)+
    (r100_T.map (fun n =>
      let x : ℚ := (n.natAbs:ℚ)*r100_U
      r100_a i n*(r100_expUpper x-1-x-x^2/2))).sum
def r100_base (i : ℕ) : ℚ :=
  2*(r100_J.map (fun j => r100_u i j*r100_w j)).sum+
    (r100_T.map (fun n => r100_a i n*r100_w n)).sum
def r100_lin (i : ℕ) : ℚ :=
  (r100_T.map (fun n => (r100_J.map (fun j =>
    r100_a i n*(n.natAbs:ℚ)*r100_u i j*r100_w (n+j))).sum)).sum
def r100_quad (i : ℕ) : ℚ :=
  (r100_T.map (fun n => (r100_J.map (fun j => (r100_J.map (fun k =>
    r100_a i n*(n:ℚ)^2*r100_u i j*r100_u i k*r100_w (n+j+k)/2)).sum)).sum)).sum
def r100_cap (i : ℕ) : ℚ :=
  r100_base i+r100_lin i+r100_quad i+r100_R/(1-r100_R^2)*r100_eta i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r100_box0 : r100_cap 0 < 929/1000 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r100_box1 : r100_cap 1 < 645/1000 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r100_box2 : r100_cap 2 < 593/1000 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r100_box3 : r100_cap 3 < 748/1000 := by decide

theorem r100_all_boxes (i : Fin 4) : r100_cap i.val < 94/100 := by
  fin_cases i
  · exact r100_box0.trans (by decide)
  · exact r100_box1.trans (by decide)
  · exact r100_box2.trans (by decide)
  · exact r100_box3.trans (by decide)

end Goldberg.ShortG1

#print axioms Goldberg.ShortG1.r100_box0
#print axioms Goldberg.ShortG1.r100_box1
#print axioms Goldberg.ShortG1.r100_box2
#print axioms Goldberg.ShortG1.r100_box3
#print axioms Goldberg.ShortG1.r100_all_boxes
