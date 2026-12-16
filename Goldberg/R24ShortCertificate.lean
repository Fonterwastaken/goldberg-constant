import Goldberg.R22Words

namespace Goldberg
namespace ShortG1

/-- All entries represent outward-rounded upper bounds at scale 10^9.
The external analytic coefficient-enclosure obligations are specified
in research/G1/SHORT_CERTIFICATE.md. -/
def S : ℕ := 1000000000

def ceilDiv (a d : ℕ) : ℕ := (a+d-1)/d

theorem ceilDiv_sound (a d : ℕ) (hd : 0<d) :
    a ≤ d*ceilDiv a d := by
  unfold ceilDiv
  have hm := Nat.mod_add_div (a+d-1) d
  have hl := Nat.mod_lt (a+d-1) hd
  omega

def jweight : List ℕ := [159688000,51000515,12216256,2601053,519197,99492]

def boxU : List (List ℕ) :=
  [[15718875,98450550,620751027,0,169933730,24672646,3929963],
   [11789238,73857915,470478595,0,320206162,49265280,7859601],
   [7859601,49265280,320206162,0,470478595,73857915,11789238],
   [3929963,24672646,169933730,0,620751027,98450550,15718875]]

def boxA : List (List ℕ) :=
  [[27553,773583,25234434,541967504,0,2304819607,456374060,59497361,9011725],
   [189833,3289807,66237312,878067316,0,1422598596,173864864,13990525,1307946],
   [1307946,13990525,173864864,1422598596,0,878067316,66237312,3289807,189833],
   [9011725,59497361,456374060,2304819607,0,541967504,25234434,773583,27553]]

def getV (v : List ℕ) (j : ℤ) : ℕ :=
  if j+24<0 then 0 else v.getD (j+24).toNat 0

def initial : List ℕ := (List.range 49).map (fun i => if i=24 then S else 0)

def next (u v : List ℕ) (k : ℕ) : List ℕ :=
  (List.range 49).map fun (j : ℕ) =>
    ceilDiv (((List.range 7).map fun n =>
      u.getD n 0 * getV v ((j:ℤ)-24-((n:ℤ)-3))).sum) (S*k)

def coeff (a v : List ℕ) (k j : ℕ) : ℕ :=
  (if k=1 then 2*getV v (j:ℤ) else 0)+
  (((List.range 9).map fun n =>
    ceilDiv (a.getD n 0 * ((n:ℤ)-4).natAbs^k * getV v ((j:ℤ)-((n:ℤ)-4))) S).sum)

def base (a : List ℕ) : ℕ :=
  77000000+((List.range 4).map fun j =>
    ceilDiv (a.getD (j+5) 0*jweight.getD j 0) S).sum

def upper (u a : List ℕ) : ℕ :=
  ((List.range 8).foldl (fun st k =>
    let v := next u st.1 (k+1)
    let add := ((List.range 6).map fun j =>
      ceilDiv (coeff a v (k+1) (j+1)*jweight.getD j 0) S).sum
    (v,st.2+add)) (initial,base a)).2

-- These four computations use ordinary kernel reduction.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem short_box0 : upper (boxU.getD 0 []) (boxA.getD 0 [])=789012631 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem short_box1 : upper (boxU.getD 1 []) (boxA.getD 1 [])=567624175 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem short_box2 : upper (boxU.getD 2 []) (boxA.getD 2 [])=512904158 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem short_box3 : upper (boxU.getD 3 []) (boxA.getD 3 [])=624940943 := by decide

theorem four_box_gap (i : Fin 4) :
    upper (boxU.getD i.val []) (boxA.getD i.val []) < 800000000 := by
  fin_cases i
  · rw [short_box0]; decide
  · rw [short_box1]; decide
  · rw [short_box2]; decide
  · rw [short_box3]; decide

/-- The arithmetic output implies the desired contradiction once the
analytic series majorization has been proved in the actual model. -/
theorem short_gap_of_majorization (x : ℝ) (i : Fin 4)
    (hx : x ≤ (upper (boxU.getD i.val []) (boxA.getD i.val []):ℝ)/10^9) :
    x < (4/5:ℝ) := by
  have h : (upper (boxU.getD i.val []) (boxA.getD i.val []):ℝ)<800000000 := by
    exact_mod_cast four_box_gap i
  linarith

end ShortG1
end Goldberg
#print axioms Goldberg.ShortG1.ceilDiv_sound
#print axioms Goldberg.ShortG1.short_box0
#print axioms Goldberg.ShortG1.short_box1
#print axioms Goldberg.ShortG1.short_box2
#print axioms Goldberg.ShortG1.short_box3
#print axioms Goldberg.ShortG1.four_box_gap
#print axioms Goldberg.ShortG1.short_gap_of_majorization
