import Mathlib

/- Exact arithmetic only. Not compiled in this environment.
   No analytic or topological statements are claimed formalized. -/
namespace GoldbergR5

def lowerAtan (x : ℚ) : ℚ := x - x^3/3 + x^5/5 - x^7/7
def upperAtan (x : ℚ) : ℚ := x - x^3/3 + x^5/5

def exponentBound : ℚ :=
  let p0 : ℚ := 314159265358979/10^14
  let p1 : ℚ := 314159265358980/10^14
  let l : ℚ := 458486/100000
  let y : ℚ := 1/9
  let a : ℚ := 5/6
  let x := l/(8*p1-10*y)
  2*p1^2/l - 2*p0*lowerAtan x/l +
    40*p1*(upperAtan (a*y)-a*y/(1+(a*y)^2))/(a*l^2)

example : exponentBound < (405061/100000 : ℚ) := by
  norm_num [exponentBound, lowerAtan, upperAtan]
example : (1 : ℚ) - (26/1000 : ℚ)^6 > (999999/1000000 : ℚ)^2 := by norm_num
example : (158739/100000 : ℚ)^3 < (1999999/1000000 : ℚ)^2 := by norm_num
example : (14142/10000 : ℚ)^4 < (1999999/1000000 : ℚ)^2 := by norm_num
example : (13195/10000 : ℚ)^5 < (1999999/1000000 : ℚ)^2 := by norm_num

abbrev Mat := ℤ × ℤ × ℤ × ℤ
def mul (x y : Mat) : Mat :=
  (x.1*y.1+x.2.1*y.2.2.1, x.1*y.2.1+x.2.1*y.2.2.2,
   x.2.2.1*y.1+x.2.2.2*y.2.2.1, x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
def A : Mat := (1,2,0,1)
def B : Mat := (1,0,-2,1)
def tr (x : Mat) : ℤ := x.1+x.2.2.2
example : tr (mul (mul (mul A A) A) (mul B B)) = -22 := by decide
example : tr (mul (mul (mul (mul A A) B) A) B) = 10 := by decide
end GoldbergR5
