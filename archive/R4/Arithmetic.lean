import Mathlib

/- Arithmetic only; uncompiled. This is NOT a formalization of the
   hyperbolic cusp-tail theorem, Rouche, or the Goldberg conjecture. -/
namespace GoldbergR4

def lowerAtan (x : ℚ) : ℚ := x - x^3/3 + x^5/5 - x^7/7
def upperAtan (x : ℚ) : ℚ := x - x^3/3 + x^5/5

def exponentBound (l q y : ℚ) : ℚ :=
  let p0 : ℚ := 314159/100000
  let p1 : ℚ := 314160/100000
  let x := l / (2*p1*(q-1)-2*q*y)
  2*p1^2/l - 2*p0*lowerAtan x/l +
    8*p1*q*(upperAtan y-y/(1+y^2))/l^2

example : exponentBound (352549/100000) 3 (1/7) < (5090/1000 : ℚ) := by
  norm_num [exponentBound, lowerAtan, upperAtan]
example : exponentBound (458486/100000) 5 (1/11) < (4053/1000 : ℚ) := by
  norm_num [exponentBound, lowerAtan, upperAtan]
example : (1 : ℚ) - (26/1000 : ℚ)^6 > (9999/10000 : ℚ)^2 := by norm_num
example : (1587/1000 : ℚ)^3 < (19999/10000 : ℚ)^2 := by norm_num
example : (1319/1000 : ℚ)^5 < (19999/10000 : ℚ)^2 := by norm_num
example : (9/400 : ℚ)/(9/10) = 1/40 := by norm_num
end GoldbergR4
