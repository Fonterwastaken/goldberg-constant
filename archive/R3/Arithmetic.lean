import Mathlib

/- Rational checks for R3 only. Not a formalization of hyperbolic geometry.
   Not compiled in the environment where authored. -/
namespace GoldbergR3

example : (1 : ℚ) - (26/1000 : ℚ)^4 > (99/100 : ℚ)^2 := by norm_num
example : (158/100 : ℚ)^3 < (199/100 : ℚ)^2 := by norm_num
example : (141/100 : ℚ)^4 < (199/100 : ℚ)^2 := by norm_num
example : (1316/1000 : ℚ)^5 < (199/100 : ℚ)^2 := by norm_num
example : (6/5 : ℚ)^7 < (199/100 : ℚ)^2 := by norm_num
example : (6/5 : ℚ) * (11/500 : ℚ) > (26/1000 : ℚ) := by norm_num

def exponentBound (l q : ℚ) : ℚ :=
  2 * (31416/10000 : ℚ)^2 / l -
    1/(q-1) * (1 - (l/(2*(31415/10000 : ℚ)*(q-1)))^2/3)

example : exponentBound (35254/10000) 3 < (51123/10000 : ℚ) := by
  norm_num [exponentBound]
example : exponentBound (45848/10000) 4 < (39787/10000 : ℚ) := by
  norm_num [exponentBound]
example : exponentBound (45848/10000) 5 < (40582/10000 : ℚ) := by
  norm_num [exponentBound]
end GoldbergR3
