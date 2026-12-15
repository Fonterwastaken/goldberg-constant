import Mathlib

/-! R2 arithmetic kernel, UNCOMPILED. No analytic assumptions are claimed
formalized here. The accompanying proof treats monodromy and descent. -/
namespace GoldbergR2

-- A positive primitive parabolic is I + 2 v (-v₂,v₁).
def det2 (a b c d : ℤ) : ℤ := a*d-b*c

def par (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1-2*a*b, 2*a*a; -2*b*b, 1+2*a*b]

def S (x y z : ℤ) : ℤ := x*x+y*y+z*z-2*x*y*z

def tr (x y z : ℤ) : ℤ := 2-4*S x y z

-- The matrix identity, written in coordinates so it does not depend on
-- matrix simplification lemmas or a particular choice of notation.
theorem triple_trace (a b c d e f : ℤ) :
    ((1-2*a*b)*(1-2*c*d)+2*a*a*(-2*d*d))*(1-2*e*f) +
    ((1-2*a*b)*(2*c*c)+2*a*a*(1+2*c*d))*(-2*f*f) +
    ((-2*b*b)*(1-2*c*d)+(1+2*a*b)*(-2*d*d))*(2*e*e) +
    ((-2*b*b)*(2*c*c)+(1+2*a*b)*(1+2*c*d))*(1+2*e*f) =
      tr (det2 a b c d) (det2 c d e f) (det2 e f a b) := by
  unfold tr S det2
  ring

lemma consecutive_even (a : ℤ) : ∃ k : ℤ, a*(a+1)=2*k := by
  obtain ⟨q,hq⟩ : ∃ q : ℤ, a=2*q ∨ a=2*q+1 := ⟨a/2, by omega⟩
  rcases hq with h | h
  · refine ⟨q*(2*q+1), ?_⟩
    rw [h]
    ring
  · refine ⟨(2*q+1)*(q+1), ?_⟩
    rw [h]
    ring

theorem S_congruence (a b c : ℤ) : ∃ k : ℤ, S (2*a+1) (2*b+1) (2*c)=2+8*k := by
  obtain ⟨u,hu⟩ := consecutive_even a
  obtain ⟨v,hv⟩ := consecutive_even b
  obtain ⟨w,hw⟩ := consecutive_even (c-1)
  have he : c*(c-1)=2*w := by nlinarith [hw]
  refine ⟨u+v+w-c*(2*a*b+a+b), ?_⟩
  calc
    S (2*a+1) (2*b+1) (2*c) =
      2+4*(a*(a+1)+b*(b+1)+c*(c-1)-2*c*(2*a*b+a+b)) := by unfold S; ring
    _ = _ := by rw [hu,hv,he]; ring

theorem small_trace (a b c : ℤ)
    (lo : -26 < tr (2*a+1) (2*b+1) (2*c))
    (hi : tr (2*a+1) (2*b+1) (2*c) < 26) :
    tr (2*a+1) (2*b+1) (2*c) = -6 := by
  obtain ⟨k,hk⟩ := S_congruence a b c
  unfold tr at *
  rw [hk] at *
  omega

theorem vieta (x y z : ℤ) : S x y (2*x*y-z) = S x y z := by
  unfold S
  ring

end GoldbergR2
#print axioms GoldbergR2.triple_trace
#print axioms GoldbergR2.small_trace
#print axioms GoldbergR2.vieta
