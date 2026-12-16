import Goldberg.R22Words

namespace Goldberg.WordCertificate
open Letter

theorem r77_mul_assoc (X Y Z : Mat) :
    mul (mul X Y) Z=mul X (mul Y Z) := by
  cases X <;> cases Y <;> cases Z <;> simp only [mul,Mat.mk.injEq] <;> constructor <;> try ring
  all_goals repeat' constructor <;> ring

theorem r77_mul_identity (X : Mat) : mul X identity=X := by
  cases X
  simp [mul,identity]

theorem r77_identity_mul (X : Mat) : mul identity X=X := by
  cases X
  simp [mul,identity]

def det (X : Mat) : ℤ := X.a*X.d-X.b*X.c
def adj (X : Mat) : Mat := ⟨X.d,-X.b,-X.c,X.a⟩
def neg (X : Mat) : Mat := ⟨-X.a,-X.b,-X.c,-X.d⟩

theorem r77_det_mul (X Y : Mat) : det (mul X Y)=det X*det Y := by
  unfold det mul
  ring

theorem r77_mul_adj (X : Mat) (h : det X=1) : mul X (adj X)=identity := by
  have hh : X.a*X.d-X.b*X.c=1 := h
  cases X
  simp only [mul,adj,identity,Mat.mk.injEq] at *
  constructor
  · linarith only [hh]
  constructor
  · ring
  constructor
  · ring
  · linarith only [hh]

theorem r77_adj_mul (X : Mat) (h : det X=1) : mul (adj X) X=identity := by
  have hh : X.a*X.d-X.b*X.c=1 := h
  cases X
  simp only [mul,adj,identity,Mat.mk.injEq] at *
  constructor
  · linarith only [hh]
  constructor
  · ring
  constructor
  · ring
  · linarith only [hh]

private theorem fold_mul (w : List Letter) (X Y : Mat) :
    w.foldl (fun Z l => mul Z (matrix l)) (mul X Y)=
      mul X (w.foldl (fun Z l => mul Z (matrix l)) Y) := by
  induction w generalizing Y with
  | nil => rfl
  | cons l w ih =>
    simp only [List.foldl_cons]
    rw [r77_mul_assoc,ih]

theorem r77_wordMatrix_append (p q : List Letter) :
    wordMatrix (p++q)=mul (wordMatrix p) (wordMatrix q) := by
  unfold wordMatrix
  rw [List.foldl_append]
  have h := fold_mul q (List.foldl (fun X l => mul X (matrix l)) identity p) identity
  rwa [r77_mul_identity] at h

theorem r77_wordMatrix_det (w : List Letter) : det (wordMatrix w)=1 := by
  induction w with
  | nil => decide
  | cons l w ih =>
    change det (wordMatrix ([l]++w))=1
    rw [r77_wordMatrix_append,r77_det_mul,ih,mul_one]
    cases l <;> decide

/-- Cyclic rotation is implemented by an explicit determinant-one
matrix conjugacy, rather than only equality of traces. -/
theorem r77_rotation_conjugacy (p q : List Letter) :
    wordMatrix (p++q)=
      mul (mul (wordMatrix p) (wordMatrix (q++p))) (adj (wordMatrix p)) := by
  rw [r77_wordMatrix_append p q,r77_wordMatrix_append q p,
    r77_mul_assoc,r77_mul_assoc,r77_mul_adj _ (r77_wordMatrix_det p),r77_mul_identity]

/-- At the strict trace cutoff there are exactly three oriented
cyclic words, including the actual signed deck representatives.
The passage from a holomorphic lift to such a word is external. -/
theorem r77_three_words (w : List Letter) (hlen : w.length≤7)
    (hred : cyclicReduced w=true) (hp : 0<countB w)
    (ho : countB w<countA w) (ht : (trace w).natAbs≤10) :
    cyclicRotation w [A,A,B]=true ∨
    cyclicRotation w [A,A,A,B]=true ∨
    cyclicRotation w [A,A,B,A,B]=true := by
  have h := classify w hlen hred hp ho (by omega)
  rcases h with h | h | h | h | h
  · exact Or.inl h.2.2.2
  · exact Or.inr (Or.inl h.2.2.2)
  · exact Or.inr (Or.inr h.2.2.2)
  · rw [h.2.2.1] at ht
    norm_num at ht
  · rw [h.2.2.1] at ht
    norm_num at ht

theorem r77_fixed_matrices :
    neg (wordMatrix [A,A,B])=⟨7,-4,2,-1⟩ ∧
    neg (wordMatrix [A,A,A,B])=⟨11,-6,2,-1⟩ ∧
    wordMatrix [A,A,B,A,B]=⟨13,-10,4,-3⟩ := by decide

end Goldberg.WordCertificate

#print axioms Goldberg.WordCertificate.r77_mul_assoc
#print axioms Goldberg.WordCertificate.r77_mul_identity
#print axioms Goldberg.WordCertificate.r77_identity_mul
#print axioms Goldberg.WordCertificate.r77_det_mul
#print axioms Goldberg.WordCertificate.r77_mul_adj
#print axioms Goldberg.WordCertificate.r77_adj_mul
#print axioms Goldberg.WordCertificate.r77_wordMatrix_append
#print axioms Goldberg.WordCertificate.r77_wordMatrix_det
#print axioms Goldberg.WordCertificate.r77_rotation_conjugacy
#print axioms Goldberg.WordCertificate.r77_three_words
#print axioms Goldberg.WordCertificate.r77_fixed_matrices
