import Goldberg.R21Round

namespace Goldberg
namespace WordCertificate

inductive Letter where
  | A | Ai | B | Bi
  deriving DecidableEq, Repr

open Letter

def inverse : Letter → Letter
  | A => Ai
  | Ai => A
  | B => Bi
  | Bi => B

def weightA : Letter → ℤ
  | A => 1
  | Ai => -1
  | _ => 0

def weightB : Letter → ℤ
  | B => 1
  | Bi => -1
  | _ => 0

def countA (w : List Letter) : ℤ := (w.map weightA).sum
def countB (w : List Letter) : ℤ := (w.map weightB).sum

structure Mat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

def identity : Mat := ⟨1,0,0,1⟩

def mul (X Y : Mat) : Mat :=
  ⟨X.a*Y.a+X.b*Y.c, X.a*Y.b+X.b*Y.d,
   X.c*Y.a+X.d*Y.c, X.c*Y.b+X.d*Y.d⟩

def matrix : Letter → Mat
  | A => ⟨1,2,0,1⟩
  | Ai => ⟨1,-2,0,1⟩
  | B => ⟨1,0,-2,1⟩
  | Bi => ⟨1,0,2,1⟩

def wordMatrix (w : List Letter) : Mat :=
  w.foldl (fun X l => mul X (matrix l)) identity

def trace (w : List Letter) : ℤ :=
  (wordMatrix w).a+(wordMatrix w).d

/-- Adjacent letters, including the last and first, are not inverses. -/
def cyclicReduced (w : List Letter) : Bool :=
  (w.zip (w.drop 1 ++ w.take 1)).all (fun p => decide (inverse p.1 ≠ p.2))

def cyclicRotation (w v : List Letter) : Bool :=
  (List.range w.length).any (fun i => decide (w.drop i ++ w.take i = v))

/-- The five possible positive ordered abelianizations, with a specific
cyclic representative and its signed trace in the fixed matrix convention. -/
def Case (w : List Letter) : Prop :=
  (countA w = 2 ∧ countB w = 1 ∧ trace w = -6 ∧ cyclicRotation w [A,A,B] = true) ∨
  (countA w = 3 ∧ countB w = 1 ∧ trace w = -10 ∧ cyclicRotation w [A,A,A,B] = true) ∨
  (countA w = 3 ∧ countB w = 2 ∧ trace w = 10 ∧ cyclicRotation w [A,A,B,A,B] = true) ∨
  (countA w = 4 ∧ countB w = 1 ∧ trace w = -14 ∧ cyclicRotation w [A,A,A,A,B] = true) ∨
  (countA w = 4 ∧ countB w = 3 ∧ trace w = -14 ∧ cyclicRotation w [A,A,B,A,B,A,B] = true)

instance (w : List Letter) : Decidable (Case w) := by
  unfold Case
  infer_instance

def wordOK (w : List Letter) : Bool :=
  if cyclicReduced w = true ∧ 0 < countB w ∧ countB w < countA w ∧
      (trace w).natAbs ≤ 14 then decide (Case w) else true

/-- Recursion traverses every prefix of the full four-letter tree. -/
def checkTree : ℕ → List Letter → Bool
  | 0, p => wordOK p
  | n+1, p => wordOK p &&
      (checkTree n (p++[A]) &&
      (checkTree n (p++[Ai]) &&
      (checkTree n (p++[B]) && checkTree n (p++[Bi]))))

theorem checkTree_sound (n : ℕ) (p w : List Letter)
    (h : checkTree n p = true) (hw : w.length ≤ n) :
    wordOK (p++w) = true := by
  induction n generalizing p w with
  | zero =>
    cases w with
    | nil => simpa [checkTree] using h
    | cons l w => simp at hw
  | succ n ih =>
    have hsplit : wordOK p = true ∧
        checkTree n (p++[A]) = true ∧
        checkTree n (p++[Ai]) = true ∧
        checkTree n (p++[B]) = true ∧
        checkTree n (p++[Bi]) = true := by
      simpa only [checkTree, Bool.and_eq_true] using h
    cases w with
    | nil => simpa using hsplit.1
    | cons l w =>
      have hw' : w.length ≤ n := by simpa using hw
      cases l with
      | A => simpa [List.append_assoc] using ih (p++[A]) w hsplit.2.1 hw'
      | Ai => simpa [List.append_assoc] using ih (p++[Ai]) w hsplit.2.2.1 hw'
      | B => simpa [List.append_assoc] using ih (p++[B]) w hsplit.2.2.2.1 hw'
      | Bi => simpa [List.append_assoc] using ih (p++[Bi]) w hsplit.2.2.2.2 hw'

/-- The finite computation is checked by reduction, not native_decide. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_small_words_checked : checkTree 7 [] = true := by decide

theorem classify (w : List Letter) (hlen : w.length ≤ 7)
    (hred : cyclicReduced w = true) (hpos : 0 < countB w)
    (horder : countB w < countA w) (htrace : (trace w).natAbs ≤ 14) :
    Case w := by
  have h := checkTree_sound 7 [] w all_small_words_checked hlen
  have h' : decide (Case w) = true := by
    simpa [wordOK,hred,hpos,horder,htrace] using h
  exact of_decide_eq_true h'

end WordCertificate

/-- The bridge from a bounded word witness to the five multiplicity
profiles. Existence of the word witness is still analytic. -/
theorem r22_profiles_of_word (c : Configuration)
    (w : List WordCertificate.Letter)
    (hlen : w.length ≤ 7) (hred : WordCertificate.cyclicReduced w = true)
    (htrace : (WordCertificate.trace w).natAbs ≤ 14)
    (hA : WordCertificate.countA w = (c.m:ℤ))
    (hB : WordCertificate.countB w = (c.n:ℤ)) :
    FiveProfiles c := by
  have hn := c.normalized
  have hpos : 0 < WordCertificate.countB w := by rw [hB]; omega
  have horder : WordCertificate.countB w < WordCertificate.countA w := by
    rw [hA,hB]; omega
  have h := WordCertificate.classify w hlen hred hpos horder htrace
  unfold WordCertificate.Case at h
  rw [hA,hB] at h
  unfold FiveProfiles
  omega

end Goldberg

#print axioms Goldberg.WordCertificate.all_small_words_checked
#print axioms Goldberg.WordCertificate.classify
#print axioms Goldberg.r22_profiles_of_word
