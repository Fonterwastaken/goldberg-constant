import Goldberg.Problem1bRadius

/- Exact release statements, not assumed results. The actual modular profile is
   specified by its classical logarithmic series. No proof placeholders here. -/
namespace Goldberg1bRelease
open Goldberg1b Goldberg1bRadius
open Filter Set
open scoped Topology BigOperators

def SharpLimit : Prop :=
  ∀ e : ℝ, 0 < e → ∃ R : ℝ, R < 1 ∧ ∀ r : ℝ, R < r → r < 1 →
    |(1-r)*Real.log (M r)-Real.pi^2| < e

noncomputable def B (q : ℂ) : ℂ :=
  Complex.exp (-16 * ∑' k : ℕ,
    q^(2*k+1) / (((2*k+1 : ℕ) : ℂ)*(1-q^(2*(2*k+1)))))

def locallyUniform (F : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ e : ℝ, 0 < e →
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K, ‖F n z-g z‖ < e

def eventuallyInDisk (Z : ℕ → ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U →
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K, Z n z ∈ Goldberg1b.disk

structure ExtremeSequence where
  f : ℕ → ℂ → ℂ
  r : ℕ → ℝ
  a : ℕ → ℂ
  b : ℕ → ℂ
  admissible : ∀ n, RadiusClass (r n) (f n)
  r_lt_one : ∀ n, r n < 1
  r_limit : Tendsto r atTop (𝓝 1)
  a_mem : ∀ n, a n ∈ Goldberg1b.disk
  b_mem : ∀ n, b n ∈ Goldberg1b.disk
  a_one : ∀ n, f n (a n) = 1
  b_one : ∀ n, f n (b n) = 1
  exhaust : ∀ n z, z ∈ Goldberg1b.disk → f n z = 1 → z = a n ∨ z = b n
  ordered : ∀ n, ‖a n‖ ≤ ‖b n‖
  rotated : ∀ n, b n = (‖b n‖ : ℂ)
  optimal : Tendsto (fun n => (1-r n)*Real.log ‖deriv (f n) 0‖) atTop (𝓝 (Real.pi^2))

noncomputable def ExtremeSequence.L (S : ExtremeSequence) (n : ℕ) : ℝ :=
  Real.log ‖deriv (S.f n) 0‖

noncomputable def ExtremeSequence.delta (S : ExtremeSequence) (n : ℕ) : ℝ :=
  1-‖S.b n‖

def LogFactor (S : ExtremeSequence) (H : ℕ → ℂ → ℂ) : Prop :=
  (∀ n, DifferentiableOn ℂ (H n) Goldberg1b.disk) ∧
  (∀ n z, z ∈ Goldberg1b.disk →
    S.f n z = z * Complex.exp (H n z)) ∧
  (∀ n, Complex.exp (H n 0) = deriv (S.f n) 0)

noncomputable def normalizedLog (S : ExtremeSequence) (H : ℕ → ℂ → ℂ)
    (n : ℕ) (z : ℂ) : ℂ :=
  (H n z-((H n 0).im : ℂ)*Complex.I)/(S.L n : ℂ)

def rightHalfPlane : Set ℂ := {w | 0 < w.re}

def Rigidity : Prop :=
  ∀ S : ExtremeSequence,
    Tendsto (fun n => S.delta n/(1-S.r n)) atTop (𝓝 1) ∧
    Tendsto (fun n => S.a n * deriv (S.f n) 0) atTop (𝓝 1) ∧
    eventuallyInDisk (fun n w => S.a n*w) Set.univ ∧
    locallyUniform (fun n w => S.f n (S.a n*w)) id Set.univ ∧
    (∃ H : ℕ → ℂ → ℂ, LogFactor S H ∧
      locallyUniform (normalizedLog S H) (fun z => (1-z)/(1+z)) Goldberg1b.disk) ∧
    eventuallyInDisk (fun n w => 1-(S.delta n : ℂ)*w) rightHalfPlane ∧
    locallyUniform (fun n w => S.f n (1-(S.delta n : ℂ)*w))
      (fun w => B ((1-w)/(1+w))) rightHalfPlane

def CriticalRigidity : Prop :=
  ∀ S : ExtremeSequence, ∃ c : ℕ → ℂ,
    (∀ R : ℝ, 0 < R → R < 1 →
      ∃ N : ℕ, ∀ n ≥ N,
        ‖c n‖ ≤ R ∧ deriv (S.f n) (c n) = 0 ∧
        deriv (deriv (S.f n)) (c n) ≠ 0 ∧
        ∀ z : ℂ, ‖z‖ ≤ R → deriv (S.f n) z = 0 → z = c n) ∧
    Tendsto (fun n => (S.L n : ℂ)*c n) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => (S.L n : ℂ)*S.f n (c n)/deriv (S.f n) 0)
      atTop (𝓝 (1/(2*Complex.exp 1))) ∧
    eventuallyInDisk (fun n w => w/(S.L n : ℂ)) Set.univ ∧
    locallyUniform (fun n w => (S.L n : ℂ)*S.f n (w/(S.L n : ℂ))/deriv (S.f n) 0)
      (fun w => w*Complex.exp (-2*w)) Set.univ ∧
    Tendsto (fun n => S.a n*deriv (S.f n) (S.a n)) atTop (𝓝 1) ∧
    Tendsto (fun n => (S.delta n : ℂ)*deriv (S.f n) (S.b n)) atTop (𝓝 (-8))

end Goldberg1bRelease
