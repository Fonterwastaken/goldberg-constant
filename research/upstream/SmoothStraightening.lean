import NoWanderingDomains.QC.MRMT.SmoothCase.Solution
import NoWanderingDomains.Analysis.Sobolev.Wirtinger

namespace NoWanderingDomains
open Complex Set
open scoped ComplexConjugate
noncomputable section

/-- Pointwise smooth straightening. The map G after coordinate change
need not be injective. The actual Beltrami equation for both maps
and the existing Wirtinger chain rule suffice. -/
theorem r59_smooth_cancel (F G : ℂ → ℂ) (z μ : ℂ)
    (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G (F z))
    (hμ : ‖μ‖<1) (hF0 : dz F z≠0)
    (hFb : dzbar F z=μ*dz F z)
    (hcomp : dzbar (fun w => G (F w)) z =
      μ*dz (fun w => G (F w)) z) :
    DifferentiableAt ℂ G (F z) := by
  apply (differentiableAt_iff_dzbar_eq_zero hG).2
  rw [dzbar_comp hF hG,dz_comp hF hG,hFb,map_mul] at hcomp
  have he : dzbar G (F z)*(1-μ*conj μ)*conj (dz F z)=0 := by
    linear_combination hcomp
  have hn : 1-μ*conj μ≠0 := by
    intro hz
    have hh := congrArg (fun w : ℂ => ‖w‖) (sub_eq_zero.mp hz)
    simp only [norm_one,norm_mul,Complex.norm_conj] at hh
    nlinarith [norm_nonneg μ]
  have hc : conj (dz F z)≠0 := by simpa using hF0
  exact ((mul_eq_zero.mp he).resolve_right hc |> mul_eq_zero.mp).resolve_right hn

/-- A smooth change of coordinates with matching Beltrami coefficient
straightens a real-differentiable surgery on its actual image domain.
The inverse differentiability follows separately from the smooth
principal solution and the inverse function theorem. No Stoilow
theorem for a globally injective surgery is assumed. -/
theorem r59_surgery_straightening (F : ℂ ≃ₜ ℂ) (g μ : ℂ → ℂ) (U : Set ℂ)
    (hF : ∀ z∈U,DifferentiableAt ℝ F z)
    (hg : ∀ z∈U,DifferentiableAt ℝ g z)
    (hinv : ∀ z∈U,DifferentiableAt ℝ F.symm (F z))
    (hμ : ∀ z∈U,‖μ z‖<1)
    (hF0 : ∀ z∈U,dz F z≠0)
    (hFb : ∀ z∈U,dzbar F z=μ z*dz F z)
    (hgb : ∀ z∈U,dzbar g z=μ z*dz g z) :
    DifferentiableOn ℂ (fun w => g (F.symm w)) (F '' U) := by
  intro w hw
  obtain ⟨z,hz,rfl⟩ := hw
  let G : ℂ → ℂ := fun w => g (F.symm w)
  have hG0 : DifferentiableAt ℝ g (F.symm (F z)) := by
    simpa using hg z hz
  have hG : DifferentiableAt ℝ G (F z) := hG0.comp (F z) (hinv z hz)
  have he : (fun w => G (F w))=g := by funext w; simp [G]
  have hcomp : dzbar (fun w => G (F w)) z =
      μ z*dz (fun w => G (F w)) z := by rw [he]; exact hgb z hz
  exact (r59_smooth_cancel F G z (μ z) (hF z hz) hG (hμ z hz)
    (hF0 z hz) (hFb z hz) hcomp).differentiableWithinAt

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r59_smooth_cancel
#print axioms NoWanderingDomains.r59_surgery_straightening
#print axioms NoWanderingDomains.exists_contDiffOne_principalSolution
#print axioms NoWanderingDomains.norm_cauchyTransform_le_of_memLp_support
