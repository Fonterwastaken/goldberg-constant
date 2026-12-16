import Goldberg.Model
import NoWanderingDomains.NormalFamilies.StrongMontel.MontelCaratheodory

namespace Goldberg
open Complex Metric Set Filter OnePoint NoWanderingDomains
noncomputable section

def enclosingFamily (r : ℝ) : Set (ℂ → ℂ) :=
  {f | ∃ c : Configuration, c.Encloses r ∧ f=c.f}

def outerAnnulus (r : ℝ) : Set ℂ := {z | r<‖z‖ ∧ ‖z‖<1}

/-- Apply the pinned Montel-Caratheodory theorem to the actual model,
not to an externally supplied normal-family premise. The spherical
limit need not yet be an admissible configuration; that is D06's
remaining extension and multiplicity-preservation step. -/
theorem r50_configuration_normal (r : ℝ) :
    IsNormal ((fun f : ℂ → ℂ => fun z => ((f z : ℂ̂))) '' enclosingFamily r)
      (outerAnnulus r) := by
  apply montel_caratheodory
  · exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  · rintro f ⟨c,hc,rfl⟩
    apply c.holomorphic.mono
    intro z hz
    simpa [disk,mem_ball,dist_zero_right] using hz.2
  · rintro f ⟨c,hc,rfl⟩ z hz
    have hd : z∈disk := by simpa [disk,mem_ball,dist_zero_right] using hz.2
    constructor
    · intro he
      exact (not_le_of_gt hz.1) (hc.1 z ((c.zeros_spec z).2 ⟨hd,he⟩))
    · intro he
      exact (not_le_of_gt hz.1) (hc.2 z ((c.ones_spec z).2 ⟨hd,he⟩))

end
end Goldberg
#print axioms Goldberg.r50_configuration_normal
