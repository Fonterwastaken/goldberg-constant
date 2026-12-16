import R84ExtremalBridge
import Goldberg.R88G1Table
import Goldberg.R40Orientation
import Goldberg.R21Round

namespace Goldberg
open Complex Metric Set
noncomputable section

/-- Terminal reduction using the SAME actual extremizer throughout.
In contrast with an arbitrary G1StationaryData record, the factor,
critical point, stationary inequality and Fourier bound are attached
to one actual oriented Configuration. The corrected .81 bound suffices.
All remaining geometric and analytic premises are explicit. -/
theorem r89_assembly_actual_minimum
    (hcut : μ<(51/2000:ℝ))
    (hclass : ∀ c : Configuration,c.Encloses A₂ → A₂<μ → FiveProfiles c)
    (hex31 : ∀ c : Configuration,c.Encloses A₂ → A₂<μ → c.m=3 → c.n=1 → False)
    (hex32 : ∀ c : Configuration,c.Encloses A₂ → A₂<μ → c.m=3 → c.n=2 → False)
    (hex41 : ∀ c : Configuration,c.Encloses A₂ → A₂<μ → c.m=4 → c.n=1 → False)
    (hex43 : ∀ c : Configuration,c.Encloses A₂ → A₂<μ → c.m=4 → c.n=3 → False)
    (hFourier : ∀ c : Configuration,c.Encloses A₂ → G1 c →
      c.zeroMass=2 → A₂<μ →
      ∀ a b : ℂ, ∀ H : ℂ → ℂ,
      a∈c.zeros → b∈c.zeros → a≠b →
      DifferentiableOn ℂ H disk → (∀ z∈disk,H z≠0) →
      (∀ z∈disk,c.f z=(z-a)*(z-b)*H z) →
      ∀ z, ‖z‖≤(51/2000:ℝ) →
        (51/2000:ℝ)*‖deriv H z/H z‖<(81/100:ℝ))
    (hstat : ∀ c : Configuration,c.Encloses A₂ → G1 c →
      c.zeroMass=2 → A₂<μ → ∀ a b d : ℂ,
      a∈c.zeros → b∈c.zeros → a≠b → d∈disk →
      d∉c.zeros → d∉c.ones → deriv c.f d=0 →
      (99/100:ℝ)<A₂*‖1/(d-a)+1/(d-b)‖) :
    A₂=μ := by
  apply le_antisymm A2_le_mu
  by_contra! hbad
  obtain ⟨c,hc,hr,hq,hactive⟩ := r84_counterexample_minimizer hbad
  have hp := hclass c hc hbad
  have hg1 : G1 c := by
    have hq' := c.q_le_mass
    rcases hp with h21|h31|h32|h41|h43
    · unfold G1
      omega
    · exact False.elim (hex31 c hc hbad h31.1 h31.2)
    · exact False.elim (hex32 c hc hbad h32.1 h32.2)
    · exact False.elim (hex41 c hc hbad h41.1 h41.2)
    · exact False.elim (hex43 c hc hbad h43.1 h43.2)
  obtain ⟨e,he,hem,hen,heq,hez,heo⟩ := c.orient_larger_zero A₂ hc
  have hg : G1 e := by
    unfold G1 at hg1 ⊢
    rw [hem,hen,heq]
    exact hg1
  have hz : e.zeroMass=2 := hez.trans hg.1
  have hR : A₂<(51/2000:ℝ) := hbad.trans hcut
  have hF := hFourier e he hg hz hbad
  obtain ⟨a,b,ha,hb,hab,H,hHd,hH0,hfac,d,hd,hcrit,hdz,hdo⟩ :=
    r88_g1_actual_critical e hg hz A₂ he hR hF
  have hdd : d∈disk := by
    unfold disk
    rw [mem_ball,dist_zero_right]
    exact hd.trans (by norm_num)
  exact r88_g1_actual_contradiction e H a b d A₂ hR.le hdd ha hb hdz
    hHd hH0 hfac hcrit (hstat e he hg hz hbad a b d ha hb hab hdd hdz hdo hcrit)
    (hF a b H ha hb hab hHd hH0 hfac d hd.le)

end
end Goldberg

#print axioms Goldberg.r89_assembly_actual_minimum
