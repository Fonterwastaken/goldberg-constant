import Problem1bUpperActual
import Problem1bLowerActual

/- Final leading-constant theorem in the common counted model.
   This file is deliberately not the old release gate: it must compile
   with the real modular dependencies before it can certify the target. -/
namespace Goldberg1bPortable
open Filter Set Metric Goldberg1bLower
open scoped Topology

theorem lower_actual (e : ℝ) (he : 0 < e) :
    ∃ R : ℝ, R < 1 ∧ ∀ r : ℝ, R < r → r < 1 →
      ∃ f : ℂ → ℂ, RadiusClass r f ∧
        Real.pi^2-e ≤ (1-r)*Real.log ‖deriv f 0‖ := by
  let K := Real.pi^2
  have hK : 0 < K := by dsimp [K]; positivity
  let t := min (1/4:ℝ) (e/(8*K))
  have ht : 0 < t := lt_min (by norm_num) (div_pos he (by positivity))
  have ht4 : t ≤ 1/4 := min_le_left _ _
  have htE : t ≤ e/(8*K) := min_le_right _ _
  let v := 1-t
  let A := (1-t)*v
  have hv : 0 < v := by dsimp [v]; linarith
  have hv1 : v < 1 := by dsimp [v]; linarith
  have ht1 : t < 1 := by linarith
  have hA : 0 < A := mul_pos (sub_pos.mpr ht1) hv
  have hA1 : A ≤ 1 := by dsimp [A,v]; nlinarith [mul_nonneg ht.le (show 0 ≤ 2-t by linarith)]
  have hKA : K-e/4 ≤ K*A := by
    have hh := (le_div_iff₀ (show 0 < 8*K by positivity)).mp htE
    dsimp [A,v]
    nlinarith [mul_nonneg hK.le (sq_nonneg t)]
  obtain ⟨S,hS⟩ := Filter.eventually_atTop.mp
    (lower_eventually_admissible v (t*v/2) hv hv1 (by positivity))
  obtain ⟨R₁,C,hR₁,hC,hJ⟩ := J_radial_lower v hv hv1
  let S₀ := max 1 (max S (max R₁ (v+1)))
  have hS₀ : 0 < S₀ := one_pos.trans_le (le_max_left _ _)
  let d := min (1/2:ℝ) (min (A/(S₀+1)) (e/(2*(K+C+1))))
  have hd : 0 < d := lt_min (by norm_num) (lt_min (div_pos hA (by positivity)) (div_pos he (by positivity)))
  have hd2 : d ≤ 1/2 := min_le_left _ _
  have hdS : d ≤ A/(S₀+1) := (min_le_right _ _).trans (min_le_left _ _)
  have hdE : d ≤ e/(2*(K+C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨1-d,by linarith,?_⟩
  intro r hr hr1
  have hr2 : 1/2 < r := by linarith
  have hδ : 0 < 1-r := sub_pos.mpr hr1
  let s := A*(1+r)/(1-r)
  have hs : 0 < s := div_pos (mul_pos hA (by linarith)) hδ
  have hsEq : (1-r)*s=A*(1+r) := by dsimp [s]; field_simp [hδ.ne'] <;> ring
  have hSlarge : S₀ < s := by
    have hδS : 1-r < A/(S₀+1) := (show 1-r < d by linarith).trans_le hdS
    have hh := (lt_div_iff₀ (show 0 < S₀+1 by positivity)).mp hδS
    have hh' : (1-r)*S₀ < A*(1+r) := by
      nlinarith [mul_pos hA (show 0 < r by linarith)]
    by_contra! hbad
    have hle := mul_le_mul_of_nonneg_left hbad hδ.le
    linarith
  have hSle : S ≤ S₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hRle : R₁ ≤ S₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hvle : v+1 ≤ S₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hf,hder,a,w,ha,hw,hnear,hex⟩ := hS s (hSle.trans hSlarge.le)
  have hRadius : RadiusClass r (lowerF v s) := by
    refine ⟨hf,?_⟩
    intro z hz h1
    rcases hex z hz h1 with heq|heq
    · rw [heq]; exact (ha.trans hr2).le
    · rw [heq]
      apply Z_radius_bound s v t r hs hv ht ht1 (by linarith) hr1
        (by linarith) (by rfl) w hw.le hnear.le
  refine ⟨lowerF v s,hRadius,?_⟩
  have hrad := hJ s (hRle.trans hSlarge.le)
  rw [hder]
  change K/2*s-C ≤ Real.log ‖J v (s:ℂ)‖ at hrad
  have hh := mul_le_mul_of_nonneg_left hrad hδ.le
  have hErr : (1-r)*(K/2*A+C) ≤ e/2 := by
    have hδE : 1-r ≤ e/(2*(K+C+1)) := (show 1-r ≤ d by linarith).trans hdE
    have hh' := (le_div_iff₀ (show 0 < 2*(K+C+1) by positivity)).mp hδE
    have hKAle := mul_le_mul_of_nonneg_left hA1 (show 0 ≤ K/2 by positivity)
    have hcoeff : K/2*A+C ≤ K+C+1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcoeff hδ.le
    nlinarith
  have hiden : (1-r)*(K/2*s-C)=K*A-(1-r)*(K/2*A+C) := by
    calc
      (1-r)*(K/2*s-C)=K/2*((1-r)*s)-(1-r)*C := by ring
      _ = _ := by rw [hsEq]; ring
  rw [hiden] at hh
  change K-e ≤ _
  linarith

theorem sharp_final : SharpLimit := by
  intro e he
  obtain ⟨Ru,hRu,hu⟩ := supremum_upper_actual (e/2) (half_pos he)
  obtain ⟨Rl,hRl,hl⟩ := lower_actual (e/2) (half_pos he)
  refine ⟨max Ru Rl,max_lt hRu hRl,?_⟩
  intro r hr hr1
  obtain ⟨f,hf,hfl⟩ := hl r ((le_max_right _ _).trans_lt hr) hr1
  have hmem : ‖deriv f 0‖ ∈ Values r := ⟨f,hf,rfl⟩
  have hne : (Values r).Nonempty := ⟨_,hmem⟩
  have hb := radius_values_bounded r hr1
  have hle := le_csSup hb hmem
  have hp : 0 < ‖deriv f 0‖ := norm_pos_iff.mpr hf.1.2.2.1
  have hlog := Real.log_le_log hp hle
  have hmul := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hr1.le)
  change (1-r)*Real.log ‖deriv f 0‖ ≤ (1-r)*Real.log (M r) at hmul
  have hup := hu r ((le_max_left _ _).trans_lt hr) hr1 hne
  apply abs_lt.mpr
  constructor <;> linarith only [hfl,hmul,hup,he]

end Goldberg1bPortable

#print axioms Goldberg1bPortable.lower_actual
#print axioms Goldberg1bPortable.sharp_final
