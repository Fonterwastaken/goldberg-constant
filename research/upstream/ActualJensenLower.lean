import NormalizedPoisson

namespace Goldberg
namespace ActualJensen
open Complex Metric Set Real
open scoped BigOperators
noncomputable section

/-! The next geometric and scalar lemmas are the exact proof from
Goldberg.R23Analytic and R35JensenLower, copied into the pinned
upstream toolchain to avoid assuming their ported dependency tree. -/

theorem jensen_distance_identity (a b : ℂ) :
    ‖1-star a*b‖^2 - ‖b-a‖^2 = (1-‖a‖^2)*(1-‖b‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Uniform pseudohyperbolic distance bound for two points in the
radius-R disk. This is the geometric inequality used in Jensen. -/
theorem jensen_distance_bound (a b : ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hR1 : R < 1)
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖b-a‖ ≤ (2*R/(1+R^2))*‖1-star a*b‖ := by
  have ha2 := pow_le_pow_left₀ (norm_nonneg a) ha 2
  have hb2 := pow_le_pow_left₀ (norm_nonneg b) hb 2
  have hR2 : R^2 < 1 := by nlinarith
  have hprod : ‖a‖*‖b‖ ≤ R^2 := by
    simpa [pow_two] using mul_le_mul ha hb (norm_nonneg _) hR
  have hden : ‖1-star a*b‖ ≤ 1+R^2 := by
    have hh := norm_sub_le (1:ℂ) (star a*b)
    simp only [norm_one, norm_mul, norm_star] at hh
    linarith
  have hd2 := pow_le_pow_left₀ (norm_nonneg (1-star a*b)) hden 2
  have hmul : (1-R^2)^2 ≤ (1-‖a‖^2)*(1-‖b‖^2) := by
    rw [pow_two]
    exact mul_le_mul (by linarith only [ha2]) (by linarith only [hb2])
      (by linarith only [hR2]) (by linarith only [ha2,hR2])
  have hid := jensen_distance_identity a b
  have hA := mul_le_mul_of_nonneg_right hd2 (sq_nonneg (1-R^2))
  have hB := mul_le_mul_of_nonneg_right hmul (sq_nonneg (1+R^2))
  have hC : ‖b-a‖^2*(1+R^2)^2 ≤ (2*R)^2*‖1-star a*b‖^2 := by
    have hc : ‖b-a‖^2 = ‖1-star a*b‖^2-(1-‖a‖^2)*(1-‖b‖^2) := by linarith only [hid]
    rw [hc]
    nlinarith only [hA,hB]
  have hpos : 0 < 1+R^2 := by positivity
  have hs : ‖b-a‖*(1+R^2) ≤ 2*R*‖1-star a*b‖ := by
    have hl : 0 ≤ ‖b-a‖*(1+R^2) := by positivity
    have hr : 0 ≤ 2*R*‖1-star a*b‖ := by positivity
    have hs2 : (‖b-a‖*(1+R^2))^2 ≤ (2*R*‖1-star a*b‖)^2 := by
      simpa only [mul_pow] using hC
    nlinarith only [hs2,hl,hr]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hpos).2 hs


def jensenR : ℝ := 159688 / 1000000

theorem jensenR_bounds : 0 < jensenR ∧ jensenR < 1 ∧
    (51/2000 : ℝ) < jensenR^2 := by norm_num [jensenR]

theorem r35_exp_jensen_small : Real.exp (349/600:ℝ) < 179/100 := by
  apply lt_of_le_of_lt (Real.exp_bound' (x := (349/600:ℝ))
    (by norm_num) (by norm_num) (n := 8) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem r35_exp_jensen : Real.exp (349/300:ℝ) < (1+jensenR^2)/(2*jensenR) := by
  calc
    Real.exp (349/300:ℝ) = Real.exp (349/600:ℝ)^2 := by
      rw [← Real.exp_nat_mul]
      congr 1 <;> norm_num
    _ < (179/100:ℝ)^2 :=
      pow_lt_pow_left₀ r35_exp_jensen_small (Real.exp_pos _).le (n := 2) (by decide)
    _ < (1+jensenR^2)/(2*jensenR) := by norm_num [jensenR]

/-- Every distinct pair of marked points in the normalized radius
disk contributes at least 349/300 to the Poisson-Jensen potential.
This is a real analytic logarithm inequality, not a certificate
premise about the value of log. -/
theorem r35_jensen_pair (a b : ℂ)
    (ha : ‖a‖ ≤ jensenR) (hb : ‖b‖ ≤ jensenR)
    (hab : b ≠ a) :
    (349/300:ℝ) < -Real.log ‖(b-a)/(1-star a*b)‖ := by
  have hR := jensenR_bounds
  have hdist := jensen_distance_bound a b jensenR hR.1.le hR.2.1 ha hb
  have hnum : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hden : 0 < ‖1-star a*b‖ := by
    by_contra! h
    have hz : ‖1-star a*b‖=0 := le_antisymm h (norm_nonneg _)
    rw [hz,mul_zero] at hdist
    linarith
  have hratio : ‖(b-a)/(1-star a*b)‖ ≤ 2*jensenR/(1+jensenR^2) := by
    rw [norm_div]
    exact (div_le_iff₀ hden).2 hdist
  have hpos : 0 < ‖(b-a)/(1-star a*b)‖ := by
    rw [norm_div]
    exact div_pos hnum hden
  have he : 2*jensenR/(1+jensenR^2) < Real.exp (-(349/300:ℝ)) := by
    rw [Real.exp_neg,← one_div]
    apply (lt_div_iff₀ (Real.exp_pos _)).2
    have hRpos : 0 < 2*jensenR := by linarith only [hR.1]
    have hh := (lt_div_iff₀ hRpos).1 r35_exp_jensen
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (show 0 < 1+jensenR^2 by positivity)).2
    simpa [mul_comm] using hh
  have hl := (Real.log_lt_iff_lt_exp hpos).2 (hratio.trans_lt he)
  linarith

/-- Summation with arbitrary multiplicities. This is the lower side
of the analytic Jensen comparison for every remaining profile. -/
theorem r35_jensen_mass {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (k : ι → ℕ) (b : ℂ)
    (hb : ‖b‖ ≤ jensenR)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ jensenR)
    (hne : ∀ i ∈ s, b ≠ a i) :
    (349/300:ℝ)*(∑ i ∈ s, (k i:ℝ)) ≤
      ∑ i ∈ s, (k i:ℝ)*(-Real.log ‖(b-a i)/(1-star (a i)*b)‖) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm (349/300:ℝ)]
  exact mul_le_mul_of_nonneg_left (r35_jensen_pair (a i) b (ha i hi) hb (hne i hi)).le
    (Nat.cast_nonneg _)


/-- Finite product logarithm with multiplicities and nonzero factors. -/
theorem r77_log_norm_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i∈s,f i≠0) :
    -Real.log ‖∏ i∈s,f i‖ = ∑ i∈s,-Real.log ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs : ∀ j∈s,f j≠0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hp : (∏ j∈s,f j)≠0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert hi,Finset.sum_insert hi,norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hfi) (norm_ne_zero_iff.mpr hp),neg_add,ih hfs]

theorem r77_index_card (c : Configuration) :
    (normalizedZeroIndex c).card=c.zeroMass := by
  classical
  simp [normalizedZeroIndex,Configuration.zeroMass,Finset.card_sigma]

/-- The actual normalized configuration's Poisson potential at any
of its 1-points is bounded below by the total zero multiplicity.
This is the actual lower half of G8 and G31, not a supplied Jensen
number or a hypothesis about the analytic factor. -/
theorem r77_actual_jensen_lower (c : Configuration)
    (hc : c.Encloses (51/2000:ℝ)) (b : ℂ) (hb : b∈c.ones) :
    (349/300:ℝ)*(c.zeroMass:ℝ) ≤
      Real.circleAverage (fun z =>
        poissonKernel 0 (b/(Real.sqrt (51/2000:ℝ):ℂ)) z *
        Real.log ‖c.f ((Real.sqrt (51/2000:ℝ):ℂ)*z)‖) 0 1 := by
  classical
  let r : ℝ := 51/2000
  let R : ℝ := Real.sqrt r
  let s := normalizedZeroIndex c
  let a : (Σ _ : ℂ, ℕ) → ℂ := fun i => i.1/(R:ℂ)
  let β := b/(R:ℂ)
  have hr : 0<r := by norm_num [r]
  have hR : 0<R := Real.sqrt_pos.2 hr
  have hR2 : R^2=r := Real.sq_sqrt hr.le
  have hR1 : R<1 := by
    have hr1 : r<1 := by norm_num [r]
    nlinarith only [hR2,hr1,sq_nonneg (R-1)]
  have hrR : r<R := by
    have hh := mul_lt_mul_of_pos_left hR1 hR
    nlinarith only [hh,hR2]
  have hRcap : R≤jensenR := by
    have h := jensenR_bounds
    by_contra! hbad
    have hp := mul_pos (sub_pos.mpr hbad) (add_pos hR h.1)
    have hR2' : R^2=(51/2000:ℝ) := hR2
    nlinarith only [h.2.2,hR2',hp]
  have hnorm (z : ℂ) (hz : ‖z‖≤r) : ‖z/(R:ℂ)‖≤jensenR := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    apply (div_le_iff₀ hR).2
    exact hz.trans (by
      rw [← hR2,pow_two]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hRcap hR.le)
  have ha (i : Σ _ : ℂ, ℕ) (hi : i∈s) : ‖a i‖≤jensenR :=
    hnorm _ (hc.1 _ (normalizedZeroIndex_mem c i hi))
  have hβ : ‖β‖≤jensenR := hnorm _ (hc.2 _ hb)
  have hne (i : Σ _ : ℂ, ℕ) (hi : i∈s) : β≠a i := by
    intro he
    have hR0 : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hR.ne'
    change b/(R:ℂ)=i.1/(R:ℂ) at he
    have h := congrArg (fun z : ℂ => z*(R:ℂ)) he
    rw [div_mul_cancel₀ _ hR0,div_mul_cancel₀ _ hR0] at h
    have hz := ((c.zeros_spec i.1).1 (normalizedZeroIndex_mem c i hi)).2
    have ho := ((c.ones_spec b).1 hb).2
    change b=i.1 at h
    rw [h] at ho
    exact zero_ne_one (hz.symm.trans ho)
  let B : (Σ _ : ℂ, ℕ) → ℂ := fun i => (β-a i)/(1-star (a i)*β)
  have hB (i : Σ _ : ℂ, ℕ) (hi : i∈s) : B i≠0 := by
    have hden : 1-star (a i)*β≠0 := by
      intro he
      have hp := congrArg (fun w : ℂ => ‖w‖) ((sub_eq_zero.mp he).symm)
      rw [norm_mul,norm_star,norm_one] at hp
      have hh := mul_le_mul (ha i hi) hβ (norm_nonneg _) jensenR_bounds.1.le
      have hr' : jensenR^2<1 := by
        have h := jensenR_bounds
        nlinarith only [h.1,h.2.1,sq_nonneg (jensenR-1)]
      nlinarith only [hp,hh,hr']
    exact div_ne_zero (sub_ne_zero.mpr (hne i hi)) hden
  have hj := configuration_poisson_at_one c r R hrR hR hR1 hc b hb
  dsimp only at hj
  change _ = -Real.log ‖∏ i∈s,B i‖ at hj
  change _ ≤ Real.circleAverage (fun z =>
    poissonKernel 0 β z * Real.log ‖c.f ((R:ℂ)*z)‖) 0 1
  rw [hj,r77_log_norm_prod s B hB]
  rw [← r77_index_card c]
  calc
    _ = ∑ i∈s,(349/300:ℝ) := by simp [s,mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun i hi => (r35_jensen_pair (a i) β (ha i hi) hβ (hne i hi)).le)

end
end ActualJensen
end Goldberg

#print axioms Goldberg.ActualJensen.jensen_distance_identity
#print axioms Goldberg.ActualJensen.jensen_distance_bound
#print axioms Goldberg.ActualJensen.jensenR_bounds
#print axioms Goldberg.ActualJensen.r35_exp_jensen_small
#print axioms Goldberg.ActualJensen.r35_exp_jensen
#print axioms Goldberg.ActualJensen.r35_jensen_pair
#print axioms Goldberg.ActualJensen.r35_jensen_mass
#print axioms Goldberg.ActualJensen.r77_log_norm_prod
#print axioms Goldberg.ActualJensen.r77_index_card
#print axioms Goldberg.ActualJensen.r77_actual_jensen_lower
