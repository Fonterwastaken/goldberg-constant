import R96SourceScalars
import Goldberg.R24ShortCertificate

namespace Goldberg
open Complex Set NoWanderingDomains
noncomputable section

def r106_R : ℝ := 159688/1000000
def r106_pi : ℝ := 314159265358979323847/100000000000000000000
def r106_lo (E : ℝ) (i : Fin 4) : ℝ := E*((i.val:ℝ)-2)/2
def r106_hi (E : ℝ) (i : Fin 4) : ℝ := E*((i.val:ℝ)-1)/2

/-- All possible means are covered, including the endpoints. -/
theorem r106_cover (E t : ℝ) (h : |t|≤E) :
    ∃ i : Fin 4,r106_lo E i≤t ∧ t≤r106_hi E i := by
  have ht := abs_le.mp h
  by_cases h1 : t≤ -E/2
  · exact ⟨0,by norm_num [r106_lo]; linarith only [ht.1],
      by norm_num [r106_hi]; linarith only [h1]⟩
  by_cases h2 : t≤0
  · exact ⟨1,by norm_num [r106_lo]; linarith only [h1],
      by norm_num [r106_hi]; linarith only [h2]⟩
  by_cases h3 : t≤E/2
  · exact ⟨2,by norm_num [r106_lo]; linarith only [h2],
      by norm_num [r106_hi]; linarith only [h3]⟩
  · exact ⟨3,by norm_num [r106_lo]; linarith only [h3],
      by norm_num [r106_hi]; linarith only [ht.2]⟩

/-- One-sided source box: numerator and denominator are bounded
outward, retaining the actual imaginary mean of the same lift. -/
theorem r106_signed_upper (q R ε E t l h : ℝ)
    (hq : 0≤q) (hqR : q≤R) (hR : R<1)
    (hε : ε≤E) (ht : |t|≤ε) (hl : l≤t) (hh : t≤h) :
    4*Real.pi*(q*(ε+t)+q^3*(ε-t))/(1-q^4)≤
      4*r106_pi*(R*(E+h)+R^3*(E-l))/(1-R^4) := by
  have hp : Real.pi≤r106_pi := by
    exact (show Real.pi<r106_pi by
      simpa [r106_pi] using Real.pi_lt_d20).le
  have hR0 := hq.trans hqR
  have ht' := abs_le.mp ht
  have h1 : 0≤ε+t := by linarith only [ht'.1]
  have h2 : 0≤ε-t := by linarith only [ht'.2]
  have h3 : ε+t≤E+h := by linarith only [hε,hh]
  have h4 : ε-t≤E-l := by linarith only [hε,hl]
  have hq3 := pow_le_pow_left₀ hq hqR 3
  have hq4 := pow_le_pow_left₀ hq hqR 4
  have hdR : 0<1-R^4 := sub_pos.mpr
    (by simpa using pow_lt_pow_left₀ hR hR0 (n := 4) (by decide))
  have hdq : 0<1-q^4 := by linarith only [hq4,hdR]
  have hn := add_le_add (mul_le_mul hqR h3 h1 hR0)
    (mul_le_mul hq3 h4 h2 (pow_nonneg hR0 3))
  have hn0 : 0≤q*(ε+t)+q^3*(ε-t) := by positivity
  have hpi : 4*Real.pi≤4*r106_pi :=
    mul_le_mul_of_nonneg_left hp (by norm_num)
  have hpi0 : 0≤4*r106_pi := by unfold r106_pi; positivity
  have hnum := mul_le_mul hpi hn hn0 hpi0
  exact (div_le_div_of_nonneg_right hnum hdq.le).trans
    (div_le_div_of_nonneg_left (by positivity) hdR (by linarith only [hq4]))

def r106_value (E : ℝ) (i : Fin 4) (n : ℕ) (neg : Bool) : ℝ :=
  4*r106_pi*(r106_R^n*(if neg then E-r106_lo E i else E+r106_hi E i)+
    (r106_R^n)^3*(if neg then E+r106_hi E i else E-r106_lo E i))/
    (1-(r106_R^n)^4)

/-- Actual signed source Fourier estimates at the radius used in
both certificates. The same index covers every positive/negative mode. -/
theorem r106_actual_signed (u : ℂ → ℂ) (t ε E : ℝ)
    (hε : ε≤E) (ht : |t|≤ε)
    (hb : ∀ n : ℤ,0<n →
      let q := Real.exp (-(2*Real.pi)*(n:ℝ)*r73_sourceH (51/2000))
      ‖r55_coeff (fun x => u (x:ℂ)) n‖≤
        4*Real.pi*(q*(ε+t)+q^3*(ε-t))/(1-q^4) ∧
      ‖r55_coeff (fun x => u (x:ℂ)) (-n)‖≤
        4*Real.pi*(q*(ε-t)+q^3*(ε+t))/(1-q^4)) :
    ∃ i : Fin 4,r106_lo E i≤t ∧ t≤r106_hi E i ∧
      ∀ n : ℕ,0<n →
        ‖r55_coeff (fun x => u (x:ℂ)) (n:ℤ)‖≤r106_value E i n false ∧
        ‖r55_coeff (fun x => u (x:ℂ)) (-(n:ℤ))‖≤r106_value E i n true := by
  obtain ⟨i,hl,hh⟩ := r106_cover E t (ht.trans hε)
  refine ⟨i,hl,hh,?_⟩
  intro n hn
  let q := Real.exp (-(2*Real.pi)*(n:ℝ)*r73_sourceH (51/2000))
  have hq0 : 0≤q := (Real.exp_pos _).le
  have hq : q≤r106_R^n := by
    have he : q=(Real.exp (-(2*Real.pi)*r73_sourceH (51/2000)))^n := by
      dsimp [q]
      rw [← Real.exp_nat_mul]
      congr 1 <;> ring
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos _).le r96_source_radius n
  have hR1 : r106_R^n<1 :=
    pow_lt_one₀ (by norm_num [r106_R]) (by norm_num [r106_R]) hn.ne'
  have he := hb (n:ℤ) (by exact_mod_cast hn)
  simp only [Int.cast_natCast] at he
  change _≤4*Real.pi*(q*(ε+t)+q^3*(ε-t))/(1-q^4) ∧
    _≤4*Real.pi*(q*(ε-t)+q^3*(ε+t))/(1-q^4) at he
  constructor
  · exact he.1.trans (r106_signed_upper q (r106_R^n) ε E t _ _
      hq0 hq hR1 hε ht hl hh)
  · have hneg : |-t|≤ε := by simpa using ht
    have h := r106_signed_upper q (r106_R^n) ε E (-t) (-r106_hi E i)
      (-r106_lo E i) hq0 hq hR1 hε hneg (by linarith only [hh])
      (by linarith only [hl])
    simpa [r106_value,add_neg_eq_sub,sub_neg_eq_add] using he.2.trans h

def r106_G8_boxU : List (List ℕ) :=
  [[21099953,132132362,827440854,5181630406,32453618729,204626762760,0,56017609933,8133185896,1295488153,206860542,33033092,5274989],
   [15824965,99099272,620580750,3886249655,24346807784,155090378485,0,105553994209,16239996840,2590868904,413720646,66066182,10549977],
   [10549977,66066182,413720646,2590868904,16239996840,105553994209,0,155090378485,24346807784,3886249655,620580750,99099272,15824965],
   [5274989,33033092,206860542,1295488153,8133185896,56017609933,0,204626762760,32453618729,5181630406,827440854,132132362,21099953]]

/-- Compare the exact rational bounds with the original G1 inputs. -/
theorem r106_G1_table (i : Fin 4) (n : ℕ) (hn : 0<n) (hn3 : n≤3)
    (neg : Bool) :
    r106_value (15359/100000) i n neg*(10^9:ℝ)≤
      ((ShortG1.boxU.getD i.val []).getD (if neg then 3-n else 3+n) 0:ℝ) := by
  fin_cases i <;> interval_cases n <;> cases neg <;>
    norm_num [r106_value,r106_R,r106_pi,r106_lo,r106_hi,ShortG1.boxU,List.getD]

/-- Compare with the exact G8 inputs at the original 10^12 scale. -/
theorem r106_G8_table (i : Fin 4) (n : ℕ) (hn : 0<n) (hn6 : n≤6)
    (neg : Bool) :
    r106_value (5063/100000) i n neg*(10^12:ℝ)≤
      ((r106_G8_boxU.getD i.val []).getD (if neg then 6-n else 6+n) 0:ℝ) := by
  fin_cases i <;> interval_cases n <;> cases neg <;>
    norm_num [r106_value,r106_R,r106_pi,r106_lo,r106_hi,r106_G8_boxU,List.getD]

end
end Goldberg

#print axioms Goldberg.r106_cover
#print axioms Goldberg.r106_signed_upper
#print axioms Goldberg.r106_actual_signed
#print axioms Goldberg.r106_G1_table
#print axioms Goldberg.r106_G8_table
