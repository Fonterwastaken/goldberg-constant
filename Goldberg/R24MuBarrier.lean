import Goldberg.R23Analytic

namespace Goldberg
noncomputable section

/-- Exact rational residual 1-W on the boundary of the harmonic comparison
domain. This is the scalar boundary expression in MU_CUTOFF.md. -/
def muBoundaryOriginal (t : ℝ) : ℝ :=
  (84281/1000000:ℝ)/((1/1:ℝ)+(0/1:ℝ)*t)+
  (-915719/2000000:ℝ)/((1/1:ℝ)+(1/1:ℝ)*t)+
  (-12003/500000:ℝ)/((9/16:ℝ)+(1/1:ℝ)*t)+
  (44011/500000:ℝ)/((121/16:ℝ)+(1/1:ℝ)*t)+
  (-4001/87500:ℝ)/((25/4:ℝ)+(49/4:ℝ)*t)+
  (-36009/437500:ℝ)/((81/4:ℝ)+(49/4:ℝ)*t)+
  (45811/125000:ℝ)/((1/1:ℝ)+(1/1:ℝ)*t)+
  (-137433/125000:ℝ)/((9/1:ℝ)+(1/1:ℝ)*t)+
  (137433/250000:ℝ)/((9/1:ℝ)+(16/1:ℝ)*t)+
  (45811/50000:ℝ)/((25/1:ℝ)+(16/1:ℝ)*t)+
  (406209/2000000:ℝ)/((9/4:ℝ)+(1/1:ℝ)*t)+
  (-947821/2000000:ℝ)/((49/4:ℝ)+(1/1:ℝ)*t)+
  (135403/625000:ℝ)/((16/1:ℝ)+(25/1:ℝ)*t)+
  (406209/1250000:ℝ)/((36/1:ℝ)+(25/1:ℝ)*t)

def muBoundaryResidual (t : ℝ) : ℝ :=
  (84281/1000000:ℝ)/(1:ℝ)+
  (-182743/2000000:ℝ)/(1+(1/1:ℝ)*t)+
  (4601/250000:ℝ)/(1+(16/9:ℝ)*t)+
  (4001/343750:ℝ)/(1+(16/121:ℝ)*t)+
  (-4001/546875:ℝ)/(1+(49/25:ℝ)*t)+
  (-4001/984375:ℝ)/(1+(49/81:ℝ)*t)+
  (-45811/375000:ℝ)/(1+(1/9:ℝ)*t)+
  (45811/1250000:ℝ)/(1+(16/25:ℝ)*t)+
  (135403/1500000:ℝ)/(1+(4/9:ℝ)*t)+
  (-135403/3500000:ℝ)/(1+(4/49:ℝ)*t)+
  (135403/10000000:ℝ)/(1+(25/16:ℝ)*t)+
  (135403/15000000:ℝ)/(1+(25/36:ℝ)*t)

def muBoundaryDenom (t : ℝ) : ℝ :=
  (1+(1/1:ℝ)*t)*(1+(16/9:ℝ)*t)*(1+(16/121:ℝ)*t)*(1+(49/25:ℝ)*t)*(1+(49/81:ℝ)*t)*(1+(1/9:ℝ)*t)*(1+(16/25:ℝ)*t)*(1+(4/9:ℝ)*t)*(1+(4/49:ℝ)*t)*(1+(25/16:ℝ)*t)*(1+(25/36:ℝ)*t)

def muBoundaryPoly (t : ℝ) : ℝ :=
  (359573/1732500000:ℝ)*t^0+
  (8725501270571/5762988000000000:ℝ)*t^1+
  (3413086666421407/345779280000000000:ℝ)*t^2+
  (87483574487999047/3112013520000000000:ℝ)*t^3+
  (1786928372592447697/84024365040000000000:ℝ)*t^4+
  (-5027086104501704231/252073095120000000000:ℝ)*t^5+
  (-774865806426501401/42012182520000000000:ℝ)*t^6+
  (14570325087439799/656440351875000000:ℝ)*t^7+
  (231072783034033441/7877284222500000000:ℝ)*t^8+
  (1830091663452313/164110087968750000:ℝ)*t^9+
  (4234019699/2790987890625:ℝ)*t^10+
  (66076304/1004755640625:ℝ)*t^11

set_option maxHeartbeats 0 in
theorem mu_boundary_merge (t : ℝ) (ht : 0 ≤ t) :
    muBoundaryOriginal t = muBoundaryResidual t := by
  unfold muBoundaryOriginal muBoundaryResidual
  have ho0 : (1/1:ℝ)+(0/1:ℝ)*t ≠ 0 := by positivity
  have ho1 : (1/1:ℝ)+(1/1:ℝ)*t ≠ 0 := by positivity
  have ho2 : (9/16:ℝ)+(1/1:ℝ)*t ≠ 0 := by positivity
  have ho3 : (121/16:ℝ)+(1/1:ℝ)*t ≠ 0 := by positivity
  have ho4 : (25/4:ℝ)+(49/4:ℝ)*t ≠ 0 := by positivity
  have ho5 : (81/4:ℝ)+(49/4:ℝ)*t ≠ 0 := by positivity
  have ho6 : (1/1:ℝ)+(1/1:ℝ)*t ≠ 0 := by positivity
  have ho7 : (9/1:ℝ)+(1/1:ℝ)*t ≠ 0 := by positivity
  have ho8 : (9/1:ℝ)+(16/1:ℝ)*t ≠ 0 := by positivity
  have ho9 : (25/1:ℝ)+(16/1:ℝ)*t ≠ 0 := by positivity
  have ho10 : (9/4:ℝ)+(1/1:ℝ)*t ≠ 0 := by positivity
  have ho11 : (49/4:ℝ)+(1/1:ℝ)*t ≠ 0 := by positivity
  have ho12 : (16/1:ℝ)+(25/1:ℝ)*t ≠ 0 := by positivity
  have ho13 : (36/1:ℝ)+(25/1:ℝ)*t ≠ 0 := by positivity
  have hd1 : (1+(1/1:ℝ)*t) ≠ 0 := by positivity
  have hd2 : (1+(16/9:ℝ)*t) ≠ 0 := by positivity
  have hd3 : (1+(16/121:ℝ)*t) ≠ 0 := by positivity
  have hd4 : (1+(49/25:ℝ)*t) ≠ 0 := by positivity
  have hd5 : (1+(49/81:ℝ)*t) ≠ 0 := by positivity
  have hd6 : (1+(1/9:ℝ)*t) ≠ 0 := by positivity
  have hd7 : (1+(16/25:ℝ)*t) ≠ 0 := by positivity
  have hd8 : (1+(4/9:ℝ)*t) ≠ 0 := by positivity
  have hd9 : (1+(4/49:ℝ)*t) ≠ 0 := by positivity
  have hd10 : (1+(25/16:ℝ)*t) ≠ 0 := by positivity
  have hd11 : (1+(25/36:ℝ)*t) ≠ 0 := by positivity
  field_simp [ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7,ho8,ho9,ho10,ho11,ho12,ho13,hd1,hd2,hd3,hd4,hd5,hd6,hd7,hd8,hd9,hd10,hd11]
  <;> ring

set_option maxHeartbeats 0 in
theorem mu_boundary_clear (t : ℝ) (ht : 0 ≤ t) :
    muBoundaryResidual t * muBoundaryDenom t = muBoundaryPoly t := by
  unfold muBoundaryResidual muBoundaryDenom muBoundaryPoly
  have hd1 : (1+(1/1:ℝ)*t) ≠ 0 := by positivity
  have hd2 : (1+(16/9:ℝ)*t) ≠ 0 := by positivity
  have hd3 : (1+(16/121:ℝ)*t) ≠ 0 := by positivity
  have hd4 : (1+(49/25:ℝ)*t) ≠ 0 := by positivity
  have hd5 : (1+(49/81:ℝ)*t) ≠ 0 := by positivity
  have hd6 : (1+(1/9:ℝ)*t) ≠ 0 := by positivity
  have hd7 : (1+(16/25:ℝ)*t) ≠ 0 := by positivity
  have hd8 : (1+(4/9:ℝ)*t) ≠ 0 := by positivity
  have hd9 : (1+(4/49:ℝ)*t) ≠ 0 := by positivity
  have hd10 : (1+(25/16:ℝ)*t) ≠ 0 := by positivity
  have hd11 : (1+(25/36:ℝ)*t) ≠ 0 := by positivity
  field_simp [hd1,hd2,hd3,hd4,hd5,hd6,hd7,hd8,hd9,hd10,hd11]
  <;> ring

set_option maxHeartbeats 0 in
theorem mu_boundary_bernstein (t : ℝ) :
    muBoundaryPoly t =
    (359573/1732500000:ℝ)*t^0*(1-t)^11+
    (21882421169771/5762988000000000:ℝ)*t^1*(1-t)^10+
    (12595463398524007/345779280000000000:ℝ)*t^2*(1-t)^9+
    (341272163263264157/1556006760000000000:ℝ)*t^3*(1-t)^8+
    (14312407281351162377/16804873008000000000:ℝ)*t^4*(1-t)^7+
    (272116232771414007227/126036547560000000000:ℝ)*t^5*(1-t)^6+
    (302814303398685446323/84024365040000000000:ℝ)*t^6*(1-t)^5+
    (7948567284621610349/2000580120000000000:ℝ)*t^7*(1-t)^4+
    (4175017669916357611/1440417686400000000:ℝ)*t^8*(1-t)^3+
    (11909330014438833353/8402436504000000000:ℝ)*t^9*(1-t)^2+
    (1969318200490667029/4201218252000000000:ℝ)*t^10*(1-t)^1+
    (109460595153605657/1260365475600000000:ℝ)*t^11*(1-t)^0 := by
  unfold muBoundaryPoly
  ring

set_option maxHeartbeats 0 in
theorem mu_boundary_shift (t : ℝ) :
    muBoundaryPoly t =
    (109460595153605657/1260365475600000000:ℝ)*(t-1)^0+
    (6132710865424621183/12603654756000000000:ℝ)*(t-1)^1+
    (37975552682842701019/25207309512000000000:ℝ)*(t-1)^2+
    (155986302081461625217/50414619024000000000:ℝ)*(t-1)^3+
    (531939696089266511507/126036547560000000000:ℝ)*(t-1)^4+
    (956868154646669885909/252073095120000000000:ℝ)*(t-1)^5+
    (282823064824016839477/126036547560000000000:ℝ)*(t-1)^6+
    (339539441864542699/393864211125000000:ℝ)*(t-1)^7+
    (234986151775774951/1125326317500000000:ℝ)*(t-1)^8+
    (14739842132192939/492330263906250000:ℝ)*(t-1)^9+
    (56277160891/25118891015625:ℝ)*(t-1)^10+
    (66076304/1004755640625:ℝ)*(t-1)^11 := by
  unfold muBoundaryPoly
  ring

/-- Uniform boundary positivity, checked by the kernel on the full
half-line, rather than at sampled boundary points. -/
theorem mu_boundary_nonnegative (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ muBoundaryOriginal t := by
  have hp : 0 ≤ muBoundaryPoly t := by
    by_cases h : t ≤ 1
    · have h1 : 0 ≤ 1-t := sub_nonneg.mpr h
      rw [mu_boundary_bernstein]
      positivity
    · have h1 : 0 ≤ t-1 := by linarith
      rw [mu_boundary_shift]
      positivity
  have hd : 0 < muBoundaryDenom t := by
    unfold muBoundaryDenom
    positivity
  rw [mu_boundary_merge t ht]
  have hc := mu_boundary_clear t ht
  rw [← hc] at hp
  exact nonneg_of_mul_nonneg_left hp hd

/-- Exact center comparison for the harmonic barrier. -/
theorem mu_barrier_center :
    Real.sqrt 2 * (4516288311/6601000000:ℝ) > (96757/100000:ℝ) := by
  have h : (1414213562/10^9:ℝ) ≤ Real.sqrt 2 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have hp := mul_le_mul_of_nonneg_right h (by norm_num : 0 ≤ (4516288311/6601000000:ℝ))
  have hq : (96757/100000:ℝ) < (1414213562/10^9:ℝ)*(4516288311/6601000000:ℝ) := by norm_num
  exact hq.trans_le hp

end
end Goldberg
#print axioms Goldberg.mu_boundary_merge
#print axioms Goldberg.mu_boundary_clear
#print axioms Goldberg.mu_boundary_bernstein
#print axioms Goldberg.mu_boundary_shift
#print axioms Goldberg.mu_boundary_nonnegative
#print axioms Goldberg.mu_barrier_center
