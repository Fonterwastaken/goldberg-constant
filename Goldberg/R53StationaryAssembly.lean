import Goldberg.R37Barycenter

namespace Goldberg
noncomputable section

/-- Two unit vectors with nonnegative weights of total one and zero
barycenter are antipodal, with equal weights. -/
theorem r53_two_barycenter (u v : ℂ) (l m : ℝ)
    (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hl : 0≤ l) (hm : 0≤ m) (hs : l+m=1)
    (h : (l:ℂ)*u+(m:ℂ)*v=0) :
    l=1/2 ∧ m=1/2 ∧ v= -u := by
  have he : (l:ℂ)*u= -((m:ℂ)*v) := by
    exact eq_neg_of_add_eq_zero_left h
  have hn := congrArg (fun z : ℂ => ‖z‖) he
  simp only [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hl,abs_of_nonneg hm,hu,hv,mul_one] at hn
  have hL : l=1/2 := by linarith
  have hM : m=1/2 := by linarith
  refine ⟨hL,hM,?_⟩
  rw [hL,hM] at h
  push_cast at h
  linear_combination 2*h

/-- The two-support obstruction with arbitrary nonnegative normalized
weights, rather than an assumed antipodal equal-weight pair. -/
theorem r53_two_support_impossible (u v t s : ℂ) (l m : ℝ)
    (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hl : 0≤ l) (hm : 0≤ m) (hs : l+m=1)
    (hb : (l:ℂ)*u+(m:ℂ)*v=0) (hs2 : s^2≠1)
    (h1 : 1-t*u≠0) (h2 : 1-t*v≠0)
    (h3 : 1-s*t*u≠0) (h4 : 1-s*t*v≠0)
    (hQ : (l:ℂ)*u^2/(1-t*u)+(m:ℂ)*v^2/(1-t*v)=
      s^2*((l:ℂ)*u^2/(1-s*t*u)+(m:ℂ)*v^2/(1-s*t*v))) : False := by
  obtain ⟨hL,hM,hv'⟩ := r53_two_barycenter u v l m hu hv hl hm hs hb
  have hu0 : u≠0 := by
    intro he
    rw [he,norm_zero] at hu
    norm_num at hu
  have h2' : 1+t*u≠0 := by
    rw [hv'] at h2
    simpa [mul_neg,sub_neg_eq_add] using h2
  have h4' : 1+s*t*u≠0 := by
    rw [hv'] at h4
    simpa [mul_neg,sub_neg_eq_add] using h4
  rw [hL,hM,hv'] at hQ
  push_cast at hQ
  have hh : u^2/(1-t*u)+u^2/(1+t*u)=
      s^2*(u^2/(1-s*t*u)+u^2/(1+s*t*u)) := by
    have he : (-u)^2=u^2 := by ring
    rw [he,mul_neg,sub_neg_eq_add,mul_neg,sub_neg_eq_add] at hQ
    linear_combination 2*hQ
  exact r36_two_stationary_impossible u t s hu0 hs2 h1 h2' h3 h4' hh

/-- In a three-point stationary support all weights are positive.
The kernel and barycenter equations come from realized variations. -/
theorem r53_three_positive (x y z t s : ℂ) (l m n : ℝ)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (hl : 0≤ l) (hm : 0≤ m) (hn : 0≤ n) (hs : l+m+n=1)
    (hb : (l:ℂ)*x+(m:ℂ)*y+(n:ℂ)*z=0) (hs2 : s^2≠1)
    (h1 : 1-t*x≠0) (h2 : 1-t*y≠0) (h3 : 1-t*z≠0)
    (h4 : 1-s*t*x≠0) (h5 : 1-s*t*y≠0) (h6 : 1-s*t*z≠0)
    (hQ : (l:ℂ)*x^2/(1-t*x)+(m:ℂ)*y^2/(1-t*y)+(n:ℂ)*z^2/(1-t*z)=
      s^2*((l:ℂ)*x^2/(1-s*t*x)+(m:ℂ)*y^2/(1-s*t*y)+(n:ℂ)*z^2/(1-s*t*z))) :
    0 < l ∧ 0 < m ∧ 0 < n := by
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have he : l=0 := le_antisymm h hl
    subst l
    exact r53_two_support_impossible y z t s m n hy hz hm hn
      (by linarith) (by simpa using hb) hs2 h2 h3 h5 h6 (by simpa using hQ)
  · by_contra! h
    have he : m=0 := le_antisymm h hm
    subst m
    exact r53_two_support_impossible x z t s l n hx hz hl hn
      (by linarith) (by simpa using hb) hs2 h1 h3 h4 h6 (by simpa using hQ)
  · by_contra! h
    have he : n=0 := le_antisymm h hn
    subst n
    exact r53_two_support_impossible x y t s l m hx hy hl hm
      (by linarith) (by simpa using hb) hs2 h1 h2 h4 h5 (by simpa using hQ)

/-- Finite algebraic assembly: from nonnegative stationary weights
at the three distinct normalized unit marks u,v,1 to the exact
collision-uniform shift. No rational-inner classification and no
assumption of strictly positive weights. The geometric realization
and the interior bound for t are supplied by earlier analytic steps. -/
theorem r53_stationary_normal_form (u v t : ℂ) (r l m n : ℝ)
    (hr : 0<r) (hr' : r≤51/2000)
    (hu : ‖u‖=1) (hv : ‖v‖=1)
    (huv : u≠v) (hu1 : u≠1) (hv1 : v≠1)
    (hl : 0≤ l) (hm : 0≤ m) (hn : 0≤ n) (hs : l+m+n=1)
    (hb : (l:ℂ)*u+(m:ℂ)*v+(n:ℂ)=0)
    (hb' : (l:ℂ)*star u+(m:ℂ)*star v+(n:ℂ)=0)
    (ht : ‖t‖<1)
    (h1 : 1-t*star u≠0) (h2 : 1-t*star v≠0) (h3 : 1-t≠0)
    (h4 : 1-(r:ℂ)^2*t*star u≠0) (h5 : 1-(r:ℂ)^2*t*star v≠0)
    (h6 : 1-(r:ℂ)^2*t≠0)
    (hQ : (l:ℂ)*(star u)^2/(1-t*star u)+(m:ℂ)*(star v)^2/(1-t*star v)+(n:ℂ)/(1-t)=
      (r:ℂ)^4*((l:ℂ)*(star u)^2/(1-(r:ℂ)^2*t*star u)+
      (m:ℂ)*(star v)^2/(1-(r:ℂ)^2*t*star v)+(n:ℂ)/(1-(r:ℂ)^2*t))) :
    ‖1+u+v‖<1 ∧ ∃ e : ℝ, 0≤ e ∧
      e≤(1/1000000:ℝ)*(1-‖1+u+v‖^2) ∧
      t=((1-e:ℝ):ℂ)*(1+u+v) := by
  have hu' : star u*u=1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hu]
    norm_num
  have hv' : star v*v=1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hv]
    norm_num
  have hs2 : ((r:ℂ)^2)^2≠1 := by
    have hh : r^4<1 := (pow_le_pow_left₀ hr.le hr' 4).trans_lt (by norm_num)
    have hne : r^4≠1 := ne_of_lt hh
    rw [← pow_mul]
    norm_num
    exact_mod_cast hne
  have hQ' : (l:ℂ)*(star u)^2/(1-t*star u)+(m:ℂ)*(star v)^2/(1-t*star v)+(n:ℂ)*1^2/(1-t*1)=
      ((r:ℂ)^2)^2*((l:ℂ)*(star u)^2/(1-(r:ℂ)^2*t*star u)+
        (m:ℂ)*(star v)^2/(1-(r:ℂ)^2*t*star v)+(n:ℂ)*1^2/(1-(r:ℂ)^2*t*1)) := by
    simpa [← pow_mul] using hQ
  obtain ⟨hL,hM,hN⟩ := r53_three_positive (star u) (star v) 1 t ((r:ℂ)^2)
    l m n (by simpa using hu) (by simpa using hv) (by simp) hl hm hn hs
    (by simpa using hb') hs2 h1 h2 (by simpa using h3) h4 h5 (by simpa using h6) hQ'
  have hbpair : (l:ℂ)*v*1+(m:ℂ)*u*1+(n:ℂ)*u*v=0 := by
    have hh := r21_three_pair_moment (star u) (star v) (1:ℂ)
      (l:ℂ) (m:ℂ) (n:ℂ) (by simpa [mul_comm] using hu')
      (by simpa [mul_comm] using hv') (by simp) (by simpa using hb')
    simpa using hh
  have ha := r37_three_barycenter_norm u v 1 l m n hu hv (by simp)
    huv hu1 hv1 hL hM hN hs (by simpa using hb) hbpair
  have ha' : ‖1+u+v‖<1 := by simpa [add_comm,add_left_comm,add_assoc] using ha
  have hsc : (l:ℂ)+(m:ℂ)+(n:ℂ)=1 := by exact_mod_cast hs
  have hcancel := r36_three_stationary_cancelled u v 1 (l:ℂ) (m:ℂ) (n:ℂ) t r
    hu' hv' (by simp) hsc (by simpa using hb') (by simpa using hb)
    h1 h2 (by simpa using h3) h4 h5 (by simpa using h6) (by simpa using hQ)
  dsimp only at hcancel
  have hcancel' : (t-(1+u+v))*(1-(r:ℂ)^2*star (1+u+v)*t) -
      (r:ℂ)^4*((r:ℂ)^2*t-(1+u+v))*(1-star (1+u+v)*t)=0 := by
    simpa [add_comm,add_left_comm,add_assoc] using hcancel
  exact ⟨ha',r19_complex_stationary_shift r (1+u+v) t hr hr' ha' ht
    (r20_stationary_of_cancelled_blaschke r (1+u+v) t hr hr' hcancel')⟩

end
end Goldberg

#print axioms Goldberg.r53_two_barycenter
#print axioms Goldberg.r53_two_support_impossible
#print axioms Goldberg.r53_three_positive
#print axioms Goldberg.r53_stationary_normal_form
