import R113ActualApproximation
import R85SourceBridge

namespace Goldberg
open Complex Metric Set NoWanderingDomains
open scoped BigOperators
noncomputable section

def r114_Z (x : ℝ) : ℂ :=
  Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(x:ℂ))

def r114_U (u : ℂ → ℂ) (j : ℤ) : ℂ :=
  if j=0 then 0 else r55_coeff (fun t => u (t:ℂ)) j

def r114_A (g : ℂ → ℂ) (c : ℂ) (j : ℤ) : ℂ :=
  r55_coeff (fun t => g (t:ℂ)) j*
    Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*c)

def r114_D (A : ℤ → ℂ) (k : ℕ) (n : ℤ) : ℂ :=
  (n:ℂ)^k*A n+(if n=0 ∧ k=1 then 3 else 0)

def r114_p (U A : ℤ → ℂ) (C : ℂ) (j : ℤ) : ℂ :=
  (if j=0 then C else 0)+(if j∈r110_window 10 then A j else 0)+
    ∑ k∈Finset.range 10,r110_degree (r110_window 6)
      (r110_window 10) U (r114_D A (k+1)) (k+1) j

theorem r114_source_eval (u : ℂ → ℂ) (x : ℝ) :
    (∑ j∈r110_window 6,r114_U u j*(r114_Z x)^j)=r111_v u x := by
  rw [r113_pair_window _ 6]
  simp only [r114_U,if_pos rfl,zero_mul,zero_add]
  unfold r111_v
  apply Finset.sum_congr rfl
  intro i hi
  have hp : ((i+1:ℕ):ℤ)≠0 := by omega
  have hm : (-((i+1:ℕ):ℤ))≠0 := by omega
  simp only [r114_U,if_neg hp,if_neg hm]
  have hphase (j : ℤ) : (r114_Z x)^j=r55_phase (-j) x := by
    unfold r114_Z r55_phase
    rw [← r110_phase_power]
    congr 1
    push_cast
    ring
  rw [hphase,hphase,neg_neg]

theorem r114_B_eval (g : ℂ → ℂ) (c : ℂ) (x : ℝ) (j : ℤ) :
    r113_B g c x j=r114_A g c j*(r114_Z x)^j := by
  unfold r113_B r114_A r114_Z
  rw [← r110_phase_power]
  ring

/-- All ten positive Taylor degrees, including the linear mass term,
are precisely the coefficients of one finite Laurent polynomial. -/
theorem r114_poly_eval (U A : ℤ → ℂ) (C z : ℂ) (hz : z≠0) :
    (∑ j∈r110_window 70,r114_p U A C j*z^j)=
      C+3*(∑ i∈r110_window 6,U i*z^i)+
        ∑ n∈r110_window 10,A n*z^n*
          r105_taylor10 ((n:ℂ)*(∑ i∈r110_window 6,U i*z^i)) := by
  let v := ∑ i∈r110_window 6,U i*z^i
  let T := r110_window 10
  have h0 : (0:ℤ)∈r110_window 70 := by norm_num [r110_window]
  have ht0 : (0:ℤ)∈T := by norm_num [T,r110_window]
  have hsub : T⊆r110_window 70 := by
    intro j hj
    have hh := Finset.mem_Icc.mp (show j∈Finset.Icc (-10:ℤ) 10 from hj)
    apply Finset.mem_Icc.mpr
    norm_num
    omega
  have hC : (∑ j∈r110_window 70,(if j=0 then C else 0)*z^j)=C := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hne
      simp [hne]
    · exact fun hn => (hn h0).elim
  have hA : (∑ j∈r110_window 70,(if j∈T then A j else 0)*z^j)=
      ∑ j∈T,A j*z^j := by
    rw [← Finset.sum_subset hsub (fun j hj hn => by simp [hn]) :
      (∑ j∈T,(if j∈T then A j else 0)*z^j)=
        ∑ j∈r110_window 70,(if j∈T then A j else 0)*z^j]
    apply Finset.sum_congr rfl
    intro j hj
    simp [hj]
  have hD (k : ℕ) :
      (∑ n∈T,r114_D A (k+1) n*z^n)=
        (∑ n∈T,(n:ℂ)^(k+1)*A n*z^n)+(if k=0 then 3 else 0) := by
    unfold r114_D
    simp_rw [add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp [Nat.add_eq_left]
    · intro j hj hne
      simp [hne]
    · exact fun hn => (hn ht0).elim
  have hMass :
      (∑ k∈Finset.range 10,(if k=0 then (3:ℂ) else 0)*v^(k+1)/((k+1).factorial:ℂ))=3*v := by
    rw [Finset.sum_eq_single 0]
    · norm_num
    · intro k hk hne
      simp [hne]
    · norm_num
  have hTaylor :
      (∑ n∈T,A n*z^n*r105_taylor10 ((n:ℂ)*v))=
        (∑ n∈T,A n*z^n)+
        ∑ k∈Finset.range 10,(∑ n∈T,(n:ℂ)^(k+1)*A n*z^n)*
          v^(k+1)/((k+1).factorial:ℂ) := by
    unfold r105_taylor10
    simp_rw [show (11:ℕ)=10+1 by decide,Finset.sum_range_succ',
      pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_add,Finset.mul_sum,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    rw [mul_pow]
    ring
  unfold r114_p
  simp_rw [add_mul,Finset.sum_add_distrib]
  rw [hC,hA,r112_all_degrees]
  change C+(∑ j∈T,A j*z^j)+
      (∑ k∈Finset.range 10,(∑ n∈T,r114_D A (k+1) n*z^n)*v^(k+1)/((k+1).factorial:ℂ))=_
  simp_rw [hD,add_mul,add_div,Finset.sum_add_distrib]
  rw [hMass,hTaylor]
  ring

/-- The actual R113 approximant is the evaluation of r114_p, not
a separately supplied polynomial. The complex constant is retained. -/
theorem r114_actual_poly (g u : ℂ → ℂ) (c C : ℂ) (x : ℝ) :
    (∑ j∈r110_window 70,r114_p (r114_U u) (r114_A g c) C j*(r114_Z x)^j)=
      C+3*r111_v u x+
        ∑ j∈r110_window 10,r113_B g c x j*r105_taylor10 ((j:ℂ)*r111_v u x) := by
  rw [r114_poly_eval _ _ _ _ (Complex.exp_ne_zero _),r114_source_eval]
  simp_rw [r114_B_eval]

/-- From an actual degree-one map to the (3,2) target, construct
the same source log and a fixed polynomial on the whole central
period, with the actual uniform residual. Profile identification
and the finite Jensen certificate remain separate obligations. -/
theorem r114_actual_profile_approximation (q : Configuration)
    (hq : q.Encloses (51/2000:ℝ)) (hm : q.zeroMass=3)
    (F : ℂ → ℂ) (hH : 0<r64_H31)
    (hF : DifferentiableOn ℂ F (goldberg_horizStrip (r73_sourceH (51/2000))))
    (hmap : MapsTo F (goldberg_horizStrip (r73_sourceH (51/2000)))
      (goldberg_horizStrip r64_H31))
    (hper : ∀ w∈goldberg_horizStrip (r73_sourceH (51/2000)),F (w+1)=F w+1)
    (hcomp : ∀ w∈goldberg_horizStrip (r73_sourceH (51/2000)),
      modularLambdaH (r66_T32 (F w))=q.f (Complex.exp (r73_sourceZ (51/2000) w))) :
    ∃ (g u J : ℂ → ℂ) (c : ℂ),
      |c.im|≤5063/100000 ∧
      (∀ z,u z=2*(Real.pi:ℂ)*Complex.I*(F z-z-c)) ∧
      DifferentiableOn ℂ J (goldberg_horizStrip (r73_sourceH (51/2000))) ∧
      (∀ w∈goldberg_horizStrip (r73_sourceH (51/2000)),
        Complex.exp (J w+(q.zeroMass:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*w)=
          q.f (Complex.exp (r73_sourceZ (51/2000) w))) ∧
      ((DFT65_32.lowerQ false 0:ℝ)≤r79_A g false 0 ∧
        r79_A g false 0≤(DFT65_32.upperQ false 0:ℝ)) ∧
      (∀ s n,0<n → n≤16 →
        (DFT65_32.lowerQ s n:ℝ)≤r79_A g s n ∧
        r79_A g s n≤(DFT65_32.upperQ s n:ℝ)) ∧
      (∀ j : ℤ,j≠0 → ‖r55_coeff (fun t => g (t:ℂ)) j‖≤640*(208/1000:ℝ)^j.natAbs) ∧
      (∀ j : ℤ,j≠0 → (r55_coeff (fun t => g (t:ℂ)) j).im=0) ∧
      ∀ x∈Ico (0:ℝ) 1,
        ‖J (x:ℂ)-∑ j∈r110_window 70,
          r114_p (r114_U u) (r114_A g c) (6*(Real.pi:ℂ)*Complex.I*c) j*
            (r114_Z x)^j‖≤2338/1000000 := by
  obtain ⟨k,g,hg,hgp,hge,hzero,hboxes,hdec,hreal⟩ :=
    R79Profile32.r85_actual_full_boxes
  obtain ⟨hk,J,hJ,hJp,hJe,hJid⟩ :=
    r85_source_log_identity q (51/2000) r64_H31 (by norm_num) (by norm_num)
      hq F (fun z => modularLambdaH (r66_T32 z)) g k hF hmap hper hg hgp hge hcomp
  obtain ⟨c,u,hu,hc,hbudget⟩ := r111_actual_source_budget F hF hper
    (fun z hz => hmap hz)
  refine ⟨g,u,J,c,hc,hu,hJ,hJe,hzero,hboxes,hdec,hreal,?_⟩
  intro x hx
  have hx' : (x:ℂ)∈goldberg_horizStrip (r73_sourceH (51/2000)) := by
    have hh := r73_sourceH_pos (51/2000) (by norm_num) (by norm_num)
    change -r73_sourceH (51/2000)<(x:ℂ).im ∧ (x:ℂ).im<r73_sourceH (51/2000)
    simpa using And.intro (show -r73_sourceH (51/2000)<0 by linarith) hh
  have hJx := hJid (x:ℂ)
  rw [hm] at hJx
  norm_num at hJx
  have hj := r110_source_value J g F u c (x:ℂ) hJx (hu _)
  obtain ⟨hU,hV,hUV⟩ := hbudget x hx
  rw [hj,r114_actual_poly]
  exact r113_actual_approximation g F u c (6*(Real.pi:ℂ)*Complex.I*c) x
    hH hg hgp (hmap hx') (hu _) hc hU hV hUV hboxes hdec hreal

end
end Goldberg

#print axioms Goldberg.r114_source_eval
#print axioms Goldberg.r114_B_eval
#print axioms Goldberg.r114_poly_eval
#print axioms Goldberg.r114_actual_poly
#print axioms Goldberg.r114_actual_profile_approximation
