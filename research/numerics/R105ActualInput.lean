import R94SimpleApproximation
import R96SourceScalars
import R103G8Jensen

namespace NoWanderingDomains
open Complex Set
open scoped BigOperators
noncomputable section

/-- Real height of the actual normalized strip map on its central line.
This is the missing bound for applying the actual target reconstruction
at F(x), rather than at an independently chosen height. -/
theorem r105_actual_height (F u : ℂ → ℂ) (c : ℂ) (x E U : ℝ)
    (hu : u (x:ℂ)=2*(Real.pi:ℂ)*Complex.I*(F (x:ℂ)-(x:ℂ)-c))
    (hc : |c.im|≤E) (hU : ‖u (x:ℂ)‖≤U) :
    2*Real.pi*|(F (x:ℂ)).im|≤2*Real.pi*E+U := by
  have hre := congrArg Complex.re hu
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,sub_zero,
    zero_add,add_zero,one_mul,mul_one,zero_sub] at hre
  have he : 2*Real.pi*((F (x:ℂ)).im-c.im)=-(u (x:ℂ)).re := by
    linarith only [hre]
  have hb : 2*Real.pi*|(F (x:ℂ)).im-c.im|≤U := by
    have hh := congrArg abs he
    rw [abs_mul,abs_of_pos (show 0<2*Real.pi by positivity),abs_neg] at hh
    rw [hh]
    exact (Complex.abs_re_le_norm _).trans hU
  have ht := abs_add_le ((F (x:ℂ)).im-c.im) c.im
  rw [sub_add_cancel] at ht
  have hh := mul_le_mul_of_nonneg_left ht (show 0≤2*Real.pi by positivity)
  have hc' := mul_le_mul_of_nonneg_left hc (show 0≤2*Real.pi by positivity)
  linarith only [hh,hb,hc']

/-- The actual target reconstruction now applies on the central source
line using the two scalar budgets already needed for the certificate. -/
theorem r105_actual_composed_series {h : ℝ} (hh : 0<h)
    (g F u : ℂ → ℂ) (c : ℂ) (x M q E U sigma b : ℝ)
    (hd : DifferentiableOn ℂ g (goldberg_horizStrip h))
    (hp : ∀ z∈goldberg_horizStrip h,g (z+1)=g z)
    (hM : 0≤M) (hq : 0≤q)
    (hb : ∀ j : ℤ,j≠0 → ‖r55_coeff (fun x => g (x:ℂ)) j‖≤M*q^j.natAbs)
    (hF : F (x:ℂ)∈goldberg_horizStrip h)
    (hu : u (x:ℂ)=2*(Real.pi:ℂ)*Complex.I*(F (x:ℂ)-(x:ℂ)-c))
    (hc : |c.im|≤E) (hU : ‖u (x:ℂ)‖≤U)
    (hsigma : Real.exp (2*Real.pi*E)≤sigma)
    (hbudget : q*sigma*Real.exp U≤b) (hb1 : b<1) :
    HasSum (fun j : ℤ => r55_coeff (fun x => g (x:ℂ)) j*
      (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*c)*
       Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(j:ℂ)*(x:ℂ))*
       Complex.exp ((j:ℂ)*u (x:ℂ)))) (g (F (x:ℂ))) := by
  have ht := r105_actual_height F u c x E U hu hc hU
  have hdcy : q*Real.exp (2*Real.pi*|(F (x:ℂ)).im|)<1 := by
    calc
      _ ≤ q*Real.exp (2*Real.pi*E+U) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hq
      _ = q*Real.exp (2*Real.pi*E)*Real.exp U := by rw [Real.exp_add]; ring
      _ ≤ q*sigma*Real.exp U :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsigma hq) (Real.exp_pos _).le
      _ ≤ b := hbudget
      _ < 1 := hb1
  exact r85_composed_log_series hh g hd hp M q hM hq hb F u c (x:ℂ) hF hu hdcy

def r105_taylor10 (z : ℂ) : ℂ := ∑ k∈Finset.range 11,z^k/(k.factorial:ℂ)

theorem r105_taylor10_error (z : ℂ) (hz : ‖z‖≤6) :
    ‖Complex.exp z-r105_taylor10 z‖≤2*‖z‖^11/(Nat.factorial 11:ℝ) := by
  have h := Complex.exp_bound' (x := z) (n := 11)
    (by norm_num; linarith : ‖z‖/((Nat.succ 11:ℕ):ℝ)≤1/2)
  unfold r105_taylor10
  convert h using 1 <;> ring

/-- A simpler sufficient uniform error budget for G8.
T includes the zero mode (its error and weighted mass are zero).
The actual target series may therefore be used directly, with no
separate hypothesis about a constant-subtracted series. -/
theorem r105_G8_approximation
    (T : Finset ℤ) (B : ℤ → ℂ) (W : ℤ → ℝ)
    (C S u v : ℂ)
    (hT : ∀ n∈T,n.natAbs≤10)
    (hu : ‖u‖≤26/100) (hv : ‖v‖≤26/100)
    (huv : ‖u-v‖≤4014/1000000000)
    (hseries : HasSum (fun n : ℤ => B n*Complex.exp ((n:ℂ)*u)) S)
    (hW : ∀ n,‖B n‖*Real.exp ((n.natAbs:ℝ)*(26/100))≤W n)
    (hWtail : Summable (fun n : {n // n∉T} => W n))
    (htail : (∑' n : {n // n∉T},W n)≤2247863/1000000000)
    (hweighted : (∑ n∈T,(n.natAbs:ℝ)*W n)≤9605/1000)
    (hTaylor : (∑ n∈T,‖B n‖*(2*((n.natAbs:ℝ)*(26/100))^11/
        (Nat.factorial 11:ℝ)))≤51/1000000000) :
    ‖(C+3*u+S)-(C+3*v+∑ n∈T,B n*r105_taylor10 ((n:ℂ)*v))‖
      ≤2338/1000000 := by
  classical
  have hnInt (n : ℤ) : ‖(n:ℂ)‖=(n.natAbs:ℝ) := by
    cases n with
    | ofNat n => simp
    | negSucc n => simp [Int.cast_negSucc]
  have hm (n : ℤ) (x : ℂ) (hx : ‖x‖≤26/100) :
      ‖(n:ℂ)*x‖≤(n.natAbs:ℝ)*(26/100) := by
    rw [norm_mul,hnInt]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hdom (n : ℤ) : ‖B n*Complex.exp ((n:ℂ)*u)‖≤W n := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left
      ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hm n u hu)))
      (norm_nonneg _)).trans (hW n)
  have htail' := r94_actual_tail T _ W S (2247863/1000000000)
    hseries hWtail (fun n _ => hdom n) htail
  have hf (n : ℤ) (hn : n∈T) :
      ‖B n*(Complex.exp ((n:ℂ)*u)-r105_taylor10 ((n:ℂ)*v))‖≤
        (8028/1000000000)*(n.natAbs:ℝ)*W n+
        ‖B n‖*(2*((n.natAbs:ℝ)*(26/100))^11/(Nat.factorial 11:ℝ)) := by
    have hn' : (n.natAbs:ℝ)≤10 := by exact_mod_cast hT n hn
    have hd : ‖(n:ℂ)*u-(n:ℂ)*v‖≤(n.natAbs:ℝ)*(4014/1000000000) := by
      rw [← mul_sub,norm_mul,hnInt]
      exact mul_le_mul_of_nonneg_left huv (by positivity)
    have hsmall : ‖(n:ℂ)*u-(n:ℂ)*v‖≤1 := by linarith only [hd,hn']
    have hv' := hm n v hv
    have h6 : ‖(n:ℂ)*v‖≤6 := by linarith only [hv',hn']
    have hL : ‖Complex.exp ((n:ℂ)*u)-Complex.exp ((n:ℂ)*v)‖≤
        2*((n.natAbs:ℝ)*(4014/1000000000))*Real.exp ((n.natAbs:ℝ)*(26/100)) :=
      (r94_exp_difference _ _ hsmall).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num))
          (Real.exp_le_exp.mpr hv') (by positivity) (by positivity))
    have hK : ‖Complex.exp ((n:ℂ)*v)-r105_taylor10 ((n:ℂ)*v)‖≤
        2*((n.natAbs:ℝ)*(26/100))^11/(Nat.factorial 11:ℝ) :=
      (r105_taylor10_error _ h6).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv' 11) (by norm_num))
        (by positivity))
    have he : Complex.exp ((n:ℂ)*u)-r105_taylor10 ((n:ℂ)*v)=
        (Complex.exp ((n:ℂ)*u)-Complex.exp ((n:ℂ)*v))+
        (Complex.exp ((n:ℂ)*v)-r105_taylor10 ((n:ℂ)*v)) := by ring
    rw [he,mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      have h := mul_le_mul_of_nonneg_left hL (norm_nonneg (B n))
      have h' := mul_le_mul_of_nonneg_left (hW n)
        (show 0≤(8028/1000000000:ℝ)*(n.natAbs:ℝ) by positivity)
      exact h.trans (by convert h' using 1 <;> ring)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hK (norm_nonneg _)
  have hsum : ‖∑ n∈T,B n*(Complex.exp ((n:ℂ)*u)-r105_taylor10 ((n:ℂ)*v))‖≤
      (8028/1000000000)*(9605/1000)+51/1000000000 := by
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_sum hf
    rw [Finset.sum_add_distrib] at h
    have he : (∑ n∈T,(8028/1000000000:ℝ)*(n.natAbs:ℝ)*W n)=
        (8028/1000000000:ℝ)*(∑ n∈T,(n.natAbs:ℝ)*W n) := by
      simp_rw [mul_assoc]
      rw [Finset.mul_sum]
    rw [he] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hweighted (by norm_num)) hTaylor)
  have he : (C+3*u+S)-(C+3*v+∑ n∈T,B n*r105_taylor10 ((n:ℂ)*v)) =
      (3:ℂ)*(u-v)+(S-∑ n∈T,B n*Complex.exp ((n:ℂ)*u))+
        ∑ n∈T,B n*(Complex.exp ((n:ℂ)*u)-r105_taylor10 ((n:ℂ)*v)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  rw [he]
  have hfirst : ‖(3:ℂ)*(u-v)‖≤3*(4014/1000000000) := by
    rw [norm_mul,show ‖(3:ℂ)‖=3 by norm_num]
    linarith
  have htri := norm_add_le
    ((3:ℂ)*(u-v)+(S-∑ n∈T,B n*Complex.exp ((n:ℂ)*u)))
    (∑ n∈T,B n*(Complex.exp ((n:ℂ)*u)-r105_taylor10 ((n:ℂ)*v)))
  have htri' := norm_add_le ((3:ℂ)*(u-v))
    (S-∑ n∈T,B n*Complex.exp ((n:ℂ)*u))
  linarith only [htri,htri',hfirst,htail',hsum]

end
end NoWanderingDomains

#print axioms NoWanderingDomains.r105_actual_height
#print axioms NoWanderingDomains.r105_actual_composed_series
#print axioms NoWanderingDomains.r105_taylor10_error
#print axioms NoWanderingDomains.r105_G8_approximation
