import Goldberg.Problem1b
import Goldberg.Problem1bSharp

/- Actual radius-constrained class and supremum. The final reduction is explicitly
   conditional on the two analytic estimates proved in the paper manuscript. -/
namespace Goldberg1bRadius
open Goldberg1b
open Goldberg1bSharp

def RadiusClass (r : ℝ) (f : ℂ → ℂ) : Prop :=
  CountedAdmissible f ∧ ∀ z ∈ Goldberg1b.disk, f z = 1 → ‖z‖ ≤ r

def Values (r : ℝ) : Set ℝ :=
  {d | ∃ f : ℂ → ℂ, RadiusClass r f ∧ d = ‖deriv f 0‖}

noncomputable def M (r : ℝ) : ℝ := sSup (Values r)

theorem values_mono {r s : ℝ} (h : r ≤ s) : Values r ⊆ Values s := by
  rintro d ⟨f, ⟨hf, hr⟩, hd⟩
  exact ⟨f, ⟨hf, fun z hz h1 => le_trans (hr z hz h1) h⟩, hd⟩

theorem M_mono {r s : ℝ} (h : r ≤ s) (hn : (Values r).Nonempty)
    (hb : BddAbove (Values s)) : M r ≤ M s := by
  apply csSup_le hn
  intro d hd
  exact le_csSup hb (values_mono h hd)

theorem quadratic_radius_lower (r : ℝ) (hr : 1/2 < r) (hr1 : r < 1) :
    1/(r*(1-r)) ∈ Values r := by
  classical
  let a : ℝ := 1-r
  let b : ℝ := r
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hb1 : b < 1 := hr1
  have hab : a < b := by dsimp [a,b]; linarith
  have hs : a+b=1 := by dsimp [a,b]; ring
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have habC : (a : ℂ) ≠ (b : ℂ) := by exact_mod_cast (ne_of_lt hab)
  have hsC : (a : ℂ)+(b : ℂ)=1 := by exact_mod_cast hs
  have had : (a : ℂ) ∈ Goldberg1b.disk := by
    change ‖(a : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact ha1
  have hbd : (b : ℂ) ∈ Goldberg1b.disk := by
    change ‖(b : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    exact hb1
  have hval : deriv (p (a : ℂ) (b : ℂ)) 0 = (((a+b)/(a*b) : ℝ) : ℂ) := by
    simpa only [mul_zero, sub_zero, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add]
      using (p_deriv (a : ℂ) (b : ℂ) 0).deriv
  have hpos : 0 < (a+b)/(a*b) := div_pos (add_pos ha hb) (mul_pos ha hb)
  have hd : Differentiable ℂ (p (a : ℂ) (b : ℂ)) :=
    fun z => (p_deriv (a : ℂ) (b : ℂ) z).differentiableAt
  refine ⟨p (a : ℂ) (b : ℂ), ⟨?_, ?_⟩, ?_⟩
  · refine ⟨hd.differentiableOn,
      by simp [p], ?_, p_order_zero _ _ haC hbC (by rw [hsC]; norm_num), ?_,
      {(a : ℂ),(b : ℂ)}, fun _ => 1, ?_, ?_, ?_⟩
    · rw [hval]
      exact_mod_cast hpos.ne'
    · intro z hz h0
      rcases (p_zero_iff _ _ _ haC hbC).mp h0 with h | h
      · exact h
      · rw [hsC] at h
        rw [h] at hz
        change ‖(1 : ℂ)‖ < 1 at hz
        norm_num at hz
    · intro z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨had, (p_one_iff _ _ _ haC hbC).2 (Or.inl rfl)⟩
        · exact ⟨hbd, (p_one_iff _ _ _ haC hbC).2 (Or.inr rfl)⟩
      · rintro ⟨_, h1⟩
        exact (p_one_iff _ _ _ haC hbC).1 h1
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨Nat.zero_lt_one, p_order_one_a _ _ haC hbC habC⟩
      · exact ⟨Nat.zero_lt_one, p_order_one_b _ _ haC hbC habC⟩
    · simp [habC]
  · intro z _ h1
    rcases (p_one_iff _ _ _ haC hbC).mp h1 with h | h
    · rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      dsimp [a]
      linarith
    · rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
      exact le_rfl
  · rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, hs]
    dsimp [a,b]
    rw [mul_comm r (1-r)]

theorem positive_M (r : ℝ) (hr : 1/2 < r) (hr1 : r < 1)
    (hb : BddAbove (Values r)) : 0 < M r := by
  apply lt_of_lt_of_le _ (le_csSup hb (quadratic_radius_lower r hr hr1))
  have h0 : 0 < r := by linarith
  exact one_div_pos.mpr (mul_pos h0 (sub_pos.mpr hr1))

/-- Uniform estimate delivered by the analytic upper-bound argument, before
    the auxiliary diameter parameter x tends to 1. -/
def UpperInput : Prop :=
  ∀ c x : ℝ, 0 < c → c < x → x < 1 → ∀ e : ℝ, 0 < e →
    ∃ R : ℝ, R < 1 ∧ ∀ r : ℝ, R < r → r < 1 →
      ∀ f : ℂ → ℂ, RadiusClass r f →
        (1-r)*Real.log ‖deriv f 0‖ ≤ Real.pi^2*upperFactor c x + e

/-- Uniform witness estimates delivered by the perturbed cyclic-cover construction. -/
def LowerInput : Prop :=
  ∀ η v : ℝ, 0 < η → η < 1 → 0 < v → v < 1 → ∀ e : ℝ, 0 < e →
    ∃ R : ℝ, R < 1 ∧ ∀ r : ℝ, R < r → r < 1 →
      ∃ f : ℂ → ℂ, RadiusClass r f ∧
        Real.pi^2*(1-η)*v - e ≤ (1-r)*Real.log ‖deriv f 0‖

/-- Epsilon-form of the left limit at 1, with the actual supremum M.
    The analytic estimates remain named hypotheses, not axioms. -/
theorem sharp_limit_of_analytic_estimates (hu : UpperInput) (hl : LowerInput) :
    ∀ e : ℝ, 0 < e → ∃ R : ℝ, R < 1 ∧
      ∀ r : ℝ, R < r → r < 1 →
        |(1-r)*Real.log (M r)-Real.pi^2| < e := by
  intro e he
  let K := Real.pi^2
  have hK : 0 < K := by dsimp [K]; positivity
  have he4 : 0 < e/4 := by positivity
  obtain ⟨x,hcx,hx,hfac⟩ :=
    upper_factor_attains (1/2) (e/(4*K)) (by norm_num) (by norm_num) (by positivity)
  have hprod : (e/(4*K))*(4*K)=e := by field_simp [hK.ne']
  have hfac' : K*upperFactor (1/2) x=K+e/4 := by rw [hfac]; nlinarith
  obtain ⟨Ru,hRu,huR⟩ := hu (1/2) x (by norm_num) hcx hx (e/4) he4
  have hchoose : ∃ η v : ℝ, 0 < η ∧ η < 1 ∧ 0 < v ∧ v < 1 ∧
      K-e/4 < K*(1-η)*v := by
    by_contra hn
    have h : ∀ η v : ℝ, 0 < η → η < 1 → 0 < v → v < 1 →
        K*(1-η)*v ≤ K-e/4 := by
      intro η v hη hη1 hv hv1
      exact le_of_not_gt (fun hgap => hn ⟨η,v,hη,hη1,hv,hv1,hgap⟩)
    have hh := lower_endpoint K (K-e/4) hK h
    linarith
  obtain ⟨η,v,hη,hη1,hv,hv1,hgap⟩ := hchoose
  obtain ⟨Rl,hRl,hlR⟩ := hl η v hη hη1 hv hv1 (e/4) he4
  let R := max (max Ru Rl) (1/2)
  have hR : R < 1 := max_lt (max_lt hRu hRl) (by norm_num)
  refine ⟨R,hR,?_⟩
  intro r hr hr1
  have hrU : Ru < r := lt_of_le_of_lt (le_trans (le_max_left Ru Rl) (le_max_left _ _)) hr
  have hrL : Rl < r := lt_of_le_of_lt (le_trans (le_max_right Ru Rl) (le_max_left _ _)) hr
  have hr2 : 1/2 < r := lt_of_le_of_lt (le_max_right _ _) hr
  have hδ : 0 < 1-r := sub_pos.mpr hr1
  have hnonempty : (Values r).Nonempty := ⟨_,quadratic_radius_lower r hr2 hr1⟩
  have hbound : ∀ d ∈ Values r, d ≤ Real.exp ((K+e/2)/(1-r)) := by
    intro d hd
    rcases hd with ⟨f,hf,rfl⟩
    have hdpos : 0 < ‖deriv f 0‖ := norm_pos_iff.mpr hf.1.2.2.1
    have hh := huR r hrU hr1 f hf
    change (1-r)*Real.log ‖deriv f 0‖ ≤ K*upperFactor (1/2) x + e/4 at hh
    rw [hfac'] at hh
    have hlog : Real.log ‖deriv f 0‖ ≤ (K+e/2)/(1-r) := by
      apply (le_div_iff₀ hδ).mpr
      linarith
    rw [← Real.exp_log hdpos]
    exact Real.exp_le_exp.mpr hlog
  have hb : BddAbove (Values r) := ⟨_,hbound⟩
  have hM : 0 < M r := positive_M r hr2 hr1 hb
  have hMle : M r ≤ Real.exp ((K+e/2)/(1-r)) := csSup_le hnonempty hbound
  have hlogU := Real.log_le_log hM hMle
  rw [Real.log_exp] at hlogU
  have hU := (le_div_iff₀ hδ).mp hlogU
  obtain ⟨f,hf,hfbound⟩ := hlR r hrL hr1
  have hfpos : 0 < ‖deriv f 0‖ := norm_pos_iff.mpr hf.1.2.2.1
  have hfle : ‖deriv f 0‖ ≤ M r := le_csSup hb ⟨f,hf,rfl⟩
  have hL := mul_le_mul_of_nonneg_left (Real.log_le_log hfpos hfle) hδ.le
  change K*(1-η)*v-e/4 ≤ (1-r)*Real.log ‖deriv f 0‖ at hfbound
  change |(1-r)*Real.log (M r)-K| < e
  apply abs_lt.mpr
  constructor <;> linarith

end Goldberg1bRadius

#print axioms Goldberg1bRadius.quadratic_radius_lower
#print axioms Goldberg1bRadius.M_mono
#print axioms Goldberg1bRadius.positive_M
#print axioms Goldberg1bRadius.sharp_limit_of_analytic_estimates
