import Goldberg.R23Analytic

namespace Goldberg
noncomputable section
open scoped BigOperators Topology
open Filter

/-- Removal of the two simple zero factors using the actual local
HasOrder data. No global zero-free factor is assumed. -/
theorem two_simple_zero_factorization (f : ℂ → ℂ) (a b : ℂ)
    (hf : DifferentiableOn ℂ f disk) (hab : a ≠ b)
    (ha : HasOrder f 0 a 1) (hb : HasOrder f 0 b 1)
    (hzeros : ∀ z ∈ disk, f z=0 ↔ z=a ∨ z=b) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H disk ∧
      (∀ z ∈ disk, H z ≠ 0) ∧
      ∀ z ∈ disk, f z=(z-a)*(z-b)*H z := by
  obtain ⟨_,ea,hea,hsuba,ga,hga,hga0,hgaeq⟩ := ha
  obtain ⟨_,eb,heb,hsubb,gb,hgb,hgb0,hgbeq⟩ := hb
  have haBall : a ∈ Metric.ball a ea := Metric.mem_ball_self hea
  have hbBall : b ∈ Metric.ball b eb := Metric.mem_ball_self heb
  have had : a∈disk := hsuba haBall
  have hbd : b∈disk := hsubb hbBall
  have hfa : f a=0 := (hzeros a had).2 (Or.inl rfl)
  have hfb : f b=0 := (hzeros b hbd).2 (Or.inr rfl)
  let H : ℂ → ℂ := fun z =>
    if z=a then ga a/(a-b) else if z=b then gb b/(b-a)
    else f z/((z-a)*(z-b))
  have haLocal : H =ᶠ[𝓝 a] fun z => ga z/(z-b) := by
    have hn : ∀ᶠ z : ℂ in 𝓝 a, z≠b :=
      IsOpen.mem_nhds isOpen_compl_singleton (show a∈({b}:Set ℂ)ᶜ by simpa using hab)
    filter_upwards [Metric.isOpen_ball.mem_nhds haBall,hn] with z hz hzb
    by_cases hza : z=a
    · subst z
      simp [H]
    · have heq := hgaeq z hz
      simp only [sub_zero,pow_one] at heq
      simp only [H,if_neg hza,if_neg hzb,heq]
      field_simp [sub_ne_zero.mpr hza,sub_ne_zero.mpr hzb]
      <;> ring
  have hbLocal : H =ᶠ[𝓝 b] fun z => gb z/(z-a) := by
    have hn : ∀ᶠ z : ℂ in 𝓝 b, z≠a :=
      IsOpen.mem_nhds isOpen_compl_singleton (show b∈({a}:Set ℂ)ᶜ by simpa using hab.symm)
    filter_upwards [Metric.isOpen_ball.mem_nhds hbBall,hn] with z hz hza
    by_cases hzb : z=b
    · subst z
      simp [H,hab.symm]
    · have heq := hgbeq z hz
      simp only [sub_zero,pow_one] at heq
      simp only [H,if_neg hza,if_neg hzb,heq]
      field_simp [sub_ne_zero.mpr hza,sub_ne_zero.mpr hzb]
      <;> ring
  have hdiff : DifferentiableOn ℂ H disk := by
    intro z hz
    by_cases hza : z=a
    · subst z
      have hh := (hga.differentiableAt (Metric.isOpen_ball.mem_nhds haBall)).div
        ((differentiableAt_id).sub_const b) (sub_ne_zero.mpr hab)
      exact (hh.congr_of_eventuallyEq haLocal).differentiableWithinAt
    · by_cases hzb : z=b
      · subst z
        have hh := (hgb.differentiableAt (Metric.isOpen_ball.mem_nhds hbBall)).div
          ((differentiableAt_id).sub_const a) (sub_ne_zero.mpr hab.symm)
        exact (hh.congr_of_eventuallyEq hbLocal).differentiableWithinAt
      · have hn1 : ∀ᶠ w : ℂ in 𝓝 z, w≠a :=
          IsOpen.mem_nhds isOpen_compl_singleton (show z∈({a}:Set ℂ)ᶜ by simpa using hza)
        have hn2 : ∀ᶠ w : ℂ in 𝓝 z, w≠b :=
          IsOpen.mem_nhds isOpen_compl_singleton (show z∈({b}:Set ℂ)ᶜ by simpa using hzb)
        have he : H =ᶠ[𝓝 z] fun w => f w/((w-a)*(w-b)) := by
          filter_upwards [hn1,hn2] with w hwa hwb
          simp [H,hwa,hwb]
        have hfd := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
        have hd := hfd.div
          ((differentiableAt_id.sub_const a).mul (differentiableAt_id.sub_const b))
          (mul_ne_zero (sub_ne_zero.mpr hza) (sub_ne_zero.mpr hzb))
        exact (hd.congr_of_eventuallyEq he).differentiableWithinAt
  refine ⟨H,hdiff,?_,?_⟩
  · intro z hz
    by_cases hza : z=a
    · subst z
      simpa [H] using div_ne_zero hga0 (sub_ne_zero.mpr hab)
    · by_cases hzb : z=b
      · subst z
        simpa [H,hab.symm] using div_ne_zero hgb0 (sub_ne_zero.mpr hab.symm)
      · have hfn : f z≠0 := by
          intro h0
          rcases (hzeros z hz).1 h0 with h | h
          · exact hza h
          · exact hzb h
        simpa [H,hza,hzb] using
          div_ne_zero hfn (mul_ne_zero (sub_ne_zero.mpr hza) (sub_ne_zero.mpr hzb))
  · intro z hz
    by_cases hza : z=a
    · subst z
      simp [hfa]
    · by_cases hzb : z=b
      · subst z
        simp [hfb]
      · simp only [H,if_neg hza,if_neg hzb]
        field_simp [sub_ne_zero.mpr hza,sub_ne_zero.mpr hzb]

/-- Pointwise cancellation without division by the critical coordinate t.
In particular the removable expression is valid at t=0. -/
theorem stationary_kernel_identity (x t s : ℂ)
    (h1 : 1-t*x≠0) (h2 : 1-s*t*x≠0) :
    (1+t*x)/(1-t*x)-(1+s*t*x)/(1-s*t*x) =
      2*t*(1-s)*x+2*t^2*x^2*(1/(1-t*x)-s^2/(1-s*t*x)) := by
  have h2' : 1-t*x*s≠0 := by
    intro h
    apply h2
    linear_combination h
  field_simp [h1,h2,h2'] <;> ring

/-- Summing the pointwise cancellation and using the first moment
proves the exact stationary Cauchy-transform identity (R17 §5.2).
The term with s² is important: for s=r² this is r⁴. -/
theorem stationary_moment_identity {ι : Type*} [Fintype ι]
    (x l : ι → ℂ) (t s : ℂ)
    (h1 : ∀ i, 1-t*x i≠0) (h2 : ∀ i, 1-s*t*x i≠0)
    (hm : ∑ i, l i*x i=0) :
    (∑ i, l i*((1+t*x i)/(1-t*x i))) -
      (∑ i, l i*((1+s*t*x i)/(1-s*t*x i))) =
      2*t^2*(∑ i, l i*x i^2*(1/(1-t*x i)-s^2/(1-s*t*x i))) := by
  calc
    _ = ∑ i, l i*((1+t*x i)/(1-t*x i)-(1+s*t*x i)/(1-s*t*x i)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, (2*t*(1-s)*(l i*x i)+
        2*t^2*(l i*x i^2*(1/(1-t*x i)-s^2/(1-s*t*x i)))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [stationary_kernel_identity (x i) t s (h1 i) (h2 i)]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hm,mul_zero,zero_add]

end
end Goldberg
#print axioms Goldberg.two_simple_zero_factorization
#print axioms Goldberg.stationary_kernel_identity
#print axioms Goldberg.stationary_moment_identity
