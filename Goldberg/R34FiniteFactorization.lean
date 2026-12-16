import Goldberg.R24Factorization

namespace Goldberg
noncomputable section
open scoped BigOperators Topology
open Filter

def zeroPolynomial (s : Finset ℂ) (k : ℂ → ℕ) (z : ℂ) : ℂ :=
  ∏ a ∈ s, (z-a)^k a

theorem zeroPolynomial_diff (s : Finset ℂ) (k : ℂ → ℕ) :
    Differentiable ℂ (zeroPolynomial s k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have he : zeroPolynomial ∅ k = (fun _ : ℂ => (1:ℂ)) := by
        funext z
        simp [zeroPolynomial]
      rw [he]
      exact differentiable_const (1:ℂ)
  | insert a s ha ih =>
      have he : zeroPolynomial (insert a s) k =
          fun z => (z-a)^k a * zeroPolynomial s k z := by
        funext z
        simp [zeroPolynomial,Finset.prod_insert ha]
      rw [he]
      exact ((differentiable_id.sub_const a).pow _).mul ih

theorem zeroPolynomial_ne (s : Finset ℂ) (k : ℂ → ℕ) (z : ℂ)
    (hz : z ∉ s) : zeroPolynomial s k z ≠ 0 := by
  classical
  unfold zeroPolynomial
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  apply pow_ne_zero
  apply sub_ne_zero.mpr
  intro e
  exact hz (by simpa [e] using ha)

theorem zeroPolynomial_erase (s : Finset ℂ) (k : ℂ → ℕ)
    (a z : ℂ) (ha : a ∈ s) :
    zeroPolynomial s k z = zeroPolynomial (s.erase a) k z * (z-a)^k a := by
  classical
  exact (Finset.prod_erase_mul s (fun b => (z-b)^k b) ha).symm

/-- Holomorphic removal of all finite zero factors, with arbitrary positive
orders supplied by the actual local HasOrder witnesses. -/
theorem finite_zero_factorization (f : ℂ → ℂ) (s : Finset ℂ)
    (k : ℂ → ℕ) (hf : DifferentiableOn ℂ f disk)
    (hzeros : ∀ z ∈ disk, f z=0 ↔ z∈s)
    (horder : ∀ a ∈ s, HasOrder f 0 a (k a)) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H disk ∧
      (∀ z ∈ disk, H z≠0) ∧
      ∀ z ∈ disk, f z=zeroPolynomial s k z * H z := by
  classical
  choose e he hsub g hgd hg0 hgeq using (fun a ha => (horder a ha).2)
  let H : ℂ → ℂ := fun z =>
    if h : z∈s then g z h z / zeroPolynomial (s.erase z) k z
    else f z / zeroPolynomial s k z
  have hoff : ∀ z ∉ s, H =ᶠ[𝓝 z] fun w => f w / zeroPolynomial s k w := by
    intro z hz
    have hclosed : IsClosed (↑s : Set ℂ) := s.finite_toSet.isClosed
    have hn : ∀ᶠ w in 𝓝 z, w∉s :=
      hclosed.isOpen_compl.mem_nhds (show z∈(↑s:Set ℂ)ᶜ from hz)
    filter_upwards [hn] with w hw
    simp [H,hw]
  have hlocal : ∀ a (ha : a∈s),
      H =ᶠ[𝓝 a] fun z => g a ha z / zeroPolynomial (s.erase a) k z := by
    intro a ha
    have haBall : a∈Metric.ball a (e a ha) := Metric.mem_ball_self (he a ha)
    have hclosed : IsClosed (↑(s.erase a):Set ℂ) := (s.erase a).finite_toSet.isClosed
    have hn : ∀ᶠ z in 𝓝 a, z∉s.erase a :=
      hclosed.isOpen_compl.mem_nhds (show a∈(↑(s.erase a):Set ℂ)ᶜ by simp)
    filter_upwards [Metric.isOpen_ball.mem_nhds haBall,hn] with z hz hne
    by_cases hza : z=a
    · subst z
      simp [H,ha]
    · have hzs : z∉s := fun hzmem => hne (Finset.mem_erase.mpr ⟨hza,hzmem⟩)
      have hfg := hgeq a ha z hz
      simp only [sub_zero] at hfg
      simp only [H,dif_neg hzs]
      rw [hfg,zeroPolynomial_erase s k a z ha]
      field_simp [zeroPolynomial_ne (s.erase a) k z hne,
        pow_ne_zero (k a) (sub_ne_zero.mpr hza)]
      <;> ring
  refine ⟨H,?_,?_,?_⟩
  · intro z hz
    by_cases hs : z∈s
    · have hzball : z ∈ Metric.ball z (e z hs) := Metric.mem_ball_self (he z hs)
      have hgd' := (hgd z hs).differentiableAt (Metric.isOpen_ball.mem_nhds hzball)
      have hd := hgd'.div (zeroPolynomial_diff (s.erase z) k z)
        (zeroPolynomial_ne (s.erase z) k z (by simp))
      exact (hd.congr_of_eventuallyEq (hlocal z hs)).differentiableWithinAt
    · have hfd := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
      have hd := hfd.div (zeroPolynomial_diff s k z) (zeroPolynomial_ne s k z hs)
      exact (hd.congr_of_eventuallyEq (hoff z hs)).differentiableWithinAt
  · intro z hz
    by_cases hs : z∈s
    · simpa [H,hs] using div_ne_zero (hg0 z hs)
        (zeroPolynomial_ne (s.erase z) k z (by simp))
    · have hfn : f z≠0 := fun h => hs ((hzeros z hz).1 h)
      simpa [H,hs] using div_ne_zero hfn (zeroPolynomial_ne s k z hs)
  · intro z hz
    by_cases hs : z∈s
    · have h0 := (hzeros z hz).2 hs
      have hp : zeroPolynomial s k z=0 := by
        rw [zeroPolynomial_erase s k z z hs,sub_self,zero_pow (ne_of_gt (horder z hs).1),mul_zero]
      rw [h0,hp,zero_mul]
    · simp only [H,dif_neg hs]
      field_simp [zeroPolynomial_ne s k z hs]

/-- Specialization to the exact original finite-fibre model. -/
theorem Configuration.zero_factorization (c : Configuration) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H disk ∧
      (∀ z ∈ disk, H z≠0) ∧
      ∀ z ∈ disk, c.f z=zeroPolynomial c.zeros c.zeroOrder z * H z := by
  apply finite_zero_factorization c.f c.zeros c.zeroOrder c.holomorphic
  · intro z hz
    exact ⟨fun h => (c.zeros_spec z).2 ⟨hz,h⟩,fun h => ((c.zeros_spec z).1 h).2⟩
  · exact c.zero_order

end
end Goldberg

#print axioms Goldberg.zeroPolynomial_diff
#print axioms Goldberg.zeroPolynomial_ne
#print axioms Goldberg.zeroPolynomial_erase
#print axioms Goldberg.finite_zero_factorization
#print axioms Goldberg.Configuration.zero_factorization
