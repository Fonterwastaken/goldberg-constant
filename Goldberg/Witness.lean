import Goldberg.Model
namespace Goldberg
noncomputable section
open Classical

def witnessF (z : ℂ) : ℂ := (2*z-1)^2

lemma witness_zero (z : ℂ) : witnessF z = 0 ↔ z = (1/2 : ℂ) := by
  constructor
  · intro h
    have hh : (2*z-1)*(2*z-1) = 0 := by simpa [witnessF, pow_two] using h
    rcases mul_eq_zero.mp hh with h0 | h0 <;> linear_combination h0 / 2
  · rintro rfl
    norm_num [witnessF]

lemma witness_one (z : ℂ) : witnessF z = 1 ↔ z = 0 ∨ z = 1 := by
  constructor
  · intro h
    unfold witnessF at h
    have hh : z*(z-1) = 0 := by linear_combination h / 4
    rcases mul_eq_zero.mp hh with h0 | h1
    · exact Or.inl h0
    · right
      linear_combination h1
  · rintro (rfl | rfl) <;> norm_num [witnessF]

lemma half_norm : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by
  have h : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
  rw [h, Complex.norm_real]
  norm_num

lemma half_mem_disk : (1/2 : ℂ) ∈ disk := by
  change dist (1/2 : ℂ) 0 < 1
  rw [dist_zero_right, half_norm]
  norm_num

lemma zero_mem_disk : (0 : ℂ) ∈ disk := by
  change dist (0 : ℂ) 0 < 1
  simp

lemma one_not_mem_disk : (1 : ℂ) ∉ disk := by
  change ¬ dist (1 : ℂ) 0 < 1
  simp [dist_zero_right]

lemma ball_subset_disk (z : ℂ) (e : ℝ) (h : ‖z‖ + e ≤ 1) :
    Metric.ball z e ⊆ disk := by
  intro w hw
  have hh : ‖w-z‖ < e := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have ht : ‖w‖ ≤ ‖w-z‖ + ‖z‖ := by
    calc
      ‖w‖ = ‖w-z+z‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  change dist w 0 < 1
  rw [dist_zero_right]
  linarith

def witnessConfig : Configuration where
  f := witnessF
  holomorphic := by unfold witnessF; fun_prop
  zeros := {(1/2 : ℂ)}
  ones := {0}
  zeros_nonempty := by simp
  ones_nonempty := by simp
  zeros_spec := by
    intro z
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨half_mem_disk, (witness_zero _).2 rfl⟩
    · rintro ⟨_, hz⟩
      exact (witness_zero _).1 hz
  ones_spec := by
    intro z
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨zero_mem_disk, (witness_one _).2 (Or.inl rfl)⟩
    · rintro ⟨hd, hz⟩
      rcases (witness_one _).1 hz with h0 | h1
      · exact h0
      · subst z
        exact False.elim (one_not_mem_disk hd)
  zeroOrder := fun _ => 2
  oneOrder := fun _ => 1
  zero_order := by
    intro z hz
    have hz' : z = (1/2 : ℂ) := Finset.mem_singleton.mp hz
    subst z
    refine ⟨by decide, 1/4, by norm_num, ball_subset_disk _ _ (by rw [half_norm]; norm_num), fun _ => 4, ?_, by norm_num, ?_⟩
    · fun_prop
    · intro w hw
      unfold witnessF
      ring
  one_order := by
    intro z hz
    have hz' : z = (0 : ℂ) := Finset.mem_singleton.mp hz
    subst z
    refine ⟨by decide, 1/2, by norm_num, ball_subset_disk _ _ (by norm_num), fun w => 4*(w-1), ?_, by norm_num, ?_⟩
    · fun_prop
    · intro w hw
      unfold witnessF
      ring
  unequal := by simp

theorem twoPoint_nonempty : TwoPointRadii.Nonempty := by
  classical
  refine ⟨(1/2 : ℝ), witnessConfig, ?_, ?_⟩
  · simp [Configuration.q, witnessConfig]
  · constructor
    · intro z hz
      have hh : z = (1/2 : ℂ) := by simpa [witnessConfig] using hz
      rw [hh, half_norm]
    · intro z hz
      have hh : z = (0 : ℂ) := by simpa [witnessConfig] using hz
      rw [hh]
      norm_num
end
end Goldberg
#print axioms Goldberg.twoPoint_nonempty
