/-
Adapted from NoWanderingDomains/NormalFamilies/StrongMontel/MontelCaratheodory.lean.
Copyright (c) 2026 Will (Ziang) Li. Apache-2.0.
Pinned revision 0a6497b0cc9ed39a6a705bf013449635894b56d0.
Retain the finite/infinite dichotomy already constructed by the original proof.
-/
import ConfigurationMontel
import Mathlib.Analysis.Normed.Module.Connected

namespace NoWanderingDomains
open Complex Metric Set Filter OnePoint

theorem r83_ball_dichotomy {f : ℕ → ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hol : ∀ n, DifferentiableOn ℂ (f n) (ball c r))
    (homit : ∀ n, ∀ z ∈ ball c r, f n z ≠ 0 ∧ f n z ≠ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (TendstoLocallyUniformlyOn (fun k z => ((f (φ k) z : ℂ̂)))
        (fun _ => (∞ : ℂ̂)) atTop (ball c r) ∨
        ∃ g : ℂ → ℂ, TendstoLocallyUniformlyOn (fun k => f (φ k))
          g atTop (ball c r)) := by
  by_cases hne : (ball c r).Nonempty
  case neg =>
    refine ⟨id, strictMono_id, Or.inl ?_⟩
    intro u _ z hz
    exact absurd (Set.nonempty_of_mem hz) hne
  case pos =>
  have hc : c ∈ ball c r := Metric.mem_ball_self (Metric.nonempty_ball.mp hne)
  -- ### Case-A kernel: values at the center converge to a point of `ℂ ∖ {0, 1}`.
  have caseA : ∀ F : ℕ → ℂ → ℂ, (∀ n, DifferentiableOn ℂ (F n) (ball c r)) →
      (∀ n, ∀ z ∈ ball c r, F n z ≠ 0 ∧ F n z ≠ 1) →
      ∀ a : ℂ, a ≠ 0 → a ≠ 1 → Tendsto (fun n => F n c) atTop (nhds a) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ℂ → ℂ,
        Set.MapsTo G (ball c r) (ball (0 : ℂ) 1) ∧ ContinuousOn G (ball c r) ∧
        TendstoLocallyUniformlyOn (fun k z => F (φ k) z)
          (fun z => modularLambda (G z)) atTop (ball c r) := by
    intro F holF homitF a ha0 ha1 htend
    -- a compact neighborhood of `a` inside `ℂ ∖ {0, 1}`
    have hd0 : 0 < dist a 0 := dist_pos.mpr ha0
    have hd1 : 0 < dist a 1 := dist_pos.mpr ha1
    obtain ⟨δ, hδpos, hδ0, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < dist a 0 ∧ δ < dist a 1 := by
      refine ⟨min (dist a 0) (dist a 1) / 2, half_pos (lt_min hd0 hd1), ?_, ?_⟩
      · have := min_le_left (dist a 0) (dist a 1); linarith
      · have := min_le_right (dist a 0) (dist a 1); linarith
    have hL_omits : ∀ w ∈ closedBall a δ, w ≠ 0 ∧ w ≠ 1 := by
      intro w hw
      rw [Metric.mem_closedBall] at hw
      constructor
      · rintro rfl; rw [dist_comm] at hw; linarith
      · rintro rfl; rw [dist_comm] at hw; linarith
    -- a compact section domain over the compact neighborhood
    obtain ⟨K, hK_cpt, hK_sub, hK_sec⟩ :=
      modularLambda_exists_compact_section (isCompact_closedBall a δ) hL_omits
    -- eventually the central values are in the compact neighborhood
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (htend.eventually_mem (Metric.closedBall_mem_nhds a hδpos))
    -- fibre points in `K` over the (shifted) central values
    choose e he_mem he_eq using fun n : ℕ =>
      hK_sec (F (n + N) c) (hN (n + N) (Nat.le_add_left N n))
    -- holomorphic lifts through `modularLambda` with base points `e n`
    choose Lft hLft_hol hLft_maps hLft_eq hLft_c using fun n : ℕ =>
      modularLambda_exists_holomorphic_lift_ball (holF (n + N)) (homitF (n + N)) hc
        (hK_sub (he_mem n)) (he_eq n)
    -- classical Montel for the lifted family (uniformly bounded by 1)
    have hbdd : LocallyUniformlyBounded {h : ℂ → ℂ | ∃ n, h = Lft n} (ball c r) := by
      intro K' hK' _
      refine ⟨1, ?_⟩
      rintro h ⟨n, rfl⟩ z hz
      exact (mem_ball_zero_iff.mp (hLft_maps n (hK' hz))).le
    have hhol𝓖 : ∀ h ∈ {h : ℂ → ℂ | ∃ n, h = Lft n}, DifferentiableOn ℂ h (ball c r) := by
      rintro h ⟨n, rfl⟩
      exact hLft_hol n
    obtain ⟨ψ, hψ, G, hG⟩ :=
      montel_locallyBounded Metric.isOpen_ball hbdd hhol𝓖 (fun n => ⟨Lft n, n, rfl⟩)
    have hG' : TendstoLocallyUniformlyOn (fun k => Lft (ψ k)) G atTop (ball c r) := hG
    -- the limit `G` is holomorphic with `‖G‖ ≤ 1`, and `G c` lies in the compact `K ⊆ 𝔻`
    have hG_hol : DifferentiableOn ℂ G (ball c r) :=
      hG'.differentiableOn (Filter.Eventually.of_forall fun k => hLft_hol (ψ k))
        Metric.isOpen_ball
    have hG_cont : ContinuousOn G (ball c r) := hG_hol.continuousOn
    have hG_le : ∀ z ∈ ball c r, ‖G z‖ ≤ 1 := by
      intro z hz
      exact le_of_tendsto (hG'.tendsto_at hz).norm
        (Filter.Eventually.of_forall fun k =>
          (mem_ball_zero_iff.mp (hLft_maps (ψ k) hz)).le)
    have hGc_lt : ‖G c‖ < 1 := by
      have hGc_mem : G c ∈ K := by
        refine hK_cpt.isClosed.mem_of_tendsto (hG'.tendsto_at hc)
          (Filter.Eventually.of_forall fun k => ?_)
        rw [hLft_c (ψ k)]
        exact he_mem (ψ k)
      exact mem_ball_zero_iff.mp (hK_sub hGc_mem)
    -- maximum principle: `G` maps the ball into the open disk
    have hG_maps : Set.MapsTo G (ball c r) (ball (0 : ℂ) 1) := by
      intro z hz
      rw [mem_ball_zero_iff]
      rcases lt_or_eq_of_le (hG_le z hz) with hlt | heq1
      · exact hlt
      · exfalso
        have hmax : IsMaxOn (norm ∘ G) (ball c r) z := by
          rw [isMaxOn_iff]
          intro w hw
          exact (hG_le w hw).trans_eq heq1.symm
        have heqG := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          ((convex_ball c r).isPreconnected) Metric.isOpen_ball hG_hol hz hmax
        have hGcz : G c = G z := heqG hc
        rw [hGcz, heq1] at hGc_lt
        exact lt_irrefl _ hGc_lt
    -- push the limit down through `modularLambda`
    have hTLU_lam : TendstoLocallyUniformlyOn (fun k z => modularLambda (Lft (ψ k) z))
        (fun z => modularLambda (G z)) atTop (ball c r) :=
      tendstoLocallyUniformlyOn_modularLambda_comp Metric.isOpen_ball
        (fun k => hLft_maps (ψ k)) hG_maps hG_cont hG'
    refine ⟨fun k => ψ k + N, hψ.add_const N, G, hG_maps, hG_cont, ?_⟩
    exact hTLU_lam.congr fun k z hz => hLft_eq (ψ k) z hz
  -- ### Key-0 kernel: values at the center converge to `0`; the square-root trick.
  have key0 : ∀ F : ℕ → ℂ → ℂ, (∀ n, DifferentiableOn ℂ (F n) (ball c r)) →
      (∀ n, ∀ z ∈ ball c r, F n z ≠ 0 ∧ F n z ≠ 1) →
      Tendsto (fun n => F n c) atTop (nhds (0 : ℂ)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformlyOn (fun k z => F (φ k) z) (fun _ => (0 : ℂ))
          atTop (ball c r) := by
    intro F holF homitF htendF
    -- holomorphic logarithms, hence square roots `exp (g/2)`
    choose g hg_hol hg_exp using fun n : ℕ =>
      exists_log_of_ball_of_ne_zero (holF n) (fun z hz => (homitF n z hz).1)
    have hs_sq : ∀ n, ∀ z ∈ ball c r, Complex.exp (g n z / 2) ^ 2 = F n z := by
      intro n z hz
      rw [sq, ← Complex.exp_add, add_halves]
      exact hg_exp n z hz
    -- the family `m = (s + 1) / 2` omits `0, 1` and tends to `1/2` at the center
    have hM_hol : ∀ n, DifferentiableOn ℂ
        ((fun n z => (Complex.exp (g n z / 2) + 1) / 2) n) (ball c r) :=
      fun n => (DifferentiableOn.add_const 1 ((hg_hol n).div_const 2).cexp).div_const 2
    have hM_omit : ∀ n, ∀ z ∈ ball c r,
        (fun n z => (Complex.exp (g n z / 2) + 1) / 2) n z ≠ 0 ∧
        (fun n z => (Complex.exp (g n z / 2) + 1) / 2) n z ≠ 1 := by
      intro n z hz
      constructor
      · intro h0
        have hs : Complex.exp (g n z / 2) = -1 := by
          have h0' : (Complex.exp (g n z / 2) + 1) / 2 = 0 := h0
          linear_combination 2 * h0'
        have : F n z = 1 := by rw [← hs_sq n z hz, hs]; norm_num
        exact (homitF n z hz).2 this
      · intro h1
        have hs : Complex.exp (g n z / 2) = 1 := by
          have h1' : (Complex.exp (g n z / 2) + 1) / 2 = 1 := h1
          linear_combination 2 * h1'
        have : F n z = 1 := by rw [← hs_sq n z hz, hs]; norm_num
        exact (homitF n z hz).2 this
    have hM_tend : Tendsto (fun n => (Complex.exp (g n c / 2) + 1) / 2) atTop
        (nhds ((1 : ℂ) / 2)) := by
      have hs_tend : Tendsto (fun n => Complex.exp (g n c / 2)) atTop (nhds (0 : ℂ)) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm_eq : ∀ n, ‖Complex.exp (g n c / 2)‖ = Real.sqrt ‖F n c‖ := by
          intro n
          rw [← hs_sq n c hc, norm_pow, Real.sqrt_sq (norm_nonneg _)]
        have hFnorm : Tendsto (fun n => ‖F n c‖) atTop (nhds (0 : ℝ)) :=
          tendsto_zero_iff_norm_tendsto_zero.mp htendF
        have hsqrt : Tendsto (fun n => Real.sqrt ‖F n c‖) atTop (nhds (0 : ℝ)) := by
          have := (Real.continuous_sqrt.tendsto 0).comp hFnorm
          simpa [Real.sqrt_zero] using! this
        exact hsqrt.congr fun n => (hnorm_eq n).symm
      have := (hs_tend.add_const 1).div_const 2
      have h02 : ((0 : ℂ) + 1) / 2 = 1 / 2 := by norm_num
      rwa [h02] at this
    -- Case A applied to the `m` family with limit value `1/2 ∉ {0, 1}`
    obtain ⟨ψ, hψ, G, hG_maps, hG_cont, hTLU_M⟩ :=
      caseA (fun n z => (Complex.exp (g n z / 2) + 1) / 2) hM_hol hM_omit
        ((1 : ℂ) / 2) (by norm_num) (by norm_num) hM_tend
    have hTLU_M' : TendstoLocallyUniformlyOn
        (fun k z => (Complex.exp (g (ψ k) z / 2) + 1) / 2)
        (fun z => modularLambda (G z)) atTop (ball c r) := hTLU_M
    -- the limit takes the value `1/2` at the center
    have hHc : modularLambda (G c) = 1 / 2 := by
      refine tendsto_nhds_unique (hTLU_M'.tendsto_at hc) ?_
      exact hM_tend.comp hψ.tendsto_atTop
    have hH_cont : ContinuousOn (fun z => modularLambda (G z)) (ball c r) :=
      modularLambda_differentiableOn.continuousOn.comp hG_cont hG_maps
    -- the affine renormalization `2m - 1 = s` converges locally uniformly
    have hUC : UniformContinuous fun w : ℂ => 2 * w - 1 := by
      have h1 : UniformContinuous fun w : ℂ => (2 : ℂ) • w :=
        uniformContinuous_const_smul (2 : ℂ)
      simpa [smul_eq_mul] using h1.sub uniformContinuous_const
    have hTLU_A : TendstoLocallyUniformlyOn
        (fun k z => 2 * ((Complex.exp (g (ψ k) z / 2) + 1) / 2) - 1)
        (fun z => 2 * modularLambda (G z) - 1) atTop (ball c r) :=
      hurwitz4 hTLU_M' hUC
    -- squares converge locally uniformly: `F ∘ ψ → (2λ∘G - 1)²`
    have hTLU_sq : TendstoLocallyUniformlyOn (fun k z => F (ψ k) z)
        (fun z => (2 * modularLambda (G z) - 1) * (2 * modularLambda (G z) - 1))
        atTop (ball c r) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
      intro K hK hKc
      have hA_unif : TendstoUniformlyOn
          (fun k z => 2 * ((Complex.exp (g (ψ k) z / 2) + 1) / 2) - 1)
          (fun z => 2 * modularLambda (G z) - 1) atTop K :=
        (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).1
          hTLU_A K hK hKc
      have ha_cont : ContinuousOn (fun z => 2 * modularLambda (G z) - 1) K :=
        (continuousOn_const.mul (hH_cont.mono hK)).sub continuousOn_const
      have hmul := hA_unif.mul_of_compact hA_unif ha_cont ha_cont hKc
      refine hmul.congr (Filter.Eventually.of_forall fun k z hz => ?_)
      change (2 * ((Complex.exp (g (ψ k) z / 2) + 1) / 2) - 1) *
          (2 * ((Complex.exp (g (ψ k) z / 2) + 1) / 2) - 1) = F (ψ k) z
      rw [show (2 : ℂ) * ((Complex.exp (g (ψ k) z / 2) + 1) / 2) - 1
            = Complex.exp (g (ψ k) z / 2) by ring, ← sq]
      exact hs_sq (ψ k) z (hK hz)
    -- Hurwitz: the limit vanishes at `c`, hence identically
    have hvanish : ∀ z ∈ ball c r,
        (2 * modularLambda (G z) - 1) * (2 * modularLambda (G z) - 1) = 0 := by
      refine eqOn_zero_of_tendstoLocallyUniformlyOn_of_ne_zero Metric.isOpen_ball
        ((convex_ball c r).isPreconnected) (fun k => holF (ψ k))
        (fun k z hz => (homitF (ψ k) z hz).1) hTLU_sq hc ?_
      show (2 * modularLambda (G c) - 1) * (2 * modularLambda (G c) - 1) = 0
      rw [hHc]
      norm_num
    exact ⟨ψ, hψ, hTLU_sq.congr_right fun z hz => hvanish z hz⟩
  -- ### Extraction of a sphere-convergent subsequence of central values.
  obtain ⟨α, -, σ, hσ, hα⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n => ((f n c : ℂ̂))) fun n => Set.mem_univ _
  rcases α with _ | a
  · -- `α = ∞`: pass to reciprocals, which tend to `0` at the center
    have hcb : Tendsto (fun k => f (σ k) c) atTop (Bornology.cobounded ℂ) := by
      have h1 : Tendsto (fun k => ((f (σ k) c : ℂ̂))) atTop (nhds (∞ : ℂ̂)) := hα
      have h2 : Tendsto (fun k => f (σ k) c) atTop
          (Filter.comap ((↑) : ℂ → ℂ̂) (nhds (∞ : ℂ̂))) := tendsto_comap_iff.mpr h1
      rwa [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact,
        ← Metric.cobounded_eq_cocompact] at h2
    have htend_inv : Tendsto (fun k => (f (σ k) c)⁻¹) atTop (nhds (0 : ℂ)) :=
      tendsto_inv₀_cobounded.comp hcb
    obtain ⟨ψ, hψ, hT0⟩ := key0 (fun k z => (f (σ k) z)⁻¹)
      (fun k => (hol (σ k)).inv fun z hz => (homit (σ k) z hz).1)
      (fun k z hz => ⟨inv_ne_zero (homit (σ k) z hz).1,
        fun h1 => (homit (σ k) z hz).2 (inv_eq_one.mp h1)⟩)
      htend_inv
    refine ⟨σ ∘ ψ, hσ.comp hψ, Or.inl ?_⟩
    exact tendstoLocallyUniformlyOn_infty_of_inv
      (fun k z hz => mul_inv_cancel₀ (homit (σ (ψ k)) z hz).1) hT0
  · -- `α = a` finite
    have htendC : Tendsto (fun k => f (σ k) c) atTop (nhds a) := by
      rw [OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
      exact hα
    by_cases ha0 : a = 0
    · -- `a = 0`: apply the key-0 kernel directly
      subst ha0
      obtain ⟨ψ, hψ, hT0⟩ :=
        key0 (fun k => f (σ k)) (fun k => hol (σ k)) (fun k => homit (σ k)) htendC
      exact ⟨σ ∘ ψ, hσ.comp hψ, Or.inr ⟨fun _ => (0 : ℂ),
        hT0⟩⟩
    by_cases ha1 : a = 1
    · -- `a = 1`: apply the key-0 kernel to `1 - f`
      subst ha1
      have htend1 : Tendsto (fun k => 1 - f (σ k) c) atTop (nhds (0 : ℂ)) := by
        have h1 : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (nhds (1 : ℂ)) := tendsto_const_nhds
        have h2 := h1.sub htendC
        rwa [sub_self] at h2
      obtain ⟨ψ, hψ, hT0⟩ := key0 (fun k z => 1 - f (σ k) z)
        (fun k => (hol (σ k)).const_sub 1)
        (fun k z hz => ⟨sub_ne_zero.mpr (Ne.symm (homit (σ k) z hz).2),
          fun h1 => (homit (σ k) z hz).1 (by linear_combination -h1)⟩)
        htend1
      have hTLU1 : TendstoLocallyUniformlyOn (fun k z => f (σ (ψ k)) z)
          (fun _ => (1 : ℂ)) atTop (ball c r) := by
        have h2 : TendstoLocallyUniformlyOn (fun k z => 1 - (1 - f (σ (ψ k)) z))
            (fun _ => 1 - (0 : ℂ)) atTop (ball c r) :=
          hurwitz4 hT0 (uniformContinuous_const.sub uniformContinuous_id)
        refine (h2.congr fun k z _ => by ring).congr_right fun z _ => by norm_num
      exact ⟨σ ∘ ψ, hσ.comp hψ, Or.inr ⟨fun _ => (1 : ℂ),
        hTLU1⟩⟩
    · -- `a ∉ {0, 1}`: the Case-A kernel applies
      obtain ⟨ψ, hψ, G, _, _, hT⟩ :=
        caseA (fun k => f (σ k)) (fun k => hol (σ k)) (fun k => homit (σ k))
          a ha0 ha1 htendC
      exact ⟨σ ∘ ψ, hσ.comp hψ, Or.inr ⟨fun z => modularLambda (G z),
        hT⟩⟩



/-- Any spherical limit of actual holomorphic maps omitting 0 and 1
has, locally, either only finite values or only infinite values.
The local subsequence is used solely to identify the original limit. -/
theorem r83_limit_local {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ̂} {U : Set ℂ}
    (hU : IsOpen U) (hf : ∀ n,DifferentiableOn ℂ (f n) U)
    (ho : ∀ n z,z∈U → f n z≠0 ∧ f n z≠1)
    (hlim : TendstoLocallyUniformlyOn (fun n z => (f n z:ℂ̂)) g atTop U)
    (z : ℂ) (hz : z∈U) :
    ∃ r : ℝ, 0<r ∧ ball z r ⊆ U ∧
      ((∀ w∈ball z r,g w=∞) ∨ (∀ w∈ball z r,g w≠∞)) := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨φ,hφ,h⟩ := r83_ball_dichotomy (fun n => (hf n).mono hsub)
    (fun n w hw => ho n w (hsub hw))
  refine ⟨r,hr,hsub,?_⟩
  rcases h with h|⟨F,hF⟩
  · left
    intro w hw
    exact tendsto_nhds_unique ((hlim.tendsto_at (hsub hw)).comp hφ.tendsto_atTop)
      (h.tendsto_at hw)
  · right
    intro w hw
    have he := tendsto_nhds_unique ((hlim.tendsto_at (hsub hw)).comp hφ.tendsto_atTop)
      ((tendstoLocallyUniformlyOn_coe hF).tendsto_at hw)
    rw [he]
    exact OnePoint.coe_ne_infty _

/-- Spherical limit finite on an enclosing circle, using only
the actual boundary obstruction to uniform escape. The obstruction
is supplied for Goldberg configurations by R46InfinityExclusion. -/
theorem r83_no_infty_on_circle {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ̂} {U : Set ℂ}
    (hU : IsOpen U) (hf : ∀ n,DifferentiableOn ℂ (f n) U)
    (ho : ∀ n z,z∈U → f n z≠0 ∧ f n z≠1)
    (hlim : TendstoLocallyUniformlyOn (fun n z => (f n z:ℂ̂)) g atTop U)
    (R : ℝ) (hR : 0<R) (hsub : sphere (0:ℂ) R ⊆ U)
    (hboundary : ∀ n,∃ z∈sphere (0:ℂ) R,‖f n z‖≤1) :
    ∀ z∈sphere (0:ℂ) R,g z≠∞ := by
  let V : Set ℂ := {z | z∈U ∧ g z=∞}
  let W : Set ℂ := {z | z∈U ∧ g z≠∞}
  have hV : IsOpen V := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r,hr,hs,h⟩ := r83_limit_local hU hf ho hlim z hz.1
    refine ⟨r,hr,?_⟩
    rcases h with h|h
    · exact fun w hw => ⟨hs hw,h w hw⟩
    · exact False.elim (h z (mem_ball_self hr) hz.2)
  have hW : IsOpen W := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r,hr,hs,h⟩ := r83_limit_local hU hf ho hlim z hz.1
    refine ⟨r,hr,?_⟩
    rcases h with h|h
    · exact False.elim (hz.2 (h z (mem_ball_self hr)))
    · exact fun w hw => ⟨hs hw,h w hw⟩
  have hdis : Disjoint V W := by
    rw [Set.disjoint_left]
    exact fun z hz hw => hw.2 hz.2
  have hcov : sphere (0:ℂ) R ⊆ V ∪ W := by
    intro z hz
    by_cases h : g z=∞
    · exact Or.inl ⟨hsub hz,h⟩
    · exact Or.inr ⟨hsub hz,h⟩
  have hconn : IsPreconnected (sphere (0:ℂ) R) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 R
  rcases hconn.subset_or_subset hV hW hdis hcov with hbad|hgood
  · exfalso
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim
      (sphere (0:ℂ) R) hsub (isCompact_sphere _ _)
    have hε := (Metric.tendstoUniformlyOn_iff.mp hu) 1 (by norm_num)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hε
    obtain ⟨z,hz,hzN⟩ := hboundary N
    have hh := hN N le_rfl z hz
    have hz' : g z=∞ := (hbad hz).2
    rw [hz'] at hh
    have hd : dist ((f N z:ℂ):ℂ̂) (∞:ℂ̂)=chordalDistInfty (f N z) := rfl
    have hdist : dist ((f N z:ℂ):ℂ̂) (∞:ℂ̂)<1 := by
      simpa only [dist_comm] using hh
    rw [hd,chordalDistInfty] at hdist
    have hpos : 0<Real.sqrt (1+‖f N z‖^2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : (Real.sqrt (1+‖f N z‖^2))^2=1+‖f N z‖^2 := Real.sq_sqrt (by positivity)
    have hlt := (div_lt_iff₀ hpos).mp hdist
    have hzsq := pow_le_pow_left₀ (norm_nonneg _) hzN 2
    nlinarith only [hlt,hsq,hzsq,sq_nonneg (Real.sqrt (1+‖f N z‖^2)-2)]
  · exact fun z hz => (hgood hz).2


end NoWanderingDomains

#print axioms NoWanderingDomains.r83_ball_dichotomy

#print axioms NoWanderingDomains.r83_limit_local
#print axioms NoWanderingDomains.r83_no_infty_on_circle
