import Uniruledness.AbelianCover.SmoothODEInitialData

/-! Joint smoothness in initial data and time for an autonomous ODE. -/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two continuous solutions of the same smooth autonomous ODE on a compact
interval coincide if they agree at an interior time. -/
theorem eqOn_of_smooth_autonomous_ode {a b : ℝ} {G : E → E} (hG : ContDiff ℝ 1 G)
    {α β : ℝ → E} (hα : ContinuousOn α (Icc a b)) (hβ : ContinuousOn β (Icc a b))
    (hα' : ∀ s ∈ Ioo a b, HasDerivAt α (G (α s)) s)
    (hβ' : ∀ s ∈ Ioo a b, HasDerivAt β (G (β s)) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) (h₀ : α s₀ = β s₀) : EqOn α β (Icc a b) := by
  have hCompact : IsCompact ((α '' Icc a b) ∪ (β '' Icc a b)) :=
    (isCompact_Icc.image_of_continuousOn hα).union (isCompact_Icc.image_of_continuousOn hβ)
  obtain ⟨R, hCover⟩ := hCompact.isBounded.subset_closedBall (0 : E)
  obtain ⟨K, hL⟩ := hG.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E) R) (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => G) (s := fun _ => closedBall (0 : E) R)
    (fun _ _ => hL) hs₀ hα hα' (fun s hs => hCover (Or.inl (mem_image_of_mem α (Ioo_subset_Icc_self hs))))
    hβ hβ' (fun s hs => hCover (Or.inr (mem_image_of_mem β (Ioo_subset_Icc_self hs)))) h₀

set_option maxHeartbeats 1500000 in
/-- A smooth finite-dimensional autonomous vector field admits a flow
that is jointly smooth near its initial point and time zero. -/
theorem exists_ode_joint_flow_eventually_contDiffAt (f : E → E) (hf : ContDiff ℝ ∞ f) (x₀ : E) :
    ∃ φ : E × ℝ → E, (∀ᶠ p in 𝓝 (x₀, 0), ContDiffAt ℝ ∞ φ p) ∧
      ∀ᶠ p in 𝓝 x₀ ×ˢ 𝓝 (0 : ℝ), φ (p.1, 0) = p.1 ∧
        HasDerivAt (fun s => φ (p.1, s)) (f (φ p)) p.2 := by
  obtain ⟨r, hr, γ, _, hγ⟩ := exists_contDiffAt_ode_curve_family f hf x₀
  let q := projIcc (-r) r (by linarith)
  let φ : E × ℝ → E := fun p => γ p.1 (q p.2)
  let G : E × ℝ → E × ℝ := fun p => (p.2 • f p.1, 0)
  have hG : ContDiff ℝ ∞ G := (contDiff_snd.smul (hf.comp contDiff_fst)).prodMk contDiff_const
  obtain ⟨R, hR, Γ, hΓ, hOde⟩ := exists_ode_curve_family_eventually_contDiffAt G hG (x₀, 0)
  let Q := projIcc (-R) R (by linarith)
  let c := R / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hIcc : Icc (-c) c ⊆ Ioo (-R) R :=
    fun _ hs => ⟨by dsimp [c] at hs; linarith [hs.1], by dsimp [c] at hs; linarith [hs.2]⟩
  let i : E × ℝ → E × ℝ := fun p => (p.1, p.2 / c)
  have hi : ContDiff ℝ ∞ i := contDiff_fst.prodMk (contDiff_snd.div_const c)
  have hi₀ : i (x₀, 0) = (x₀, 0) := by simp [i]
  let L : C(Icc (-R) R, E × ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousMap.evalCLM ℝ (Q c))
  let Ψ : E × ℝ → E := fun p => L (Γ (i p))
  have hiT : Tendsto i (𝓝 (x₀, 0)) (𝓝 (x₀, 0)) := by
    simpa only [hi₀] using hi.continuous.continuousAt.tendsto (x := (x₀, (0 : ℝ)))
  have hΨ : ∀ᶠ p in 𝓝 (x₀, 0), ContDiffAt ℝ ∞ Ψ p := by
    filter_upwards [hiT.eventually hΓ] with p hp
    exact L.contDiff.contDiffAt.comp p (hp.comp p hi.contDiffAt)
  have hAgree : φ =ᶠ[𝓝 (x₀, 0)] Ψ := by
    have hiOde : ∀ᶠ p in 𝓝 (x₀, 0),
        Γ (i p) (Q 0) = i p ∧
        ∀ s ∈ Ioo (-R) R, HasDerivAt (fun t => Γ (i p) (Q t)) (G (Γ (i p) (Q s))) s :=
      hiT.eventually hOde
    have hTime := Ioo_mem_nhds (show -r < 0 by linarith) hr
    have hBase := hγ.prod_mk hTime
    rw [← nhds_prod_eq] at hBase
    filter_upwards [hBase, hiOde] with p hp hΓp
    let α (s : ℝ) := Γ (i p) (Q s)
    let β (s : ℝ) := (φ (p.1, (p.2 / c) * s), p.2 / c)
    have hα : Continuous α := (Γ (i p)).continuous.comp continuous_projIcc
    have hβ : Continuous β :=
      (((γ p.1).continuous.comp continuous_projIcc).comp (continuous_const.mul continuous_id)).prodMk
        continuous_const
    have hα' : ∀ s ∈ Ioo (-c) c, HasDerivAt α (G (α s)) s :=
      fun s hs => hΓp.2 s (hIcc (Ioo_subset_Icc_self hs))
    have hβ' : ∀ s ∈ Ioo (-c) c, HasDerivAt β (G (β s)) s := by
      intro s hs
      have hts : (p.2 / c) * s ∈ Ioo (-r) r := by
        have hs' : |s| ≤ c := abs_le.mpr (Ioo_subset_Icc_self hs)
        have hp' : |p.2| < r := abs_lt.mpr hp.2
        apply abs_lt.mp
        rw [abs_mul, abs_div, abs_of_pos hc]
        exact (mul_le_mul_of_nonneg_left hs' (div_nonneg (abs_nonneg _) hc.le)).trans_lt
          (by simpa only [div_mul_cancel₀ _ hc.ne'] using hp')
      have hDer := (hp.1.2 _ hts).scomp s ((hasDerivAt_id s).const_mul (p.2 / c))
      simpa only [β, G, φ, q, Prod.fst, Prod.snd, Function.comp_def, mul_one, id_eq] using
        hDer.prodMk (hasDerivAt_const s (p.2 / c))
    have h₀ : α 0 = β 0 := by
      rw [show α 0 = i p from hΓp.1]
      change (p.1, p.2 / c) = (γ p.1 (q ((p.2 / c) * 0)), p.2 / c)
      rw [mul_zero]
      exact Prod.ext hp.1.1.symm rfl
    have hEq := eqOn_of_smooth_autonomous_ode (hG.of_le (by simp)) hα.continuousOn hβ.continuousOn
      hα' hβ' ⟨by linarith, hc⟩ h₀ (show c ∈ Icc (-c) c from ⟨by linarith, le_rfl⟩)
    have hValue := congrArg Prod.fst hEq
    change Ψ p = φ (p.1, (p.2 / c) * c) at hValue
    simpa only [div_mul_cancel₀ _ hc.ne'] using hValue.symm
  refine ⟨φ, ?_, ?_⟩
  · filter_upwards [hΨ, hAgree.eventuallyEq_nhds] with p hp heq
    exact hp.congr_of_eventuallyEq heq
  · have hTime := Ioo_mem_nhds (show -r < 0 by linarith) hr
    filter_upwards [hγ.prod_mk hTime] with p hp
    exact ⟨hp.1.1, hp.1.2 _ hp.2⟩

theorem exists_contDiffAt_ode_joint_flow (f : E → E) (hf : ContDiff ℝ ∞ f) (x₀ : E) :
    ∃ φ : E × ℝ → E, ContDiffAt ℝ ∞ φ (x₀, 0) ∧
      ∀ᶠ p in 𝓝 x₀ ×ˢ 𝓝 (0 : ℝ), φ (p.1, 0) = p.1 ∧
        HasDerivAt (fun s => φ (p.1, s)) (f (φ p)) p.2 := by
  obtain ⟨φ, hφ, hOde⟩ := exists_ode_joint_flow_eventually_contDiffAt f hf x₀
  exact ⟨φ, hφ.self_of_nhds, hOde⟩

end

end Uniruledness.AbelianCover
