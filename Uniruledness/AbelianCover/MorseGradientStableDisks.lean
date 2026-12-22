import Uniruledness.AbelianCover.MorseGradientChartFlowCompatibility

/-! The explicit small negative and positive disks give
stable and unstable trajectories of the ambient Morse flow. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M]

/-- The negative axis contracts in forward time. -/
theorem quadraticMorseGradientFlow_negative_axis_norm_le (u : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖quadraticMorseGradientFlow t (u, (0 : V))‖ ≤ ‖u‖ := by
  have hNorm : ‖quadraticMorseGradientFlow t (u, (0 : V))‖ = Real.exp (-t) * ‖u‖ := by
    simp [quadraticMorseGradientFlow, Prod.norm_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_nonneg (Real.exp_pos _).le (norm_nonneg _)]
  rw [hNorm]
  exact mul_le_of_le_one_left (norm_nonneg u) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))

/-- The positive axis contracts in backward time. -/
theorem quadraticMorseGradientFlow_positive_axis_norm_le (v : V) {t : ℝ} (ht : t ≤ 0) :
    ‖quadraticMorseGradientFlow t ((0 : E), v)‖ ≤ ‖v‖ := by
  have hNorm : ‖quadraticMorseGradientFlow t ((0 : E), v)‖ = Real.exp t * ‖v‖ := by
    simp [quadraticMorseGradientFlow, Prod.norm_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_nonneg (Real.exp_pos _).le (norm_nonneg _)]
  rw [hNorm]
  exact mul_le_of_le_one_left (norm_nonneg v) (Real.exp_le_one_iff.mpr ht)

theorem tendsto_quadraticMorseGradientFlow_positive_axis_atBot (v : V) :
    Tendsto (fun t => quadraticMorseGradientFlow t ((0 : E), v)) atBot (𝓝 0) := by
  have h₀ : Tendsto (fun _ : ℝ => (0 : E)) atBot (𝓝 0) := tendsto_const_nhds
  have h₁ : Tendsto (fun t : ℝ => Real.exp t • v) atBot (𝓝 (0 : V)) := by
    simpa using Real.tendsto_exp_atBot.smul_const v
  change Tendsto (fun t => quadraticMorseGradientFlow t ((0 : E), v)) atBot (𝓝 ((0 : E), (0 : V)))
  simpa [quadraticMorseGradientFlow] using h₀.prodMk_nhds h₁

/-- Near the chart center, all forward trajectories on the
negative disk and all backward trajectories on the positive
disk stay in the prescribed chart and converge to the center. -/
theorem exists_morseGradientFlow_stable_unstable_disks
    (c : OpenPartialHomeomorph M (E × V)) {p : M} (hp : p ∈ c.source) (h₀ : c p = 0)
    (Φ : M × ℝ → M) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z)) :
    ∃ r : ℝ, 0 < r ∧
      (∀ u : E, ‖u‖ < r →
        (∀ t ≥ 0, Φ (c.symm (u, 0), t) = c.symm (Real.exp (-t) • u, 0)) ∧
        Tendsto (fun t => Φ (c.symm (u, 0), t)) atTop (𝓝 p)) ∧
      ∀ v : V, ‖v‖ < r →
        (∀ t ≤ 0, Φ (c.symm (0, v), t) = c.symm (0, Real.exp t • v)) ∧
        Tendsto (fun t => Φ (c.symm (0, v), t)) atBot (𝓝 p) := by
  let O := c '' U
  have hO : IsOpen O := by
    rw [show O = c '' (c.source ∩ U) from congrArg (fun S => c '' S) (inter_eq_right.mpr hUS).symm]
    exact c.isOpen_image_source_inter hU
  have hOT (z : E × V) (hz : z ∈ O) : z ∈ c.target ∧ c.symm z ∈ U := by
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨c.map_source (hUS hx), (c.left_inv (hUS hx)).symm ▸ hx⟩
  have hZeroO : (0 : E × V) ∈ O := ⟨p, hpU, h₀⟩
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hZeroO)
  have hInv₀ : c.symm (0 : E × V) = p := h₀ ▸ c.left_inv hp
  have hInv : ContinuousAt c.symm (0 : E × V) := c.continuousOn_symm.continuousAt
    (c.open_target.mem_nhds (hOT _ hZeroO).1)
  have hTime (z : E × V) (hz : ‖z‖ < r) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ ball (0 : ℝ) δ, ‖quadraticMorseGradientFlow s z‖ < r := by
    have hFlow : ContinuousAt (fun t => quadraticMorseGradientFlow t z) 0 :=
      (hasDerivAt_quadraticMorseGradientFlow z 0).continuousAt
    have hh : (fun t => quadraticMorseGradientFlow t z) ⁻¹' ball 0 r ∈ 𝓝 (0 : ℝ) :=
      hFlow.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff] using hz))
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp hh
    exact ⟨δ, hδ, fun _ hx => mem_ball_zero_iff.mp (hs hx)⟩
  refine ⟨r, hr, ?_, ?_⟩
  · intro u hu
    let z : E × V := (u, 0)
    have hz : ‖z‖ < r := by simpa [z, Prod.norm_def, max_eq_left (norm_nonneg u)] using hu
    obtain ⟨δ, hδ, hNear⟩ := hTime z hz
    have hEq (t : ℝ) (ht : 0 ≤ t) : Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z) := by
      have hStay (s : ℝ) (hs : s ∈ Ioo (-δ) (t + 1)) :
          quadraticMorseGradientFlow s z ∈ c.target ∧
            c.symm (quadraticMorseGradientFlow s z) ∈ U := by
        refine hOT _ (hBall (mem_ball_zero_iff.mpr ?_))
        by_cases hs₀ : 0 ≤ s
        · exact (quadraticMorseGradientFlow_negative_axis_norm_le (V := V) u hs₀).trans_lt hu
        · refine hNear s (mem_ball_zero_iff.mpr ?_)
          rw [Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hs₀)]
          exact (neg_lt.mp hs.1)
      have hStart : (0 : ℝ) ∈ Ioo (-δ) (t + 1) := ⟨neg_neg_of_pos hδ, by linarith⟩
      have hEnd : t ∈ Ioo (-δ) (t + 1) := ⟨hStart.1.trans_le ht, lt_add_of_pos_right _ zero_lt_one⟩
      exact @hModel z (-δ) (t + 1) hStart hStay t hEnd
    refine ⟨fun t ht => ?_, ?_⟩
    · simpa [z, quadraticMorseGradientFlow] using hEq t ht
    · have h := hInv.tendsto.comp ((tendsto_quadraticMorseGradientFlow_atTop_iff z).mpr rfl)
      rw [hInv₀] at h
      exact h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hEq t ht).symm)
  · intro v hv
    let z : E × V := (0, v)
    have hz : ‖z‖ < r := by simpa [z, Prod.norm_def, max_eq_right (norm_nonneg v)] using hv
    obtain ⟨δ, hδ, hNear⟩ := hTime z hz
    have hEq (t : ℝ) (ht : t ≤ 0) : Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z) := by
      have hStay (s : ℝ) (hs : s ∈ Ioo (t - 1) δ) :
          quadraticMorseGradientFlow s z ∈ c.target ∧
            c.symm (quadraticMorseGradientFlow s z) ∈ U := by
        refine hOT _ (hBall (mem_ball_zero_iff.mpr ?_))
        by_cases hs₀ : s ≤ 0
        · exact (quadraticMorseGradientFlow_positive_axis_norm_le (E := E) v hs₀).trans_lt hv
        · refine hNear s (mem_ball_zero_iff.mpr ?_)
          rw [Real.norm_eq_abs, abs_of_pos (lt_of_not_ge hs₀)]
          exact hs.2
      have hStart : (0 : ℝ) ∈ Ioo (t - 1) δ := ⟨by linarith, hδ⟩
      have hEnd : t ∈ Ioo (t - 1) δ := ⟨sub_lt_self _ zero_lt_one, ht.trans_lt hδ⟩
      exact @hModel z (t - 1) δ hStart hStay t hEnd
    refine ⟨fun t ht => ?_, ?_⟩
    · simpa [z, quadraticMorseGradientFlow] using hEq t ht
    · have h := hInv.tendsto.comp (tendsto_quadraticMorseGradientFlow_positive_axis_atBot (E := E) v)
      rw [hInv₀] at h
      exact h.congr' ((eventually_le_atBot (0 : ℝ)).mono fun t ht => (hEq t ht).symm)

end

end Uniruledness.AbelianCover
