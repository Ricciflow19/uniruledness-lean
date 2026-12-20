import Uniruledness.AbelianCover.MorseGradientStableDisks

/-! The positive disk of a prescribed radius follows the
quadratic Morse flow all the way from its marked boundary. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D E M : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M]

/-- If a flow matches the quadratic field on an open neighborhood of
the full positive disk, every point of that disk has the prescribed
radial trajectory and converges to the critical center. -/
theorem morseGradientFlow_on_marked_positive_disk
    (c : OpenPartialHomeomorph M (D × E)) {p : M} (hp : p ∈ c.source) (h₀ : c p = 0)
    (Φ : M × ℝ → M) {U : Set M} (hU : IsOpen U) (hUS : U ⊆ c.source)
    {r : ℝ} (hr : 0 ≤ r)
    (hDisk : ∀ z : E, ‖z‖ ≤ r → ((0 : D), z) ∈ c.target ∧ c.symm (0, z) ∈ U)
    (hModel : ∀ z : D × E, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z)) :
    ∀ u : E, ‖u‖ ≤ r →
      (∀ t ≤ 0, Φ (c.symm (0, u), t) = c.symm (0, Real.exp t • u)) ∧
      Tendsto (fun t => Φ (c.symm (0, u), t)) atBot (𝓝 p) := by
  let O := c '' U
  have hO : IsOpen O := c.isOpen_image_of_subset_source hU hUS
  have hOData (z : D × E) (hz : z ∈ O) : z ∈ c.target ∧ c.symm z ∈ U := by
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨c.map_source (hUS hx), (c.left_inv (hUS hx)).symm ▸ hx⟩
  have hInv₀ : c.symm (0 : D × E) = p := h₀ ▸ c.left_inv hp
  have hTarget₀ : (0 : D × E) ∈ c.target := by
    change ((0 : D), (0 : E)) ∈ c.target
    exact (hDisk 0 (by simpa using hr)).1
  have hInv : ContinuousAt c.symm (0 : D × E) :=
    c.continuousOn_symm.continuousAt (c.open_target.mem_nhds hTarget₀)
  intro u hu
  let z : D × E := (0, u)
  have hz : z ∈ O := ⟨c.symm z, (hDisk u hu).2, c.right_inv (hDisk u hu).1⟩
  have hFlow : ContinuousAt (fun t => quadraticMorseGradientFlow t z) 0 :=
    (hasDerivAt_quadraticMorseGradientFlow z 0).continuousAt
  have hAt : quadraticMorseGradientFlow 0 z ∈ O := by rwa [quadraticMorseGradientFlow_zero]
  have hNear := hFlow.preimage_mem_nhds (hO.mem_nhds hAt)
  obtain ⟨δ, hδ, hSmall⟩ := Metric.mem_nhds_iff.mp hNear
  have hEq (t : ℝ) (ht : t ≤ 0) : Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z) := by
    have hStay (s : ℝ) (hs : s ∈ Ioo (t - 1) δ) :
        quadraticMorseGradientFlow s z ∈ c.target ∧ c.symm (quadraticMorseGradientFlow s z) ∈ U := by
      by_cases hs₀ : s ≤ 0
      · have hNorm : ‖Real.exp s • u‖ ≤ r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_of_le_one_left (norm_nonneg u)
            (Real.exp_le_one_iff.mpr hs₀)).trans hu
        simpa [z, quadraticMorseGradientFlow] using hDisk (Real.exp s • u) hNorm
      · apply hOData
        apply hSmall
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (lt_of_not_ge hs₀)]
        exact hs.2
    have hStart : (0 : ℝ) ∈ Ioo (t - 1) δ := ⟨by linarith, hδ⟩
    exact hModel z hStart hStay t ⟨sub_lt_self _ zero_lt_one, ht.trans_lt hδ⟩
  refine ⟨fun t ht => ?_, ?_⟩
  · simpa [z, quadraticMorseGradientFlow] using hEq t ht
  · have h := hInv.tendsto.comp (tendsto_quadraticMorseGradientFlow_positive_axis_atBot (E := D) u)
    rw [hInv₀] at h
    exact h.congr' ((eventually_le_atBot (0 : ℝ)).mono fun t ht => (hEq t ht).symm)

end

end Uniruledness.AbelianCover
