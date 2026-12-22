import Uniruledness.AbelianCover.MorseEndpointChartBridge
import Uniruledness.AbelianCover.AlignedSeparableMorseTube

/-! Pass between a regular height interface and its
compact longitudinal parameter. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M]

private abbrev Coord := ℝ × (E × V)

/-- Charts with the same compact orbit center have the
same center near the corresponding regular height. -/
theorem eventually_height_tube_centers_agree
    (H : OpenPartialHomeomorph ℝ ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ H.source)
    (C T : OpenPartialHomeomorph (Coord (E := E) (V := V)) M) (γ : ℝ → M)
    (hC : ∀ᶠ t in 𝓝 (H s₀), (t, 0) ∈ C.source ∧ C (t, 0) = γ t)
    (hT : ∀ᶠ s in 𝓝 s₀, (H s, 0) ∈ T.source ∧ T (H s, 0) = γ (H s)) :
    ∀ᶠ t in 𝓝 (H s₀), (t, 0) ∈ C.source ∧ (t, 0) ∈ T.source ∧ C (t, 0) = T (t, 0) := by
  have hIn := H.map_source hs₀
  have hCont : ContinuousAt H.symm (H s₀) :=
    H.continuousOn_symm.continuousAt (H.open_target.mem_nhds hIn)
  have hTendsto : Tendsto H.symm (𝓝 (H s₀)) (𝓝 s₀) := by
    have h : Tendsto H.symm (𝓝 (H s₀)) (𝓝 (H.symm (H s₀))) := hCont
    rwa [H.left_inv hs₀] at h
  filter_upwards [hC, hTendsto.eventually hT, H.open_target.eventually_mem hIn] with t ht hT' hTarget
  change (H (H.symm t), 0) ∈ T.source ∧ T (H (H.symm t), 0) = γ (H (H.symm t)) at hT'
  rw [H.right_inv hTarget] at hT'
  exact ⟨ht.1, hT'.1, ht.2.trans hT'.2.symm⟩

/-- Lifting a height-chart germ through the transverse
quadratic height shear recovers the compact-parameter
endpoint chart. -/
theorem eventually_separable_endpoint_germ_from_height_germ
    (H : OpenPartialHomeomorph ℝ ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ H.source)
    (C T R : OpenPartialHomeomorph (Coord (E := E) (V := V)) M)
    (A : (E × V) ≃L[ℝ] (E × V)) (hA : ∀ w, quadraticMorseFunction (A w) = quadraticMorseFunction w)
    (hNear : (C : Coord (E := E) (V := V) → M) =ᶠ[𝓝 (H s₀, 0)] fun z => R (z.1, A z.2))
    (hBridge : ∀ᶠ z : Coord (E := E) (V := V) in 𝓝 (s₀, 0),
      R (H z.1 + quadraticMorseFunction z.2, z.2) = T z) :
    (fun z : Coord (E := E) (V := V) => C (H z.1 + quadraticMorseFunction z.2, z.2))
      =ᶠ[𝓝 (s₀, 0)] fun z => T (z.1, A z.2) := by
  let B (z : Coord (E := E) (V := V)) := (H z.1 + quadraticMorseFunction z.2, z.2)
  let S (z : Coord (E := E) (V := V)) := (z.1, A z.2)
  have hQ : Continuous (quadraticMorseFunction (E := E) (V := V)) :=
    (continuous_snd.norm.pow 2).sub (continuous_fst.norm.pow 2)
  have hH : ContinuousAt H s₀ := H.continuousOn.continuousAt (H.open_source.mem_nhds hs₀)
  have hB : ContinuousAt B (s₀, 0) :=
    ((hH.comp continuousAt_fst).add (hQ.continuousAt.comp continuousAt_snd)).prodMk continuousAt_snd
  have hB₀ : B (s₀, 0) = (H s₀, 0) := by simp [B, quadraticMorseFunction]
  have hB' : Tendsto B (𝓝 (s₀, 0)) (𝓝 (H s₀, 0)) := by
    rw [← hB₀]
    exact hB
  have hS : Continuous S := continuous_fst.prodMk (A.continuous.comp continuous_snd)
  have hS₀ : S (s₀, 0) = (s₀, 0) := by simp [S]
  have hS' : Tendsto S (𝓝 (s₀, 0)) (𝓝 (s₀, 0)) := by
    nth_rw 2 [← hS₀]
    exact hS.continuousAt
  filter_upwards [hB'.eventually hNear, hS'.eventually hBridge] with z hz hzs
  change C (B z) = R ((B z).1, A (B z).2) at hz
  change R (H z.1 + quadraticMorseFunction (A z.2), A z.2) = T (z.1, A z.2) at hzs
  rw [hA] at hzs
  exact hz.trans hzs

end

end Uniruledness.AbelianCover
