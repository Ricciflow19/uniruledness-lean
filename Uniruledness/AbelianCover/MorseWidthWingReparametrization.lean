import Uniruledness.AbelianCover.GluedMorseHeightWidthCore
import Uniruledness.AbelianCover.RegularHeightChartPlaneAlignment

/-! Ambient alignment and an isometric transverse change preserve the
full compact width region and its height. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

variable {E V D M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Compose the width wing with the ambient correction without changing
its transverse size or longitudinal profile. -/
theorem exists_reparametrized_morse_width_wing
    (f : M → ℝ) (h : ℝ → ℝ) (hh : Continuous h) {l u c m : ℝ} (hc : h c = m)
    (P B C : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hP : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ P P.source)
    (hPi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ P.symm P.target)
    (hPH : ∀ z ∈ P.source, f (P z) = h z.1 + quadraticMorseFunction z.2)
    (hPS : morseHeightWidthRegion h m 0 l u ⊆ P.source)
    (hBridge : ∀ᶠ z : ℝ × (E × V) in 𝓝 (c, 0),
      B (h z.1 + quadraticMorseFunction z.2, z.2) = P z)
    (R₀ : E ≃ₗᵢ[ℝ] E) (R₁ : V ≃ₗᵢ[ℝ] V) (Ψ : OpenPartialHomeomorph M M)
    (hΨs : Ψ.source = univ) (_hΨt : Ψ.target = univ)
    (hΨ : ContMDiff (J D) (J D) ∞ Ψ) (hΨi : ContMDiff (J D) (J D) ∞ Ψ.symm)
    (hΨH : ∀ x, f (Ψ x) = f x)
    (hAlign : (fun z : ℝ × (E × V) => Ψ (B (z.1, (R₀ z.2.1, R₁ z.2.2)))) =ᶠ[𝓝 (m, 0)] C) :
    ∃ S : OpenPartialHomeomorph (ℝ × (E × V)) M,
      ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ S S.source ∧
      ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ S.symm S.target ∧
      morseHeightWidthRegion h m 0 l u ⊆ S.source ∧
      (∀ z ∈ S.source, f (S z) = h z.1 + quadraticMorseFunction z.2) ∧
      (∀ z, S z = Ψ (P (z.1, (R₀ z.2.1, R₁ z.2.2)))) ∧
      (∀ z ∈ morseHeightWidthRegion h m 0 l u,
        (z.1, (R₀ z.2.1, R₁ z.2.2)) ∈ morseHeightWidthRegion h m 0 l u) ∧
      ((S : ℝ × (E × V) → M) =ᶠ[𝓝 (c, 0)] fun z => C (h z.1 + quadraticMorseFunction z.2, z.2)) := by
  let Z := E × V
  let R := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (R₀.toContinuousLinearEquiv.prodCongr R₁.toContinuousLinearEquiv)
  let L := R.toHomeomorph.toOpenPartialHomeomorph
  let S := L.trans (P.trans Ψ)
  have hL : ContMDiff (J (ℝ × Z)) (J (ℝ × Z)) ∞ L := R.contDiff.contMDiff
  have hLi : ContMDiff (J (ℝ × Z)) (J (ℝ × Z)) ∞ L.symm := R.symm.contDiff.contMDiff
  have hS : ContMDiffOn (J (ℝ × Z)) (J D) ∞ S S.source :=
    (hΨ.contMDiffOn.comp (hP.mono inter_subset_left) inter_subset_right).comp
      hL.contMDiffOn inter_subset_right
  have hSi : ContMDiffOn (J D) (J (ℝ × Z)) ∞ S.symm S.target :=
    hLi.contMDiffOn.comp (hPi.comp hΨi.contMDiffOn inter_subset_right |>.mono inter_subset_left)
      inter_subset_right
  have hCore (z : ℝ × Z) (hz : z ∈ morseHeightWidthRegion h m 0 l u) :
      L z ∈ morseHeightWidthRegion h m 0 l u := by
    refine ⟨hz.1, mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
    · change ‖R₀ z.2.1‖ ≤ _
      rw [R₀.norm_map]
      exact mem_closedBall_zero_iff.mp hz.2.1
    · change ‖R₁ z.2.2‖ ≤ _
      rw [R₁.norm_map]
      exact mem_closedBall_zero_iff.mp hz.2.2
  have hSub : morseHeightWidthRegion h m 0 l u ⊆ S.source := by
    intro z hz
    exact ⟨mem_univ _, hPS (hCore z hz), hΨs.symm ▸ mem_univ _⟩
  have hQuad (z : ℝ × Z) : quadraticMorseFunction (L z).2 = quadraticMorseFunction z.2 := by
    change ‖R₁ z.2.2‖ ^ 2 - ‖R₀ z.2.1‖ ^ 2 = ‖z.2.2‖ ^ 2 - ‖z.2.1‖ ^ 2
    rw [R₀.norm_map, R₁.norm_map]
  have hProfile (z : ℝ × Z) (hz : z ∈ S.source) : f (S z) = h z.1 + quadraticMorseFunction z.2 := by
    change f (Ψ (P (L z))) = _
    have hzP : L z ∈ P.source := hz.2.1
    rw [hΨH, hPH (L z) hzP, hQuad]
    rfl
  let W (z : ℝ × Z) := (h z.1 + quadraticMorseFunction z.2, z.2)
  have hW : Continuous W := ((hh.comp continuous_fst).add
    ((continuous_norm.comp (continuous_snd.comp continuous_snd)).pow 2 |>.sub
      ((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow 2))).prodMk continuous_snd
  have hW₀ : W (c, 0) = (m, 0) := by simp [W, hc, quadraticMorseFunction]
  have hWN : Tendsto W (𝓝 (c, (0 : Z))) (𝓝 (m, (0 : Z))) := by
    simpa only [hW₀] using (hW.continuousAt (x := (c, (0 : Z)))).tendsto
  have hLN : Tendsto L (𝓝 (c, (0 : Z))) (𝓝 (c, (0 : Z))) := by
    have he : L (c, (0 : Z)) = (c, 0) := by change (c, (R₀ 0, R₁ 0)) = _; simp
    simpa only [he] using (hL.continuous.continuousAt (x := (c, (0 : Z)))).tendsto
  refine ⟨S, hS, hSi, hSub, hProfile, fun _ => rfl, hCore, ?_⟩
  filter_upwards [hLN.eventually hBridge, hWN.eventually hAlign] with z hz hz'
  change Ψ (P (L z)) = C (W z)
  rw [← hz, hQuad]
  exact hz'

end

end Uniruledness.AbelianCover
