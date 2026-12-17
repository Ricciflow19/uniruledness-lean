import Uniruledness.AbelianCover.NormalizationCotangentDeckChart
import Uniruledness.AbelianCover.NormalizationUnramifiedProjectionCoordinates
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentCharacterPresheaf
import Uniruledness.AbelianCover.NormalizationComplexScalarCharacter

/-!
# Cotangent character coefficients in the unramified vertex coordinates
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Filter Opposite Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat
private abbrev Ω := V →L[ℂ] ℂ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In charts given by the same unramified vertex projection, the
derivative of a deck transformation is the identity. -/
theorem normalizationAnalyticCotangentDeckPullback_projectionCharts
    (i : MaximalChart) (A B : NormalizationComplexAnalyticChart)
    (hA : ∀ q ∈ A.chart.source, normalizationProjectionInVertex i q = A.chart q)
    (hB : ∀ q ∈ B.chart.source, normalizationProjectionInVertex i q = B.chart q)
    (σ : NormalizationComplexDeckGroup) (U : Opens Y)
    (ω : holomorphicCotangentSections c (f.frameHom U)) {z : V}
    (hz : z ∈ holomorphicCotangentExtraChartDomain A.chart (f.frameHom U))
    (hσ : σ • A.chart.symm z ∈ B.chart.source) :
    normalizationAnalyticCotangentChartCoordinates A (f.frameHom U)
      (normalizationAnalyticCotangentDirectImageDeckPullback σ U ω) z =
      normalizationAnalyticCotangentChartCoordinates B (f.frameHom U) ω z := by
  let S := fun x : V => B.chart (σ • A.chart.symm x)
  have hNear : S =ᶠ[𝓝 z] id := by
    have hCont : ContinuousAt (fun x : V => σ • A.chart.symm x) z :=
      (continuous_const_smul σ).continuousAt.comp (A.chart.symm.continuousAt hz.1)
    filter_upwards [A.chart.open_target.eventually_mem hz.1,
      hCont.eventually (B.chart.open_source.eventually_mem hσ)] with x hx hσx
    change B.chart (σ • A.chart.symm x) = x
    rw [← hB _ hσx]
    have hSame : normalizationProjectionInVertex i (σ • A.chart.symm x) =
        normalizationProjectionInVertex i (A.chart.symm x) :=
      congrArg (toricComplexVertexChart i) (normalizationComplexDeck_proj σ (A.chart.symm x))
    rw [hSame, hA _ (A.chart.map_target hx), A.chart.right_inv hx]
  have hD : fderiv ℂ S z = (ContinuousLinearMap.id ℂ V) :=
    (hNear.fderiv_eq (𝕜 := ℂ)).trans (fderiv_id (𝕜 := ℂ) (x := z))
  have h := normalizationAnalyticCotangentDeckPullback_apply_auxiliaryCharts A B σ (f.frameHom U)
    (normalizationDeck_mapsTo_toricPreimage σ U) ω z hz hσ
  change normalizationAnalyticCotangentChartCoordinates A (f.frameHom U)
    (normalizationAnalyticCotangentDirectImageDeckPullback σ U ω) z =
      (normalizationAnalyticCotangentChartCoordinates B (f.frameHom U) ω (S z)).comp (fderiv ℂ S z) at h
  rw [h, hD, hNear.eq_of_nhds, id_eq, ContinuousLinearMap.comp_id]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a cotangent character in one vertex projection chart
changes by its character when the sheet is changed. -/
theorem normalizationAnalyticCotangentCharacter_projectionCharts_weight
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a g : CoverCharacter) (U : Opens Y)
    (ω : holomorphicCotangentSections c (f.frameHom U))
    (hEigen : (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) ω = cubicDeckWeight ξ a g • ω)
    (i : MaximalChart) (A B : NormalizationComplexAnalyticChart)
    (hA : ∀ q ∈ A.chart.source, normalizationProjectionInVertex i q = A.chart q)
    (hB : ∀ q ∈ B.chart.source, normalizationProjectionInVertex i q = B.chart q)
    (z : V) (hz : z ∈ holomorphicCotangentExtraChartDomain A.chart (f.frameHom U))
    (hσ : ((normalizationComplexDeckCharacterEquiv (complexCubeRootParameterOfPrimitive hξ)).symm g).toMul • A.chart.symm z ∈ B.chart.source) :
    normalizationAnalyticCotangentChartCoordinates B (f.frameHom U) ω z =
      cubicDeckWeight ξ a g • normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) ω z := by
  let σ := ((normalizationComplexDeckCharacterEquiv (complexCubeRootParameterOfPrimitive hξ)).symm g).toMul
  rw [← normalizationAnalyticCotangentDeckPullback_projectionCharts i A B hA hB σ U ω hz hσ]
  change normalizationAnalyticCotangentDirectImageDeckPullback σ U ω = _ at hEigen
  rw [hEigen, normalizationAnalyticCotangentChartCoordinates_smul _ _ _ _ _ hz]

end

end Uniruledness.AbelianCover
