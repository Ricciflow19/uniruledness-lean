import Uniruledness.AbelianCover.NormalizationRealBlowupBoundaryComponents
import Uniruledness.AbelianCover.NormalizationRealBlowupBoundaryExtensions
import Uniruledness.AbelianCover.HalfSpaceCompactBoundaryCollar
import Uniruledness.AbelianCover.SmoothMarkedBoundaryCollarComponent

/-!
# Smooth marked collars of both faces of the compact resolved cylinder
-/

namespace Uniruledness.AbelianCover

open Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev X := NormalizationRealCylinderBlowup
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 3 → ℂ
private abbrev I := 𝓡∂ (6+1)
private abbrev H := EuclideanHalfSpace (6+1)
private abbrev J := 𝓘(ℝ,U × U)
private abbrev K := 𝓘(ℝ,V)

local instance resolvedCollarsNativeCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance resolvedCollarsNormalCharts : ChartedSpace (U × U) N := normalizationRealNormalProjectiveChartedSpace
local instance resolvedCollarsAmbientCharts : ChartedSpace H X := normalizationRealBlowupChartedSpace
local instance resolvedCollarsAmbientSmooth : IsManifold I ∞ X := normalizationRealBlowup_isManifold
local instance resolvedCollarsAmbientCompact : CompactSpace X := normalizationRealBlowup_compactHausdorff.1
local instance resolvedCollarsAmbientT2 : T2Space X := normalizationRealBlowup_compactHausdorff.2

private abbrev Bd := I.boundary X
local instance resolvedCollarsBoundaryNonempty : Nonempty Bd := by
  letI := normalizationComplexPoints_pathConnected
  exact ⟨normalizationRealBlowupOuterBoundaryMap (Classical.choice (inferInstance : Nonempty Z))⟩
local instance resolvedCollarsBoundaryCharts : ChartedSpace (Fin 6 → ℝ) Bd :=
  linearBoundaryChartedSpace I (halfSpaceLinearBoundaryCoordinates 6)

/-- There are actual smooth collars of the original normalization and
of its exceptional normal projective bundle, with the prescribed zero maps. -/
theorem normalizationRealBlowup_exists_markedBoundaryCollars :
    ∃ (C : SmoothMarkedBoundaryCollar K I Z X) (D : SmoothMarkedBoundaryCollar J I N X),
      (∀ z, C.zeroSection z = normalizationRealBlowupOuterInclusion z) ∧
      (∀ n, D.zeroSection n = Sum.inr n) := by
  obtain ⟨B,hB⟩ := exists_halfSpaceCompactBoundaryCollar (d := 6) (M := X)
    normalizationRealBlowup_boundaryExtensionAtlas
  let C := B.component normalizationRealBlowupOuterBoundary normalizationRealBlowupOuterBoundaryDiffeomorph
  let D := B.component normalizationRealBlowupExceptionalBoundary normalizationRealBlowupExceptionalBoundaryDiffeomorph
  refine ⟨C,D,?_,?_⟩
  · intro z
    change B.zeroSection (normalizationRealBlowupOuterBoundaryDiffeomorph z).val = _
    rw [hB]
    rfl
  · intro n
    change B.zeroSection (normalizationRealBlowupExceptionalBoundaryDiffeomorph n).val = _
    rw [hB]
    rfl

end

end Uniruledness.AbelianCover
