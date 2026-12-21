import Uniruledness.AbelianCover.RealIncidenceBoundaryEndpoints
import Uniruledness.AbelianCover.HalfSpaceCompactBoundaryCollar
import Uniruledness.AbelianCover.SmoothMarkedBoundaryCollarComponent

/-!
# A smooth marked collar of the original real normalization endpoint
-/

namespace Uniruledness.AbelianCover

open Function Set Filter Topology TopologicalSpace Uniruledness.AppendixA
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev M := normalizationRealIncidence
private abbrev U := Fin 3 → ℝ
private abbrev H := EuclideanHalfSpace (3+1)
private abbrev I := 𝓡∂ (3+1)
private abbrev J := 𝓘(ℝ,U)

local instance incidenceCollarToricT2 : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
local instance incidenceCollarRadicalT2 : T2Space (ℙ ℂ (Fin 4 → ℂ)) := complexProjectivization_t2Space (Fin 4)
local instance incidenceCollarCharts : ChartedSpace H M := normalizationRealIncidenceChartedSpace
local instance incidenceCollarSmooth : IsManifold I ∞ M := normalizationRealIncidence_isManifold
local instance incidenceCollarFixedCharts : ChartedSpace U F := normalizationRealFixedChartedSpace
local instance incidenceCollarFixedSmooth : IsManifold J ∞ F := normalizationRealFixedPoints_isManifold
private abbrev Bd := I.boundary M
local instance incidenceCollarBoundaryCharts : ChartedSpace U Bd := normalizationRealIncidenceBoundaryChartedSpace
local instance incidenceCollarBoundaryNonempty : Nonempty Bd :=
  ⟨(normalizationRealIncidenceOneBoundaryMap (toricRealVertexMap 7 0)).val⟩

/-- Every boundary chart overlap of the genuine incidence manifold
has an ordinary smooth extension across its half-space boundary. -/
theorem normalizationRealIncidence_boundaryExtensionAtlas :
    HalfSpaceBoundaryExtensionAtlas 3 M := by
  intro c e hc he w hw _
  obtain ⟨f,hEq,hSm⟩ := normalizationRealIncidence_chartTransition_extensions c e hc he
  refine ⟨f,hSm w hw,?_⟩
  filter_upwards [halfSpaceCoordinateOverlap_mem_nhdsWithin c e w hw] with y hy
  exact hEq hy

/-- The original real normalization is collared by an actual
smooth marked collar in the compact incidence deformation. -/
theorem normalizationRealIncidence_exists_zeroMarkedCollar :
    ∃ C : SmoothMarkedBoundaryCollar J I F M,
      ∀ p, C.zeroSection p = normalizationRealIncidenceZeroInclusion p := by
  obtain ⟨B,hB⟩ := exists_halfSpaceCompactBoundaryCollar (d := 3) (M := M)
    normalizationRealIncidence_boundaryExtensionAtlas
  let C := B.component normalizationRealIncidenceZeroBoundary normalizationRealIncidenceZeroBoundaryDiffeomorph
  refine ⟨C,?_⟩
  intro p
  change B.zeroSection (normalizationRealIncidenceZeroBoundaryDiffeomorph p).val = _
  rw [hB]
  rfl

end

end Uniruledness.AbelianCover
