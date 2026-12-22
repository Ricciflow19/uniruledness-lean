import Uniruledness.AbelianCover.NormalizationResolvedNullBordismOriented

/-!
# The connected compact oriented filling component with the entire normalization boundary
-/

namespace Uniruledness.AbelianCover

open Function Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev G := NormalizationResolvedNullBordism
private abbrev V := Fin 3 → ℂ
private abbrev H := EuclideanHalfSpace (6+1)
private abbrev I := 𝓡∂ (6+1)
private abbrev K := 𝓘(ℝ,V)
private abbrev outer := normalizationResolvedNullBordismOuterInclusion

local instance resolvedConnectedNativeCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance resolvedConnectedNativeSmooth : IsManifold K ω Z := normalizationComplexPoints_isRealManifold
local instance resolvedConnectedNativePath : PathConnectedSpace Z := normalizationComplexPoints_pathConnected
local instance resolvedConnectedAmbientCharts : ChartedSpace H G := normalizationResolvedNullBordismChartedSpace
local instance resolvedConnectedAmbientSmooth : IsManifold I ∞ G := normalizationResolvedNullBordism_isManifold
local instance resolvedConnectedAmbientCompact : CompactSpace G := normalizationResolvedNullBordismOverlap_spec.1
local instance resolvedConnectedAmbientT2 : T2Space G := normalizationResolvedNullBordismOverlap_spec.2.1
local instance resolvedConnectedAmbientLocallyPath : LocallyPathConnectedSpace G :=
  ChartedSpace.locallyPathConnectedSpace H G

private def chosenPoint : G := outer (Classical.choice (inferInstance : Nonempty Z))

/-- The connected component containing the original compact connected
normalization boundary is open in the smooth glued manifold. -/
def normalizationResolvedNullBordismConnectedRegion : Opens G :=
  ⟨connectedComponent chosenPoint,isOpen_connectedComponent⟩

/-- The actual connected compact smooth seven-dimensional filling. -/
abbrev NormalizationResolvedConnectedFilling := ↥normalizationResolvedNullBordismConnectedRegion

private abbrev W := NormalizationResolvedConnectedFilling

theorem normalizationResolvedConnectedFilling_compactHausdorff :
    CompactSpace W ∧ T2Space W :=
  ⟨isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact,inferInstance⟩

theorem normalizationResolvedConnectedFilling_pathConnected : PathConnectedSpace W := by
  letI : ConnectedSpace W := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  letI : LocallyPathConnectedSpace W := normalizationResolvedNullBordismConnectedRegion.isOpen.locallyPathConnectedSpace
  exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance

theorem normalizationResolvedConnectedFilling_isManifold : IsManifold I ∞ W := inferInstance

theorem normalizationResolvedConnectedFilling_positiveJacobianAtlas : PositiveJacobianAtlas I W :=
  positiveJacobianAtlas_opens_withCorners I normalizationResolvedNullBordism_positiveJacobianAtlas
    normalizationResolvedNullBordismConnectedRegion

/-- The whole normalization lies in the chosen component. -/
theorem normalizationResolvedNullBordismOuterInclusion_in_component (z : Z) :
    outer z ∈ normalizationResolvedNullBordismConnectedRegion := by
  have hR := isConnected_range normalizationResolvedNullBordismOuterInclusion_continuous
  have ho : chosenPoint ∈ range outer := mem_range_self _
  exact hR.subset_connectedComponent ho (mem_range_self z)

/-- The marked original boundary parametrization of the actual
connected seven-dimensional filling. -/
def normalizationResolvedConnectedFillingOuterInclusion (z : Z) : W :=
  ⟨outer z,normalizationResolvedNullBordismOuterInclusion_in_component z⟩

/-- Restricting to the connected compact component retains the entire
original boundary. -/
theorem normalizationResolvedConnectedFilling_boundary_eq :
    I.boundary W = range normalizationResolvedConnectedFillingOuterInclusion := by
  ext x
  rw [show x ∈ I.boundary W ↔ x.val ∈ I.boundary G from
    (isLocalDiffeomorph_opensInclusion (I := I) normalizationResolvedNullBordismConnectedRegion x).isBoundaryPoint_iff (by simp),
    normalizationResolvedNullBordism_boundary_eq]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,Subtype.ext hz⟩
  · rintro ⟨z,rfl⟩
    exact mem_range_self z

/-- The complete smooth marked normalization collar is retained in
the connected compact oriented component. -/
theorem normalizationResolvedConnectedFilling_exists_markedBoundaryCollar :
    ∃ C : SmoothMarkedBoundaryCollar K I Z W,
      ∀ z, C.zeroSection z = normalizationResolvedConnectedFillingOuterInclusion z := by
  obtain ⟨C,hC⟩ := normalizationResolvedNullBordism_exists_markedBoundaryCollar
  have hU (z : Z) : C.zeroSection z ∈ normalizationResolvedNullBordismConnectedRegion := by
    rw [hC]
    exact normalizationResolvedNullBordismOuterInclusion_in_component z
  obtain ⟨D,hD,_⟩ := C.exists_transfer normalizationResolvedNullBordismConnectedRegion hU (id : W → W)
    (Diffeomorph.refl I W ∞).isLocalDiffeomorph injective_id
  refine ⟨D,fun z => ?_⟩
  rw [hD z]
  exact Subtype.ext (hC z)

end

end Uniruledness.AbelianCover
