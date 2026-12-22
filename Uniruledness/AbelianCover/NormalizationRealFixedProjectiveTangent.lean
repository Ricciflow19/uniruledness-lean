import Uniruledness.AbelianCover.NormalizationRealFixedFilling
import Uniruledness.AbelianCover.ProjectivizedFourTangentBundle

/-!
# The compact oriented seven-dimensional projectivized tangent filling
-/

namespace Uniruledness.AbelianCover

open Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev W := NormalizationRealFixedFilling
private abbrev H4 := EuclideanHalfSpace 4
private abbrev H7 := EuclideanHalfSpace 7
private abbrev I4 := 𝓡∂ 4
private abbrev I7 := 𝓡∂ 7

local instance realFixedProjectiveTangentBaseCharts : ChartedSpace H4 W :=
  normalizationRealFixedFillingChartedSpace
local instance realFixedProjectiveTangentBaseSmooth : IsManifold I4 ∞ W :=
  normalizationRealFixedFilling_isManifold
local instance realFixedProjectiveTangentBaseCompact : CompactSpace W :=
  normalizationRealFixedFilling_compactHausdorff.1
local instance realFixedProjectiveTangentBaseT2 : T2Space W :=
  normalizationRealFixedFilling_compactHausdorff.2

/-- The actual projectivized tangent bundle of the previously
constructed four-dimensional filling of the fixed locus. -/
abbrev NormalizationRealFixedProjectiveTangent := ProjectivizedFourTangentBundle W

/-- This is a compact Hausdorff space, with genuine real projective
three-dimensional fibers over the compact four-dimensional base. -/
theorem normalizationRealFixedProjectiveTangent_compactHausdorff :
    CompactSpace NormalizationRealFixedProjectiveTangent ∧ T2Space NormalizationRealFixedProjectiveTangent :=
  projectivizedFourTangentBundle_compactHausdorff W

/-- The actual smooth seven-dimensional half-space charts. -/
@[instance_reducible]
def normalizationRealFixedProjectiveTangentChartedSpace :
    ChartedSpace H7 NormalizationRealFixedProjectiveTangent :=
  projectivizedFourTangentChartedSpace W

theorem normalizationRealFixedProjectiveTangent_isManifold :
    letI := normalizationRealFixedProjectiveTangentChartedSpace
    IsManifold I7 ∞ NormalizationRealFixedProjectiveTangent :=
  projectivizedFourTangent_isManifold W

/-- The compact seven-dimensional projective tangent filling carries its
canonical orientation, independently of orientability of the base. -/
theorem normalizationRealFixedProjectiveTangent_positiveJacobianAtlas :
    letI := normalizationRealFixedProjectiveTangentChartedSpace
    PositiveJacobianAtlas I7 NormalizationRealFixedProjectiveTangent :=
  projectivizedFourTangent_positiveJacobianAtlas W

/-- Its entire boundary lies over the original real fixed-locus boundary. -/
theorem normalizationRealFixedProjectiveTangent_isBoundaryPoint_iff (p : NormalizationRealFixedProjectiveTangent) :
    letI := normalizationRealFixedProjectiveTangentChartedSpace
    I7.IsBoundaryPoint p ↔ I4.IsBoundaryPoint p.proj :=
  projectivizedFourTangent_isBoundaryPoint_iff W p

end

end Uniruledness.AbelianCover
