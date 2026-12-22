import Uniruledness.AbelianCover.NormalizationRealFixedFilling
import Uniruledness.AbelianCover.RealIncidenceBoundaryCollar

/-!
# A smoothly marked collar of the compact real fixed-locus filling
-/

namespace Uniruledness.AbelianCover

open Function Set Filter Topology TopologicalSpace Uniruledness.AppendixA
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev M := normalizationRealIncidence
private abbrev W := NormalizationRealFixedFilling
private abbrev U := Fin 3 → ℝ
private abbrev H := EuclideanHalfSpace (3+1)
private abbrev I := 𝓡∂ (3+1)
private abbrev J := 𝓘(ℝ,U)

local instance fixedFillingCollarToricT2 : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
local instance fixedFillingCollarRadicalT2 : T2Space (ℙ ℂ (Fin 4 → ℂ)) := complexProjectivization_t2Space (Fin 4)
local instance fixedFillingCollarIncidenceCharts : ChartedSpace H M := normalizationRealIncidenceChartedSpace
local instance fixedFillingCollarIncidenceSmooth : IsManifold I ∞ M := normalizationRealIncidence_isManifold
local instance fixedFillingCollarFixedCharts : ChartedSpace U F := normalizationRealFixedChartedSpace
local instance fixedFillingCollarFixedSmooth : IsManifold J ∞ F := normalizationRealFixedPoints_isManifold
local instance fixedFillingCollarAmbientCharts : ChartedSpace H W := normalizationRealFixedFillingChartedSpace
local instance fixedFillingCollarAmbientSmooth : IsManifold I ∞ W := normalizationRealFixedFilling_isManifold

/-- The actual compact four-dimensional fixed-locus filling has a
smooth collar with the original real normalization as its section. -/
theorem normalizationRealFixedFilling_exists_markedBoundaryCollar :
    ∃ C : SmoothMarkedBoundaryCollar J I F W,
      ∀ p, C.zeroSection p = (normalizationRealFixedFillingBoundaryDiffeomorph p).val := by
  obtain ⟨C,hC⟩ := normalizationRealIncidence_exists_zeroMarkedCollar
  let U₀ := normalizationRealIncidenceMinusToricBoundary
  let j := openOverlapGlueInl normalizationRealFixedFillingOverlap
  have hU (p : F) : C.zeroSection p ∈ U₀ := by
    rw [hC p]
    change 0 < 2 * (1 - (normalizationRealIncidenceZeroInclusion p).val.1.val)
    norm_num [normalizationRealIncidenceZeroInclusion]
  obtain ⟨D,hD,_⟩ := C.exists_transfer U₀ hU j normalizationRealFixedFilling_left_isLocalDiffeomorph
    (openOverlapGlueInl_isOpenEmbedding normalizationRealFixedFillingOverlap).injective
  refine ⟨D,fun p => ?_⟩
  rw [hD p,normalizationRealFixedFillingBoundaryDiffeomorph_apply]
  apply congrArg j
  apply Subtype.ext
  exact hC p

end

end Uniruledness.AbelianCover
