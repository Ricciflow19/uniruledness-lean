import Uniruledness.AbelianCover.NormalizationCoordinateWallGluing
import Uniruledness.AbelianCover.NormalizationWallAffinePeriod

/-!
# Integration on the lifted Q wall
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
local instance coordinateWallPeriodChartedSpace : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c

/-- Integration of a degree-two de Rham class on the unramified lifted Q wall. -/
def normalizationQWallDeRhamPeriod : AtlasDeRhamTwo c A →ₗ[ℝ] ℝ :=
  normalizationWallDeRhamPeriodLinear normalizationQWallAffineLift
    normalizationQWallAffineLift_chart_analyticAt normalizationQWallAffineLift_inv

/-- The lifted Q wall has strictly positive area for every Kähler class. -/
theorem normalizationQWallDeRhamPeriod_pos_of_kahler {a : AtlasDeRhamTwo c A}
    (ha : a ∈ kahlerChartClasses c A) :
    0 < normalizationQWallDeRhamPeriod a :=
  normalizationWallDeRhamPeriod_pos_of_kahler normalizationQWallAffineLift
    normalizationQWallAffineLift_chart_analyticAt normalizationQWallAffineLift_inv
    normalizationQWallAffineLift_chart_fderiv_one_ne_zero ha

end

end Uniruledness.AbelianCover
