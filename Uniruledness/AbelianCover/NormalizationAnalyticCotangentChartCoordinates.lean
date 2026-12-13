import Uniruledness.AbelianCover.HolomorphicCotangentChartChange
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentCohomology

/-!
# Actual analytic cotangent sections in mixed cubic charts
-/

namespace Uniruledness.AbelianCover

open Set TopologicalSpace

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev D (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose
private abbrev c (p : Z) := (D p).chart

/-- Express a section of the actual analytic cotangent sheaf in any
of the mixed cubic charts of the normalization. -/
def normalizationAnalyticCotangentChartCoordinates
    (A : NormalizationComplexAnalyticChart) (U : Opens Z)
    (ω : holomorphicCotangentSections c U) : V → V →L[ℂ] ℂ :=
  holomorphicCotangentExtraChartCoordinates A.chart id U ω

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cotangent coefficients in any such chart are holomorphic on
the portion of the chart lying in the open set of the section. -/
theorem normalizationAnalyticCotangentChartCoordinates_differentiableOn
    (A : NormalizationComplexAnalyticChart) (U : Opens Z)
    (ω : holomorphicCotangentSections c U) :
    DifferentiableOn ℂ (normalizationAnalyticCotangentChartCoordinates A U ω)
      (holomorphicCotangentExtraChartDomain A.chart U) := by
  apply holomorphicCotangentExtraChartCoordinates_differentiableOn A.chart id
  · intro j k x hx
    exact (D j).transition_analyticAt (D k) x hx.1 hx.2
  · intro j x hx
    exact A.transition_analyticAt (D j) x hx.1 hx.2
  · intro p
    exact (normalizationComplexPoint_has_analyticChart p).choose_spec

end

end Uniruledness.AbelianCover
