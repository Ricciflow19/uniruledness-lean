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

set_option maxHeartbeats 6900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual holomorphic cotangent coordinates are complex-linear in
the section on its chart domain. -/
theorem normalizationAnalyticCotangentChartCoordinates_smul
    (A : NormalizationComplexAnalyticChart) (U : Opens Z)
    (r : ℂ) (b : holomorphicCotangentSections c U) (v : V)
    (hv : v ∈ holomorphicCotangentExtraChartDomain A.chart U) :
    normalizationAnalyticCotangentChartCoordinates A U (r • b) v =
      r • normalizationAnalyticCotangentChartCoordinates A U b v := by
  let j := A.chart.symm v
  let T := A.chart.symm.trans (c j)
  have hj : A.chart.symm v ∈ (c j).source :=
    (normalizationComplexPoint_has_analyticChart j).choose_spec
  have hU : T v ∈ cotangentChartDomain c U j := by
    refine ⟨(c j).map_source hj, ?_⟩
    change (c j).symm (c j (A.chart.symm v)) ∈ U
    rw [(c j).left_inv hj]
    exact hv.2
  change (holomorphicCotangentCoordinates c U (r • b) j (T v)).comp (fderiv ℂ (T : V → V) v) =
    r • (holomorphicCotangentCoordinates c U b j (T v)).comp (fderiv ℂ (T : V → V) v)
  rw [holomorphicCotangentCoordinates_apply c U (r • b) j _ hU,
    holomorphicCotangentCoordinates_apply c U b j _ hU]
  rfl

end

end Uniruledness.AbelianCover
