import Uniruledness.AbelianCover.NormalizationCotangentChartEvaluation

/-!
# Holomorphic vertex projection coordinates in all normalization charts
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 13500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projection into any toric vertex containing the base point
is holomorphic in local normalization coordinates, also at ramification. -/
theorem normalizationProjectionInVertex_chart_analyticAt (A : NormalizationComplexAnalyticChart)
    (i : MaximalChart) (x : V) (hx : x ∈ A.chart.target)
    (hBase : normalizationComplexProjection (A.chart.symm x) ∈ (toricComplexVertexChart i).source) :
    AnalyticAt ℂ (normalizationProjectionInVertex i ∘ A.chart.symm) x := by
  let P := fun y : V => (A.decode y).1
  let T := toricAnalyticVertexCoordinates A.baseIndex i
  have hP (y : V) (hy : y ∈ A.chart.target) :
      normalizationComplexProjection (A.chart.symm y) = toricComplexVertexMap A.baseIndex (P y) := by
    rw [A.base_coordinate y hy, normalizationChart_baseChart_eq_vertexMap]
  have hA : P x ∈ (toricComplexVertexChart A.baseIndex).target := by
    have hS : toricComplexVertexMap A.baseIndex (P x) ∈ (toricComplexVertexChart A.baseIndex).source := by
      rw [toricComplexVertexChart_source]
      exact mem_range_self _
    have he := (toricComplexVertexChart A.baseIndex).map_source hS
    rwa [toricComplexVertexChart_apply_vertexMap] at he
  have hT : AnalyticAt ℂ T (P x) := by
    apply toricComplexVertexChart_transition_analyticAt
    refine ⟨hA, ?_⟩
    change toricComplexVertexMap A.baseIndex (P x) ∈ (toricComplexVertexChart i).source
    rw [← hP x hx]
    exact hBase
  have hNear : T ∘ P =ᶠ[𝓝 x] normalizationProjectionInVertex i ∘ A.chart.symm := by
    filter_upwards [A.chart.open_target.eventually_mem hx] with y hy
    exact congrArg (toricComplexVertexChart i) (hP y hy).symm
  exact (hT.comp (analyticAt_fst.comp (A.decode_analytic x hx))).congr hNear

end

end Uniruledness.AbelianCover
